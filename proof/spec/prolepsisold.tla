--------------------------------- MODULE prolepsisold ---------------------------------
\* This is the formal specification for the Prolepsis consensus protocol.
\*
\* Copyright 2014 Diego Ongaro.
\* This work is licensed under the Creative Commons Attribution-4.0
\* International License https://creativecommons.org/licenses/by/4.0/

EXTENDS Naturals, FiniteSets, Sequences, TLC

\* The set of server IDs
CONSTANTS Server

\* The set of requests that can go into the log
CONSTANTS Value

\* An operator that takes a term and returns the proleptor of that term. The specification does not define it; it is given from outside.
CONSTANTS ProleptorOf(_)

\* Server states.
CONSTANTS Follower, Candidate, Leader, Proleptor

\* A reserved value.
CONSTANTS Nil

\* Message types:
CONSTANTS RequestVoteRequest, RequestVoteResponse,
          AppendEntriesRequest, AppendEntriesResponse,
          RequestLeadershipRequest, RequestLeadershipResponse,
          AppendStageEntriesRequest, AppendStageEntriesResponse

----
\* Global variables

\* A bag of records representing requests and responses sent from one server
\* to another. TLAPS doesn't support the Bags module, so this is a function
\* mapping Message to Nat.
VARIABLE messages

\* A history variable used in the proof. This would not be present in an
\* implementation.
\* Keeps track of successful elections, including the initial logs of the
\* leader and voters' logs. Set of functions containing various things about
\* successful elections (see BecomeLeaderFromCandidate and BecomeLeaderFromProleptor).
VARIABLE elections

\* A history variable used in the proof. This would not be present in an
\* implementation.
\* Keeps track of every log ever in the system (set of logs).
VARIABLE allLogs

----
\* The following variables are all per server (functions with domain Server).

\* The server's term number.
VARIABLE currentTerm
\* The server's state: Follower, Candidate, Leader, or Proleptor (Prolepsis).
VARIABLE state
\* The candidate the server voted for in its current term, or
\* Nil if it hasn't voted for any.
VARIABLE votedFor
serverVars == <<currentTerm, state, votedFor>>

\* A Sequence of log entries. The index into this sequence is the index of the
\* log entry. Unfortunately, the Sequence module defines Head(s) as the entry
\* with index 1, so be careful not to use that!
VARIABLE log
\* The index of the latest entry in the log the state machine may apply.
VARIABLE commitIndex
logVars == <<log, commitIndex>>

\* The following variables are used only on candidates:
\* The set of servers from which the candidate has received a RequestVote
\* response in its currentTerm.
VARIABLE votesResponded
\* The set of servers from which the candidate has received a vote in its
\* currentTerm.
VARIABLE votesGranted
\* A history variable used in the proof. This would not be present in an
\* implementation.
\* Function from each server that voted for this candidate in its currentTerm
\* to that voter's log.
VARIABLE voterLog

\* voterStageEntries[i][j] is the set of stage entries of past terms that server j reported to Candidate i
\* in its RequestVote response.
VARIABLE voterStageEntries
candidateVars == <<votesResponded, votesGranted, voterLog, voterStageEntries>>

\* The following variables are used only on leaders:
\* The next entry to send to each follower.
VARIABLE nextIndex
\* The latest entry that each follower has acknowledged is the same as the
\* leader's. This is used to calculate commitIndex on the leader.
VARIABLE matchIndex
leaderVars == <<nextIndex, matchIndex, elections>>

\* stageEntries[i] is the set of stage entries that server i holds. It includes entries it created and entries it accepted.
\* Like log, it is persisted on disk.
VARIABLE stageEntries

\* stageMatchSeq[i][j] is the largest seq of a stage entry that proleptor i has confirmed as
\* accepted by server j.
VARIABLE stageMatchSeq
stageVars == <<stageEntries, stageMatchSeq>>

\* End of per server variables.
----

\* All variables; used for stuttering (asserting state hasn't changed).
vars == <<messages, allLogs, serverVars, candidateVars, leaderVars, logVars,
          stageVars>>

----
\* Helpers

\* The set of all quorums. This just calculates simple majorities, but the only
\* important property is that every quorum overlaps with every other.
Quorum == {i \in SUBSET(Server) : Cardinality(i) * 2 > Cardinality(Server)}

\* SuperQuorum is the set of server sets that can commit a stage entry immediately. With an even number of servers (6 or more),
\* n-2 servers suffice instead of n-1.
SuperQuorum == {S \in Quorum : Cardinality(S) >= Cardinality(Server) - 1}

\* The term of the last entry in a log, or 0 if the log is empty.
LastTerm(xlog) == IF Len(xlog) = 0 THEN 0 ELSE xlog[Len(xlog)].term

\* Helper for Send and Reply. Given a message m and bag of messages, return a
\* new bag of messages with one more m in it.
WithMessage(m, msgs) ==
    IF m \in DOMAIN msgs THEN
        [msgs EXCEPT ![m] = msgs[m] + 1]
    ELSE
        msgs @@ (m :> 1)

\* Helper for Discard and Reply. Given a message m and bag of messages, return
\* a new bag of messages with one less m in it.
WithoutMessage(m, msgs) ==
    IF m \in DOMAIN msgs THEN
        IF msgs[m] <= 1 THEN [i \in DOMAIN msgs \ {m} |-> msgs[i]]
        ELSE [msgs EXCEPT ![m] = msgs[m] - 1]
    ELSE
        msgs

\* Add a message to the bag of messages.
Send(m) == messages' = WithMessage(m, messages)

\* Remove a message from the bag of messages. Used when a server is done
\* processing a message.
Discard(m) == messages' = WithoutMessage(m, messages)

\* Combination of Send and Discard
Reply(response, request) ==
    messages' = WithoutMessage(request, WithMessage(response, messages))

\* Return the minimum value from a set, or undefined if the set is empty.
Min(s) == CHOOSE x \in s : \A y \in s : x <= y
\* Return the maximum value from a set, or undefined if the set is empty.
Max(s) == CHOOSE x \in s : \A y \in s : x >= y

----

CanVoteForProleptor(i, j, term) ==
    /\ term = currentTerm[i]
    /\ votedFor[i] \in {Nil, j}
    /\ ProleptorOf(term) = j

LastLog(xlog) == [term  |-> LastTerm(xlog),
                  index |-> Len(xlog)]

LastLogIfCanonicalized(entry) == [term  |-> entry.term,
                                  index |-> entry.baseIndex + entry.seq]

\* x \succeq y means that the log end x is at least as up to date as y (lexicographic order on (term, index)).
x \succeq y ==
    \/ x.term > y.term
    \/ /\ x.term = y.term
       /\ x.index >= y.index

PastStageEntries(i, term) ==
    {entry \in stageEntries[i] : entry.term < term /\ ProleptorOf(entry.term) /= i}

IsLastLogReadyForNewStage(lastLog, entries) ==
    \A entry \in entries : lastLog \succeq LastLogIfCanonicalized(entry)

\* StageEntryHolders(i, entry) is the set of servers that Candidate i counts as holding entry.
StageEntryHolders(i, entry) ==
    {j \in Server : entry \in voterStageEntries[i][j]} \cup {ProleptorOf(entry.term)}

\* CanonicalizableStageEntries(i) is the set of stage entries that Candidate i may canonicalize
\* when it becomes leader.
CanonicalizableStageEntries(i) ==
    {entry \in UNION {voterStageEntries[i][j] : j \in Server} :
        StageEntryHolders(i, entry) \in Quorum}

StageEntriesOfTerm(entries, stageTerm) == {entry \in entries : entry.term = stageTerm}

MaxStageEntrySeq(entries, stageTerm) ==
    Max({0} \cup {entry.seq : entry \in StageEntriesOfTerm(entries, stageTerm)})

\* The canonicalized flag of an entry records whether it comes from a stage entry, and no action reads this value
\* (the safety proof uses it to distinguish such entries from entries created by a leader).
CanonicalLogEntries(entries, stageTerm) ==
    [seq \in 1..MaxStageEntrySeq(entries, stageTerm) |->
        [term          |-> stageTerm,
         value         |-> (CHOOSE entry \in StageEntriesOfTerm(entries, stageTerm) :
                                 entry.seq = seq).value,
         canonicalized |-> TRUE]]

LatestStageEntry(entries) ==
    LET latestTerm == Max({entry.term : entry \in entries})
    IN CHOOSE entry \in StageEntriesOfTerm(entries, latestTerm) :
           entry.seq = MaxStageEntrySeq(entries, latestTerm)

IsLogBehindStages(xlog, entries) ==
    /\ entries /= {}
    /\ ~(LastLog(xlog) \succeq LastLogIfCanonicalized(LatestStageEntry(entries)))

\* IsLogReadyForLeadership(xlog, entries) means that a Candidate holding xlog may become
\* leader.
IsLogReadyForLeadership(xlog, entries) ==
    LET latestStageEntry == LatestStageEntry(entries)
    IN IsLogBehindStages(xlog, entries) =>
           \/ latestStageEntry.baseIndex = 0
           \/ /\ latestStageEntry.baseIndex > 0
              /\ latestStageEntry.baseIndex <= Len(xlog)
              /\ xlog[latestStageEntry.baseIndex].term = latestStageEntry.baseTerm

\* Canonicalize(xlog, entries) returns the more up-to-date log of xlog and the latest stage.
Canonicalize(xlog, entries) ==
    LET latestStageEntry == LatestStageEntry(entries)
    IN IF IsLogBehindStages(xlog, entries)
       THEN SubSeq(xlog, 1, latestStageEntry.baseIndex)
            \o CanonicalLogEntries(entries, latestStageEntry.term)
       ELSE xlog

----
\* Define initial values for all variables

InitHistoryVars == /\ elections = {}
                   /\ allLogs   = {}
                   /\ voterLog  = [i \in Server |-> [j \in {} |-> <<>>]]
InitServerVars == /\ currentTerm = [i \in Server |-> 1]
                  /\ state       = [i \in Server |-> Follower]
                  /\ votedFor    = [i \in Server |-> Nil]
InitCandidateVars == /\ votesResponded = [i \in Server |-> {}]
                     /\ votesGranted   = [i \in Server |-> {}]
                     /\ voterStageEntries = [i \in Server |-> [j \in Server |-> {}]]
\* The values nextIndex[i][i] and matchIndex[i][i] are never read, since the
\* leader does not send itself messages. It's still easier to include these
\* in the functions.
InitLeaderVars == /\ nextIndex  = [i \in Server |-> [j \in Server |-> 1]]
                  /\ matchIndex = [i \in Server |-> [j \in Server |-> 0]]
InitLogVars == /\ log          = [i \in Server |-> << >>]
               /\ commitIndex  = [i \in Server |-> 0]
InitStageVars == /\ stageEntries    = [i \in Server |-> {}]
                  /\ stageMatchSeq = [i \in Server |-> [j \in Server |-> 0]]
Init == /\ messages = [m \in {} |-> 0]
        /\ InitHistoryVars
        /\ InitServerVars
        /\ InitCandidateVars
        /\ InitLeaderVars
        /\ InitLogVars
        /\ InitStageVars

----
\* Define state transitions

\* Server i restarts from stable storage.
\* It loses everything but its currentTerm, votedFor, log and stageEntries.
Restart(i) ==
    /\ state'          = [state EXCEPT ![i] = Follower]
    /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
    /\ votesGranted'   = [votesGranted EXCEPT ![i] = {}]
    /\ voterLog'       = [voterLog EXCEPT ![i] = [j \in {} |-> <<>>]]
    /\ voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]
    /\ nextIndex'      = [nextIndex EXCEPT ![i] = [j \in Server |-> 1]]
    /\ matchIndex'     = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
    /\ stageMatchSeq'  = [stageMatchSeq EXCEPT ![i] = [j \in Server |-> 0]]
    /\ commitIndex'    = [commitIndex EXCEPT ![i] = 0]
    /\ UNCHANGED <<messages, currentTerm, votedFor, log, elections,
                   stageEntries>>

\* Server i times out and starts a new election.
Timeout(i) == /\ state[i] \in {Follower, Candidate, Proleptor}
              /\ LET isProleptorForNextTerm == /\ state[i] = Follower
                                               /\ ProleptorOf(currentTerm[i] + 1) = i
                 IN state' = [state EXCEPT ![i] = IF isProleptorForNextTerm
                                                      THEN Proleptor ELSE Candidate]
              /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
              \* Most implementations would probably just set the local vote
              \* atomically, but messaging localhost for it is weaker.
              /\ votedFor' = [votedFor EXCEPT ![i] = Nil]
              /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
              /\ votesGranted'   = [votesGranted EXCEPT ![i] = {}]
              /\ voterLog'       = [voterLog EXCEPT ![i] = [j \in {} |-> <<>>]]
              /\ voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]
              /\ stageMatchSeq'  = [stageMatchSeq EXCEPT ![i] = [j \in Server |-> 0]]
              /\ UNCHANGED <<messages, leaderVars, logVars, stageEntries>>

\* Candidate i sends j a RequestVote request.
RequestVote(i, j) ==
    /\ state[i] = Candidate
    /\ j \notin votesResponded[i]
    /\ Send([mtype         |-> RequestVoteRequest,
             mterm         |-> currentTerm[i],
             mlastLogTerm  |-> LastTerm(log[i]),
             mlastLogIndex |-> Len(log[i]),
             msource       |-> i,
             mdest         |-> j])
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

\* Proleptor i sends j a RequestLeadership request.
RequestLeadership(i, j) ==
    /\ state[i] = Proleptor
    /\ j \notin votesResponded[i]
    /\ Send([mtype    |-> RequestLeadershipRequest,
             mterm    |-> currentTerm[i],
             mlastLog |-> LastLog(log[i]),
             msource  |-> i,
             mdest    |-> j])
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

\* Leader i sends j an AppendEntries request containing up to 1 entry.
\* While implementations may want to send more than 1 at a time, this spec uses
\* just 1 because it minimizes atomic regions without loss of generality.
AppendEntries(i, j) ==
    /\ i /= j
    /\ state[i] = Leader
    /\ LET prevLogIndex == nextIndex[i][j] - 1
           prevLogTerm == IF prevLogIndex > 0 THEN
                              log[i][prevLogIndex].term
                          ELSE
                              0
           \* Send up to 1 entry, constrained by the end of the log.
           lastEntry == Min({Len(log[i]), nextIndex[i][j]})
           entries == SubSeq(log[i], nextIndex[i][j], lastEntry)
       IN Send([mtype          |-> AppendEntriesRequest,
                mterm          |-> currentTerm[i],
                mprevLogIndex  |-> prevLogIndex,
                mprevLogTerm   |-> prevLogTerm,
                mentries       |-> entries,
                \* mlog is used as a history variable for the proof.
                \* It would not exist in a real implementation.
                mlog           |-> log[i],
                mcommitIndex   |-> Min({commitIndex[i], lastEntry}),
                msource        |-> i,
                mdest          |-> j])
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

\* Server i becomes leader with log xlog.
StartLeadership(i, xlog) ==
    /\ state'      = [state EXCEPT ![i] = Leader]
    /\ log'        = [log EXCEPT ![i] = xlog]
    /\ nextIndex'  = [nextIndex EXCEPT ![i] =
                         [j \in Server |-> Len(xlog) + 1]]
    /\ matchIndex' = [matchIndex EXCEPT ![i] =
                         [j \in Server |-> 0]]
    /\ elections'  = elections \cup
                         {[eterm     |-> currentTerm[i],
                           eleader   |-> i,
                           elog      |-> xlog,
                           evotes    |-> votesGranted[i],
                           evoterLog |-> voterLog[i]]}
    /\ UNCHANGED <<messages, currentTerm, votedFor, commitIndex,
                   candidateVars, stageVars>>

\* Candidate i transitions to leader.
BecomeLeaderFromCandidate(i) ==
    LET newLeaderLog == Canonicalize(log[i], CanonicalizableStageEntries(i))
    IN /\ state[i] = Candidate
       /\ votesGranted[i] \in Quorum
       /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))
       /\ StartLeadership(i, newLeaderLog)

\* Proleptor i transitions to leader.
BecomeLeaderFromProleptor(i) ==
    LET newLeaderLog ==
            log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i])
    IN /\ state[i] = Proleptor
       /\ votesGranted[i] \in Quorum
       /\ StartLeadership(i, newLeaderLog)

BecomeLeader(i) == BecomeLeaderFromCandidate(i) \/ BecomeLeaderFromProleptor(i)

\* Leader or proleptor i receives a client request to add v to the log or
\* its stage.
ClientRequest(i, v) ==
    \/ /\ state[i] = Leader
       /\ LET entry == [term          |-> currentTerm[i],
                        value         |-> v,
                        canonicalized |-> FALSE]
              newLog == Append(log[i], entry)
          IN  log' = [log EXCEPT ![i] = newLog]
       /\ UNCHANGED <<messages, serverVars, candidateVars, leaderVars,
                      commitIndex, stageVars>>
    \/ /\ state[i] = Proleptor
       /\ votedFor[i] = i
       /\ LET entry == [term      |-> currentTerm[i],
                        seq       |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                        baseIndex |-> Len(log[i]),
                        baseTerm  |-> LastTerm(log[i]),
                        value     |-> v]
          IN  stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {entry}]
       /\ UNCHANGED <<messages, serverVars, candidateVars, leaderVars, logVars,
                      stageMatchSeq>>

\* If it is not accepted, no response is returned and the same entry is sent again.
AppendStageEntries(i, j) ==
    /\ i /= j
    /\ state[i] = Proleptor
    /\ \E entry \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) :
          /\ entry.seq = stageMatchSeq[i][j] + 1
          /\ Send([mtype   |-> AppendStageEntriesRequest,
                   mterm   |-> currentTerm[i],
                   mentry  |-> entry,
                   msource |-> i,
                   mdest   |-> j])
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

\* StageAckedIndex(i) is the largest log index of a stage entry accepted by a SuperQuorum. If there is no accepted
\* entry, it is 0. A stage entry is placed at position baseIndex + seq of the log after
\* the server becomes leader.
StageAckedIndex(i) ==
    LET \* The set of servers that agree up through seq.
        Agree(seq) == {i} \cup {k \in Server : stageMatchSeq[i][k] >= seq}
        agreeEntries == {entry \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) :
                            Agree(entry.seq) \in SuperQuorum}
    IN IF agreeEntries /= {}
       THEN Max({entry.baseIndex + entry.seq : entry \in agreeEntries})
       ELSE 0

\* Leader i advances its commitIndex.
\* This is done as a separate step from handling AppendEntries responses,
\* in part to minimize atomic regions, and in part so that leaders of
\* single-server clusters are able to mark entries committed.
AdvanceCommitIndex(i) ==
    /\ state[i] = Leader
    /\ LET \* The set of servers that agree up through index.
           Agree(index) == {i} \cup {k \in Server :
                                         matchIndex[i][k] >= index}
           \* The maximum indexes for which a quorum agrees
           agreeIndexes == {index \in 1..Len(log[i]) :
                                Agree(index) \in Quorum}
           \* New value for commitIndex'[i]
           newCommitIndex ==
              IF /\ agreeIndexes /= {}
                 /\ log[i][Max(agreeIndexes)].term = currentTerm[i]
              THEN
                  Max(agreeIndexes)
              ELSE
                  commitIndex[i]
       \* Leader i immediately commits a stage entry accepted by a SuperQuorum.
       IN commitIndex' = [commitIndex EXCEPT ![i] =
                            Max({newCommitIndex, StageAckedIndex(i)})]
    /\ UNCHANGED <<messages, serverVars, candidateVars, leaderVars, log,
                   stageVars>>

----
\* Message handlers
\* i = recipient, j = sender, m = message

\* Server i receives a RequestVote request from server j with
\* m.mterm <= currentTerm[i].
HandleRequestVoteRequest(i, j, m) ==
    LET logOk == \/ m.mlastLogTerm > LastTerm(log[i])
                 \/ /\ m.mlastLogTerm = LastTerm(log[i])
                    /\ m.mlastLogIndex >= Len(log[i])
        grant == /\ m.mterm = currentTerm[i]
                 /\ logOk
                 /\ votedFor[i] \in {Nil, j}
    IN /\ m.mterm <= currentTerm[i]
       /\ \/ grant  /\ votedFor' = [votedFor EXCEPT ![i] = j]
          \/ ~grant /\ UNCHANGED votedFor
       /\ Reply([mtype        |-> RequestVoteResponse,
                 mterm        |-> currentTerm[i],
                 mvoteGranted |-> grant,
                 \* mlog is used just for the `elections' history variable for
                 \* the proof. It would not exist in a real implementation.
                 mlog         |-> log[i],
                 mstageEntries |-> PastStageEntries(i, m.mterm),
                 msource      |-> i,
                 mdest        |-> j],
                 m)
       /\ UNCHANGED <<state, currentTerm, candidateVars,
                      leaderVars, logVars, stageVars>>

\* Server i receives a RequestVote response from server j with
\* m.mterm = currentTerm[i].
HandleRequestVoteResponse(i, j, m) ==
    \* This tallies votes even when the current state is not Candidate, but
    \* they won't be looked at, so it doesn't matter.
    /\ m.mterm = currentTerm[i]
    /\ votesResponded' = [votesResponded EXCEPT ![i] =
                              votesResponded[i] \cup {j}]
    /\ \/ /\ m.mvoteGranted
          /\ votesGranted' = [votesGranted EXCEPT ![i] =
                                  votesGranted[i] \cup {j}]
          /\ voterLog' = [voterLog EXCEPT ![i] =
                              voterLog[i] @@ (j :> m.mlog)]
       \/ /\ ~m.mvoteGranted
          /\ UNCHANGED <<votesGranted, voterLog>>
    /\ voterStageEntries' = [voterStageEntries EXCEPT ![i][j] =
                             voterStageEntries[i][j] \cup m.mstageEntries]
    /\ Discard(m)
    /\ UNCHANGED <<serverVars, votedFor, leaderVars, logVars,
                   stageVars>>

\* Server i receives a RequestLeadership request from server j with
\* m.mterm <= currentTerm[i].
HandleRequestLeadershipRequest(i, j, m) ==
    \* The logOk of RequestLeadership, in addition to that of RequestVote, also compares the end of the log with the past stage entries
    \* held by the voter.
    LET logOk == /\ \/ m.mlastLog.term > LastTerm(log[i])
                    \/ /\ m.mlastLog.term = LastTerm(log[i])
                       /\ m.mlastLog.index >= Len(log[i])
                 /\ IsLastLogReadyForNewStage(m.mlastLog, PastStageEntries(i, m.mterm))
        grant == /\ CanVoteForProleptor(i, j, m.mterm)
                 /\ logOk
    IN /\ m.mterm <= currentTerm[i]
       /\ \/ grant  /\ votedFor' = [votedFor EXCEPT ![i] = j]
          \/ ~grant /\ UNCHANGED votedFor
       /\ Reply([mtype        |-> RequestLeadershipResponse,
                 mterm        |-> currentTerm[i],
                 mvoteGranted |-> grant,
                 msource      |-> i,
                 mdest        |-> j],
                 m)
       /\ UNCHANGED <<state, currentTerm, candidateVars,
                      leaderVars, logVars, stageVars>>

\* Server i receives a RequestLeadership response from server j with
\* m.mterm = currentTerm[i].
HandleRequestLeadershipResponse(i, j, m) ==
    /\ m.mterm = currentTerm[i]
    /\ votesResponded' = [votesResponded EXCEPT ![i] =
                              votesResponded[i] \cup {j}]
    /\ \/ /\ m.mvoteGranted
          /\ votesGranted' = [votesGranted EXCEPT ![i] =
                                  votesGranted[i] \cup {j}]
       \/ /\ ~m.mvoteGranted
          /\ UNCHANGED votesGranted
    /\ Discard(m)
    /\ UNCHANGED <<serverVars, voterLog, voterStageEntries,
                   leaderVars, logVars, stageVars>>

\* Server i receives an AppendEntries request from server j with
\* m.mterm <= currentTerm[i]. This just handles m.entries of length 0 or 1, but
\* implementations could safely accept more by treating them the same as
\* multiple independent requests of 1 entry.
HandleAppendEntriesRequest(i, j, m) ==
    LET logOk == \/ m.mprevLogIndex = 0
                 \/ /\ m.mprevLogIndex > 0
                    /\ m.mprevLogIndex <= Len(log[i])
                    /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term
    IN /\ m.mterm <= currentTerm[i]
       /\ \/ /\ \* reject request
                \/ m.mterm < currentTerm[i]
                \/ /\ m.mterm = currentTerm[i]
                   /\ state[i] = Follower
                   /\ \lnot logOk
             /\ Reply([mtype           |-> AppendEntriesResponse,
                       mterm           |-> currentTerm[i],
                       msuccess        |-> FALSE,
                       mmatchIndex     |-> 0,
                       msource         |-> i,
                       mdest           |-> j],
                       m)
             /\ UNCHANGED <<serverVars, logVars>>
          \/ \* return to follower state
             /\ m.mterm = currentTerm[i]
             /\ state[i] \in {Candidate, Proleptor}
             /\ state' = [state EXCEPT ![i] = Follower]
             /\ UNCHANGED <<currentTerm, votedFor, logVars, messages>>
          \/ \* accept request
             /\ m.mterm = currentTerm[i]
             /\ state[i] = Follower
             /\ logOk
             /\ LET index == m.mprevLogIndex + 1
                IN \/ \* already done with request
                       /\ \/ m.mentries = << >>
                          \/ /\ m.mentries /= << >>
                             /\ Len(log[i]) >= index
                             /\ log[i][index].term = m.mentries[1].term
                          \* This could make our commitIndex decrease (for
                          \* example if we process an old, duplicated request),
                          \* but that doesn't really affect anything.
                       /\ commitIndex' = [commitIndex EXCEPT ![i] =
                                              m.mcommitIndex]
                       /\ Reply([mtype           |-> AppendEntriesResponse,
                                 mterm           |-> currentTerm[i],
                                 msuccess        |-> TRUE,
                                 mmatchIndex     |-> m.mprevLogIndex +
                                                     Len(m.mentries),
                                 msource         |-> i,
                                 mdest           |-> j],
                                 m)
                       /\ UNCHANGED <<serverVars, log>>
                   \/ \* conflict: remove 1 entry
                       /\ m.mentries /= << >>
                       /\ Len(log[i]) >= index
                       /\ log[i][index].term /= m.mentries[1].term
                       \* (written without LET to avoid a tlapm INSTANCE bug)
                       /\ log' = [log EXCEPT ![i] = [index2 \in 1..(Len(log[i]) - 1) |->
                                                        log[i][index2]]]
                       /\ UNCHANGED <<serverVars, commitIndex, messages>>
                   \/ \* no conflict: append entry
                       /\ m.mentries /= << >>
                       /\ Len(log[i]) = m.mprevLogIndex
                       /\ log' = [log EXCEPT ![i] =
                                      Append(log[i], m.mentries[1])]
                       /\ UNCHANGED <<serverVars, commitIndex, messages>>
       /\ UNCHANGED <<candidateVars, leaderVars, stageVars>>

\* Server i receives an AppendEntries response from server j with
\* m.mterm = currentTerm[i].
HandleAppendEntriesResponse(i, j, m) ==
    /\ m.mterm = currentTerm[i]
    /\ \/ /\ m.msuccess \* successful
          /\ nextIndex'  = [nextIndex  EXCEPT ![i][j] = m.mmatchIndex + 1]
          /\ matchIndex' = [matchIndex EXCEPT ![i][j] = m.mmatchIndex]
       \/ /\ \lnot m.msuccess \* not successful
          /\ nextIndex' = [nextIndex EXCEPT ![i][j] =
                               Max({nextIndex[i][j] - 1, 1})]
          /\ UNCHANGED <<matchIndex>>
    /\ Discard(m)
    /\ UNCHANGED <<serverVars, candidateVars, logVars,
                   elections, stageVars>>

\* Server i receives an AppendStageEntries request from server j with
\* m.mterm <= currentTerm[i].
HandleAppendStageEntriesRequest(i, j, m) ==
    LET isEntrySequential == \/ m.mentry.seq = 1
                             \/ \E previous \in StageEntriesOfTerm(stageEntries[i], m.mterm) :
                                    previous.seq = m.mentry.seq - 1
        canAccept == /\ CanVoteForProleptor(i, j, m.mterm)
                     /\ isEntrySequential
                     /\ Len(log[i]) = m.mentry.baseIndex
                     /\ LastTerm(log[i]) = m.mentry.baseTerm
                     \* If an entry is accepted on a log older than a past stage entry, it would
                     \* be counted in CanonicalizableStageEntries, which would allow an invalid canonicalize.
                     \* Therefore IsLastLogReadyForNewStage must be checked.
                     /\ IsLastLogReadyForNewStage(LastLog(log[i]),
                                                  PastStageEntries(i, m.mterm))
    IN /\ m.mterm <= currentTerm[i]
       /\ \/ /\ canAccept
             /\ votedFor' = [votedFor EXCEPT ![i] = j]
             /\ stageEntries' = [stageEntries EXCEPT ![i] =
                                    stageEntries[i] \cup {m.mentry}]
             /\ Reply([mtype     |-> AppendStageEntriesResponse,
                       mterm     |-> currentTerm[i],
                       mmatchSeq |-> m.mentry.seq,
                       msource   |-> i,
                       mdest     |-> j],
                       m)
          \/ /\ ~canAccept
             /\ Discard(m)
             /\ UNCHANGED <<votedFor, stageEntries>>
       /\ UNCHANGED <<state, currentTerm, candidateVars,
                      leaderVars, logVars, stageMatchSeq>>

\* Server i receives an AppendStageEntries response from server j with
\* m.mterm = currentTerm[i].
HandleAppendStageEntriesResponse(i, j, m) ==
    /\ m.mterm = currentTerm[i]
    /\ stageMatchSeq' = [stageMatchSeq EXCEPT ![i][j] =
                              Max({stageMatchSeq[i][j], m.mmatchSeq})]
    /\ Discard(m)
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars, logVars, stageEntries>>

\* Any RPC with a newer term causes the recipient to advance its term first.
UpdateTerm(i, j, m) ==
    /\ m.mterm > currentTerm[i]
    /\ currentTerm'    = [currentTerm EXCEPT ![i] = m.mterm]
    /\ state'          = [state       EXCEPT ![i] = Follower]
    /\ votedFor'       = [votedFor    EXCEPT ![i] = Nil]
       \* messages is unchanged so m can be processed further.
    /\ UNCHANGED <<messages, candidateVars, leaderVars, logVars, stageVars>>

\* Responses with stale terms are ignored.
DropStaleResponse(i, j, m) ==
    /\ m.mterm < currentTerm[i]
    /\ Discard(m)
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

\* Receive a message.
Receive(m) ==
    LET i == m.mdest
        j == m.msource
    IN \* Any RPC with a newer term causes the recipient to advance
       \* its term first. Responses with stale terms are ignored.
       \/ UpdateTerm(i, j, m)
       \/ /\ m.mtype = RequestVoteRequest
          /\ HandleRequestVoteRequest(i, j, m)
       \/ /\ m.mtype = RequestVoteResponse
          /\ \/ DropStaleResponse(i, j, m)
             \/ HandleRequestVoteResponse(i, j, m)
       \/ /\ m.mtype = RequestLeadershipRequest
          /\ HandleRequestLeadershipRequest(i, j, m)
       \/ /\ m.mtype = RequestLeadershipResponse
          /\ \/ DropStaleResponse(i, j, m)
             \/ HandleRequestLeadershipResponse(i, j, m)
       \/ /\ m.mtype = AppendEntriesRequest
          /\ HandleAppendEntriesRequest(i, j, m)
       \/ /\ m.mtype = AppendEntriesResponse
          /\ \/ DropStaleResponse(i, j, m)
             \/ HandleAppendEntriesResponse(i, j, m)
       \/ /\ m.mtype = AppendStageEntriesRequest
          /\ HandleAppendStageEntriesRequest(i, j, m)
       \/ /\ m.mtype = AppendStageEntriesResponse
          /\ \/ DropStaleResponse(i, j, m)
             \/ HandleAppendStageEntriesResponse(i, j, m)

\* End of message handlers.
----
\* Network state transitions

\* The network duplicates a message
DuplicateMessage(m) ==
    /\ Send(m)
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

\* The network drops a message
DropMessage(m) ==
    /\ Discard(m)
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

----
\* Defines how the variables may transition.
Next == /\ \/ \E i \in Server : Restart(i)
           \/ \E i \in Server : Timeout(i)
           \/ \E i,j \in Server : RequestVote(i, j)
           \/ \E i,j \in Server : RequestLeadership(i, j)
           \/ \E i \in Server : BecomeLeader(i)
           \/ \E i \in Server, v \in Value : ClientRequest(i, v)
           \/ \E i,j \in Server : AppendStageEntries(i, j)
           \/ \E i \in Server : AdvanceCommitIndex(i)
           \/ \E i,j \in Server : AppendEntries(i, j)
           \/ \E m \in DOMAIN messages : Receive(m)
           \/ \E m \in DOMAIN messages : DuplicateMessage(m)
           \/ \E m \in DOMAIN messages : DropMessage(m)
           \* History variable that tracks every log ever:
        /\ allLogs' = allLogs \cup {log[i] : i \in Server}

\* The specification must start with the initial state and transition according
\* to Next.
Spec == Init /\ [][Next]_vars

===============================================================================
