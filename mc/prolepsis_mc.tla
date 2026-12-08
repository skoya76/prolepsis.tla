--------------------------------- MODULE prolepsis_mc ---------------------------------
\* This is the model-checking version of the Prolepsis specification (prolepsis.tla).
\* The history variables used only by the proof (elections, allLogs, voterLog, mlog,
\* canonicalized) are removed. Two ghost variables (committed, violated) are added for the safety check.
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
\* voterStageLog[i][j] is the stage log of past terms that server j reported to Candidate i
\* in its RequestVote response.
VARIABLE voterStageLog
candidateVars == <<votesResponded, votesGranted, voterStageLog>>

\* The following variables are used only on leaders:
\* The next entry to send to each follower.
VARIABLE nextIndex
\* The latest entry that each follower has acknowledged is the same as the
\* leader's. This is used to calculate commitIndex on the leader.
VARIABLE matchIndex
leaderVars == <<nextIndex, matchIndex>>

\* stageLog[i][u] is the stage sequence of term u that server i holds. It is a prefix of the sequence of proleptor p_u and
\* includes both the sequence it created and the one it accepted. Like log, it is persisted on disk.
\* The (term, seq) of a stage entry is (u, index in the sequence).
VARIABLE stageLog

\* stageMatchSeq[i][j] is the largest seq of a stage entry that proleptor i has confirmed as
\* accepted by server j.
VARIABLE stageMatchSeq
stageVars == <<stageLog, stageMatchSeq>>

\* End of per server variables.
----

\* All variables; used for stuttering (asserting state hasn't changed).
coreVars == <<messages, serverVars, candidateVars, leaderVars, logVars, stageVars>>

\* committed: the longest committed prefix seen so far (ghost). violated: some commitIndex
\* prefix ever conflicted with it (ghost). They are updated only in McNext.
VARIABLES committed, violated
ghostVars == <<committed, violated>>

vars == <<coreVars, ghostVars>>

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

\* The set of terms. TLC replaces it with a finite set.
Term == Nat

\* A record of the stage sequence of each term. base is the last (index, term) of the proleptor's log when it created the first entry of the sequence,
\* and it is common to all entries of the same term.
EmptyStage == [baseIndex |-> 0, baseTerm |-> 0, values |-> << >>]

HasStage(stages) == \E u \in Term : Len(stages[u].values) > 0

\* The latest term that has an entry.
LatestStageTerm(stages) == Max({u \in Term : Len(stages[u].values) > 0})

\* The end of the log when the stage sequence s is canonicalized.
LastLogIfCanonicalized(u, s) == [term  |-> u,
                                 index |-> s.baseIndex + Len(s.values)]

\* x \succeq y means that the log end x is at least as up to date as y (lexicographic order on (term, index)).
x \succeq y ==
    \/ x.term > y.term
    \/ /\ x.term = y.term
       /\ x.index >= y.index

\* The stage sequences that server i holds for terms before term. The terms in which i itself is the proleptor are excluded.
PastStageLog(i, term) ==
    [u \in Term |-> IF u < term /\ ProleptorOf(u) /= i THEN stageLog[i][u] ELSE EmptyStage]

IsLastLogReadyForNewStage(lastLog, stages) ==
    \A u \in Term : Len(stages[u].values) > 0 =>
        lastLog \succeq LastLogIfCanonicalized(u, stages[u])

\* Of two sequences of the same term, one is a prefix of the other, so take the longer one.
LongerStage(a, b) == IF Len(a.values) >= Len(b.values) THEN a ELSE b

\* StageEntryHolders(i, u, k) is the set of servers that Candidate i counts as holding the entry of
\* term u with seq k.
StageEntryHolders(i, u, k) ==
    {j \in Server : Len(voterStageLog[i][j][u].values) >= k} \cup {ProleptorOf(u)}

\* The longest sequence of term u reported to Candidate i.
LongestReported(i, u) ==
    CHOOSE s \in {voterStageLog[i][j][u] : j \in Server} :
        \A j \in Server : Len(voterStageLog[i][j][u].values) <= Len(s.values)

\* The length of the sequence of term u that Candidate i may canonicalize. It is the longest prefix held by a quorum.
CanonicalizableLen(i, u) ==
    Max({0} \cup {k \in 1..Len(LongestReported(i, u).values) : StageEntryHolders(i, u, k) \in Quorum})

\* CanonicalizableStages(i) is the set of stage sequences that Candidate i may
\* canonicalize when it becomes leader.
CanonicalizableStages(i) ==
    [u \in Term |->
        LET s == LongestReported(i, u)
        IN [baseIndex |-> s.baseIndex,
            baseTerm  |-> s.baseTerm,
            values    |-> SubSeq(s.values, 1, CanonicalizableLen(i, u))]]

CanonicalLogEntries(stages, u) ==
    [k \in 1..Len(stages[u].values) |->
        [term  |-> u,
         value |-> stages[u].values[k]]]

IsLogBehindStages(xlog, stages) ==
    /\ HasStage(stages)
    /\ LET lt == LatestStageTerm(stages)
       IN ~(LastLog(xlog) \succeq LastLogIfCanonicalized(lt, stages[lt]))

\* IsLogReadyForLeadership(xlog, stages) means that a Candidate holding xlog may become
\* leader.
IsLogReadyForLeadership(xlog, stages) ==
    LET lt == LatestStageTerm(stages)
        s  == stages[lt]
    IN IsLogBehindStages(xlog, stages) =>
           \/ s.baseIndex = 0
           \/ /\ s.baseIndex > 0
              /\ s.baseIndex <= Len(xlog)
              /\ xlog[s.baseIndex].term = s.baseTerm

\* Canonicalize(xlog, stages) returns the more up-to-date log of xlog and the latest stage.
Canonicalize(xlog, stages) ==
    LET lt == LatestStageTerm(stages)
    IN IF IsLogBehindStages(xlog, stages)
       THEN SubSeq(xlog, 1, stages[lt].baseIndex) \o CanonicalLogEntries(stages, lt)
       ELSE xlog

----
\* Define initial values for all variables

InitServerVars == /\ currentTerm = [i \in Server |-> 1]
                  /\ state       = [i \in Server |-> Follower]
                  /\ votedFor    = [i \in Server |-> Nil]
InitCandidateVars == /\ votesResponded = [i \in Server |-> {}]
                     /\ votesGranted   = [i \in Server |-> {}]
                     /\ voterStageLog = [i \in Server |-> [j \in Server |-> [u \in Term |-> EmptyStage]]]
\* The values nextIndex[i][i] and matchIndex[i][i] are never read, since the
\* leader does not send itself messages. It's still easier to include these
\* in the functions.
InitLeaderVars == /\ nextIndex  = [i \in Server |-> [j \in Server |-> 1]]
                  /\ matchIndex = [i \in Server |-> [j \in Server |-> 0]]
InitLogVars == /\ log          = [i \in Server |-> << >>]
               /\ commitIndex  = [i \in Server |-> 0]
InitStageVars == /\ stageLog        = [i \in Server |-> [u \in Term |-> EmptyStage]]
                  /\ stageMatchSeq = [i \in Server |-> [j \in Server |-> 0]]
Init == /\ messages = [m \in {} |-> 0]
        /\ InitServerVars
        /\ InitCandidateVars
        /\ InitLeaderVars
        /\ InitLogVars
        /\ InitStageVars

----
\* Define state transitions

\* Server i restarts from stable storage.
\* It loses everything but its currentTerm, votedFor, log and stageLog.
Restart(i) ==
    /\ state'          = [state EXCEPT ![i] = Follower]
    /\ votesResponded' = [votesResponded EXCEPT ![i] = {}]
    /\ votesGranted'   = [votesGranted EXCEPT ![i] = {}]
    /\ voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Term |-> EmptyStage]]]
    /\ nextIndex'      = [nextIndex EXCEPT ![i] = [j \in Server |-> 1]]
    /\ matchIndex'     = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]]
    /\ stageMatchSeq'  = [stageMatchSeq EXCEPT ![i] = [j \in Server |-> 0]]
    /\ commitIndex'    = [commitIndex EXCEPT ![i] = 0]
    /\ UNCHANGED <<messages, currentTerm, votedFor, log,
                   stageLog>>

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
                        /\ voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Term |-> EmptyStage]]]
              /\ stageMatchSeq'  = [stageMatchSeq EXCEPT ![i] = [j \in Server |-> 0]]
              /\ UNCHANGED <<messages, leaderVars, logVars, stageLog>>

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
    /\ UNCHANGED <<messages, currentTerm, votedFor, commitIndex,
                   candidateVars, stageVars>>

\* Candidate i transitions to leader.
BecomeLeaderFromCandidate(i) ==
    LET newLeaderLog == Canonicalize(log[i], CanonicalizableStages(i))
    IN /\ state[i] = Candidate
       /\ votesGranted[i] \in Quorum
       /\ IsLogReadyForLeadership(log[i], CanonicalizableStages(i))
       /\ StartLeadership(i, newLeaderLog)

\* Proleptor i transitions to leader.
BecomeLeaderFromProleptor(i) ==
    LET newLeaderLog ==
            log[i] \o CanonicalLogEntries(stageLog[i], currentTerm[i])
    IN /\ state[i] = Proleptor
       /\ votesGranted[i] \in Quorum
       /\ StartLeadership(i, newLeaderLog)

BecomeLeader(i) == BecomeLeaderFromCandidate(i) \/ BecomeLeaderFromProleptor(i)

\* Leader or proleptor i receives a client request to add v to the log or
\* its stage.
ClientRequest(i, v) ==
    \/ /\ state[i] = Leader
       /\ LET entry == [term  |-> currentTerm[i],
                        value |-> v]
              newLog == Append(log[i], entry)
          IN  log' = [log EXCEPT ![i] = newLog]
       /\ UNCHANGED <<messages, serverVars, candidateVars, leaderVars,
                      commitIndex, stageVars>>
    \/ /\ state[i] = Proleptor
       /\ votedFor[i] = i
       \* If the sequence is empty, base is taken from the end of the log; otherwise base is kept.
       /\ LET u == currentTerm[i]
              s == stageLog[i][u]
              newStage == IF s.values = << >>
                          THEN [baseIndex |-> Len(log[i]),
                                baseTerm  |-> LastTerm(log[i]),
                                values    |-> << v >>]
                          ELSE [s EXCEPT !.values = Append(s.values, v)]
          IN  stageLog' = [stageLog EXCEPT ![i][u] = newStage]
       /\ UNCHANGED <<messages, serverVars, candidateVars, leaderVars, logVars,
                      stageMatchSeq>>

\* If it is not accepted, no response is returned and the same entry is sent again.
AppendStageEntries(i, j) ==
    /\ i /= j
    /\ state[i] = Proleptor
    /\ LET u == currentTerm[i]
           s == stageLog[i][u]
           k == stageMatchSeq[i][j] + 1
       IN /\ k <= Len(s.values)
          /\ Send([mtype   |-> AppendStageEntriesRequest,
                   mterm   |-> u,
                   mentry  |-> [term      |-> u,
                                seq       |-> k,
                                baseIndex |-> s.baseIndex,
                                baseTerm  |-> s.baseTerm,
                                value     |-> s.values[k]],
                   msource |-> i,
                   mdest   |-> j])
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars,
                   logVars, stageVars>>

\* StageAckedIndex(i) is the largest log index of a stage entry accepted by a SuperQuorum. If there is no accepted
\* entry, it is 0. A stage entry is placed at position baseIndex + seq of the log after
\* the server becomes leader.
StageAckedIndex(i) ==
    LET s == stageLog[i][currentTerm[i]]
        \* The set of servers that agree up through seq.
        Agree(seq) == {i} \cup {k \in Server : stageMatchSeq[i][k] >= seq}
        agreeSeqs == {seq \in 1..Len(s.values) : Agree(seq) \in SuperQuorum}
    IN IF agreeSeqs /= {}
       THEN s.baseIndex + Max(agreeSeqs)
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
                 mstageLog |-> PastStageLog(i, m.mterm),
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
       \/ /\ ~m.mvoteGranted
          /\ UNCHANGED <<votesGranted>>
    /\ voterStageLog' = [voterStageLog EXCEPT ![i][j] =
                         [u \in Term |-> LongerStage(voterStageLog[i][j][u], m.mstageLog[u])]]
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
                 /\ IsLastLogReadyForNewStage(m.mlastLog, PastStageLog(i, m.mterm))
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
    /\ UNCHANGED <<serverVars, voterStageLog,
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
                       /\ LET new == [index2 \in 1..(Len(log[i]) - 1) |->
                                          log[i][index2]]
                          IN log' = [log EXCEPT ![i] = new]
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
                   stageVars>>

\* Server i receives an AppendStageEntries request from server j with
\* m.mterm <= currentTerm[i].
HandleAppendStageEntriesRequest(i, j, m) ==
    LET u == m.mterm
        e == m.mentry
        s == stageLog[i][u]
        \* Accept only an entry that extends the sequence already held by exactly one, or an entry already held (a resend).
        isEntrySequential == Len(s.values) >= e.seq - 1
        newStage == IF Len(s.values) = e.seq - 1
                    THEN [baseIndex |-> e.baseIndex,
                          baseTerm  |-> e.baseTerm,
                          values    |-> Append(s.values, e.value)]
                    ELSE s
        canAccept == /\ CanVoteForProleptor(i, j, m.mterm)
                     /\ isEntrySequential
                     /\ Len(log[i]) = e.baseIndex
                     /\ LastTerm(log[i]) = e.baseTerm
                     \* If an entry is accepted on a log older than a past stage entry, it would
                     \* be counted in CanonicalizableStages, which would allow an invalid canonicalize.
                     \* Therefore IsLastLogReadyForNewStage must be checked.
                     /\ IsLastLogReadyForNewStage(LastLog(log[i]),
                                                  PastStageLog(i, u))
    IN /\ m.mterm <= currentTerm[i]
       /\ \/ /\ canAccept
             /\ votedFor' = [votedFor EXCEPT ![i] = j]
             /\ stageLog' = [stageLog EXCEPT ![i][u] = newStage]
             /\ Reply([mtype     |-> AppendStageEntriesResponse,
                       mterm     |-> currentTerm[i],
                       mmatchSeq |-> m.mentry.seq,
                       msource   |-> i,
                       mdest     |-> j],
                       m)
          \/ /\ ~canAccept
             /\ Discard(m)
             /\ UNCHANGED <<votedFor, stageLog>>
       /\ UNCHANGED <<state, currentTerm, candidateVars,
                      leaderVars, logVars, stageMatchSeq>>

\* Server i receives an AppendStageEntries response from server j with
\* m.mterm = currentTerm[i].
HandleAppendStageEntriesResponse(i, j, m) ==
    /\ m.mterm = currentTerm[i]
    /\ stageMatchSeq' = [stageMatchSeq EXCEPT ![i][j] =
                              Max({stageMatchSeq[i][j], m.mmatchSeq})]
    /\ Discard(m)
    /\ UNCHANGED <<serverVars, candidateVars, leaderVars, logVars, stageLog>>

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

\* All protocol actions without Restart and without network faults. Its behaviors are also
\* behaviors of the full spec, so it is used to reach deep states quickly.
NoFaultNext ==
    \/ \E i \in Server : Timeout(i)
    \/ \E i,j \in Server : RequestVote(i, j)
    \/ \E i,j \in Server : RequestLeadership(i, j)
    \/ \E i \in Server : BecomeLeader(i)
    \/ \E i \in Server, v \in Value : ClientRequest(i, v)
    \/ \E i,j \in Server : AppendStageEntries(i, j)
    \/ \E i \in Server : AdvanceCommitIndex(i)
    \/ \E i,j \in Server : AppendEntries(i, j)
    \/ \E m \in DOMAIN messages : Receive(m)

\* Next of prolepsis.tla minus the history variables: all actions, Restart and all network faults.
CoreNext ==
    \/ NoFaultNext
    \/ \E i \in Server : Restart(i)
    \/ \E m \in DOMAIN messages : DuplicateMessage(m)
    \/ \E m \in DOMAIN messages : DropMessage(m)

\* Restart and message loss, but no message duplication (a smaller state space).
NoDupNext ==
    \/ NoFaultNext
    \/ \E i \in Server : Restart(i)
    \/ \E m \in DOMAIN messages : DropMessage(m)

----
\* Ghost for the safety check.

CommittedPrefixes == {SubSeq(log[i], 1, commitIndex[i]) : i \in Server}

IsPrefix(a, b) == Len(a) <= Len(b) /\ \A k \in 1..Len(a) : a[k] = b[k]

\* After a step, the longest of the committed log recorded so far and the commitIndex prefixes
\* of the new state. If one of them is not a prefix of it, they conflict, and violated is set.
Ghost ==
    LET cands == CommittedPrefixes' \cup {committed}
        longest == CHOOSE s \in cands : \A t \in cands : Len(t) <= Len(s)
    IN /\ committed' = longest
       /\ violated'  = (violated \/ \E c \in cands : ~IsPrefix(c, longest))

McInit == Init /\ committed = << >> /\ violated = FALSE

McNext       == CoreNext /\ Ghost
McNextNoDup  == NoDupNext /\ Ghost
McNextNoFault == NoFaultNext /\ Ghost

McSpec == McInit /\ [][McNext]_vars

----
\* Invariants.

\* State Machine Safety across time: no commitIndex prefix has ever conflicted with the
\* longest committed log.
SMS == ~violated

CommitBound == \A i \in Server : commitIndex[i] <= Len(log[i])

\* At most one leader per term.
LeaderUnique == \A i, j \in Server :
    (state[i] = Leader /\ state[j] = Leader /\ currentTerm[i] = currentTerm[j]) => i = j

----
\* Bounds and finite models (for the .cfg files).

CONSTANTS MaxTerm, MaxLen, MaxSeq, MaxMsgs, MaxCount

\* ProleptorOf for a model with servers 1..N: the proleptor rotates.
PCycle(t) == 1 + (t % Cardinality(Server))

\* Finite set of terms for the stageLog domain (Term <- TermSet).
TermSet == 0..(MaxTerm + 1)

Bound ==
    /\ \A x \in Server : currentTerm[x] <= MaxTerm /\ Len(log[x]) <= MaxLen
    /\ \A x \in Server : \A u \in Term : Len(stageLog[x][u].values) <= MaxSeq
    /\ Cardinality(DOMAIN messages) <= MaxMsgs
    /\ \A m \in DOMAIN messages : messages[m] <= MaxCount

===============================================================================
