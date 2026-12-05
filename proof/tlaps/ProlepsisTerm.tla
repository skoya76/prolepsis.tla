------------------------------ MODULE ProlepsisTerm ------------------------------
(***************************************************************************)
(* Fact 6 (Ongaro Lemma 6, strengthened): every log entry's term is at     *)
(* most currentTerm, and strictly smaller for Candidate/Proleptor.         *)
(* Together with the message / voter-stage-entry term bounds it needs, and *)
(* the role invariant "Proleptor => ProleptorOf(currentTerm) = i".         *)
(***************************************************************************)
EXTENDS ProlepsisLao

JB1 == \A i \in Server : \A k \in 1..Len(log[i]) :
          /\ log[i][k].term <= currentTerm[i]
          /\ (state[i] \in {Candidate, Proleptor} => log[i][k].term < currentTerm[i])

JB2one(m) ==
  /\ m.mtype = AppendEntriesRequest =>
       (\A k \in 1..Len(m.mentries) : m.mentries[k].term <= m.mterm)
       /\ (\A k \in 1..Len(m.mlog) : m.mlog[k].term <= m.mterm)
  /\ m.mtype = RequestVoteResponse => (\A e \in m.mstageEntries : e.term < m.mterm)
  /\ m.mtype = AppendStageEntriesRequest =>
       m.mentry.term = m.mterm /\ m.msource # m.mdest /\ ProleptorOf(m.mterm) = m.msource

JB2 == \A m \in DOMAIN messages : JB2one(m)

JB3 == \A i, j \in Server : \A e \in voterStageEntries[i][j] : e.term < currentTerm[i]

JB4 == \A i \in Server : state[i] = Proleptor => ProleptorOf(currentTerm[i]) = i

JB == JB1 /\ JB2 /\ JB3 /\ JB4

THEOREM JInit == PInit => JB
<1> SUFFICES ASSUME PInit PROVE JB  OBVIOUS
<1>1. log = [i \in Server |-> << >>] /\ state = [i \in Server |-> Follower]
      /\ voterStageEntries = [i \in Server |-> [j \in Server |-> {}]] /\ DOMAIN messages = {}
  BY DEF PInit, Init, InitHistoryVars, InitLogVars, InitServerVars, InitCandidateVars
<1> QED BY <1>1, StateAssm DEF JB, JB1, JB2, JB3, JB4, JB2one


\* Generic preservation of JB1, JB3, JB4 from per-variable facts about the step.
LEMMA JBState ==
  ASSUME TypeOK, TypeOK', IT, IT', JB1, JB3, JB4,
         \A i \in Server : currentTerm'[i] >= currentTerm[i],
         \A i \in Server : state'[i] \in {Candidate, Proleptor} =>
              \/ state[i] = state'[i] /\ currentTerm'[i] = currentTerm[i]
              \/ currentTerm'[i] > currentTerm[i],
         \A i \in Server : state'[i] = Proleptor =>
              \/ state[i] = Proleptor /\ currentTerm'[i] = currentTerm[i]
              \/ ProleptorOf(currentTerm'[i]) = i,
         \A i \in Server : log'[i] = log[i] \/
              (state'[i] \notin {Candidate, Proleptor}
               /\ \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm'[i]),
         \A i, j \in Server : \A e \in voterStageEntries'[i][j] :
              e \in voterStageEntries[i][j] \/ e.term < currentTerm'[i]
  PROVE  JB1' /\ JB3' /\ JB4'
<1>1. JB1'
  <2> SUFFICES ASSUME NEW i \in Server, NEW k \in 1..Len(log'[i])
               PROVE  /\ log'[i][k].term <= currentTerm'[i]
                      /\ (state'[i] \in {Candidate, Proleptor} => log'[i][k].term < currentTerm'[i])
    BY DEF JB1
  <2>1. CASE log'[i] = log[i]
    <3>1. Typed(log[i]) /\ k \in 1..Len(log[i])  BY <2>1 DEF IT, ITb, I1
    <3>2. Ent(log[i][k])  BY <3>1 DEF Typed
    <3>3. log[i][k].term <= currentTerm[i] /\ (state[i] \in {Candidate, Proleptor} => log[i][k].term < currentTerm[i])
      BY <3>1 DEF JB1
    <3>4. currentTerm[i] \in Nat /\ currentTerm'[i] \in Nat /\ currentTerm'[i] >= currentTerm[i]
      BY DEF TypeOK
    <3>5. log[i][k].term \in Nat  BY <3>2 DEF Ent
    <3>6. CASE state'[i] \in {Candidate, Proleptor}
      <4>1. \/ state[i] = state'[i] /\ currentTerm'[i] = currentTerm[i]
            \/ currentTerm'[i] > currentTerm[i]
        BY <3>6
      <4> QED BY <4>1, <3>3, <3>4, <3>5, <3>6, <2>1
    <3>7. CASE state'[i] \notin {Candidate, Proleptor}  BY <3>7, <3>3, <3>4, <3>5, <2>1, SMT
    <3> QED BY <3>6, <3>7
  <2>2. CASE log'[i] # log[i]  BY <2>2
  <2> QED BY <2>1, <2>2
<1>2. JB3'
  <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server, NEW e \in voterStageEntries'[i][j]
               PROVE  e.term < currentTerm'[i]
    BY DEF JB3
  <2>1. CASE e \in voterStageEntries[i][j]
    <3>1. e.term < currentTerm[i]  BY <2>1 DEF JB3
    <3>3. currentTerm[i] \in Nat /\ currentTerm'[i] \in Nat /\ currentTerm'[i] >= currentTerm[i]  BY DEF TypeOK
    <3>4. e.term \in Nat  BY <2>1 DEF IT, ITb, I5, I3, StgOK
    <3> QED BY <3>1, <3>3, <3>4, SMT
  <2>2. CASE e \notin voterStageEntries[i][j]  BY <2>2
  <2> QED BY <2>1, <2>2
<1>3. JB4'
  <2> SUFFICES ASSUME NEW i \in Server, state'[i] = Proleptor PROVE ProleptorOf(currentTerm'[i]) = i
    BY DEF JB4
  <2>1. CASE state[i] = Proleptor /\ currentTerm'[i] = currentTerm[i]  BY <2>1 DEF JB4
  <2>2. CASE ProleptorOf(currentTerm'[i]) = i  BY <2>2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3


LogCond == \A i \in Server : log'[i] = log[i] \/
              (state'[i] \notin {Candidate, Proleptor}
               /\ \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm'[i])
VoterCond == \A i, j \in Server : \A e \in voterStageEntries'[i][j] :
              e \in voterStageEntries[i][j] \/ e.term < currentTerm'[i]
JFacts == LogCond /\ VoterCond /\ JB2'

LEMMA JB2Pres ==
  ASSUME JB2, NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : JB2one(m)
  PROVE  JB2'
BY DEF JB2, JB2one

\* actions that change neither logs nor voter sets
LEMMA JFQuiet ==
  ASSUME JB2, UNCHANGED <<log, voterStageEntries, state, currentTerm>>,
         NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : JB2one(m)
  PROVE  JFacts
<1>1. JB2'  BY JB2Pres
<1> QED BY <1>1 DEF JFacts, LogCond, VoterCond

LEMMA JFRestart ==
  ASSUME JB2, IT, NEW i \in Server, Restart(i)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF Restart
<1>2. JB2'  BY <1>1, JB2Pres
<1>3. voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]  BY DEF Restart
<1>4. UNCHANGED <<log, currentTerm>>  BY DEF Restart
<1>5. DOMAIN voterStageEntries = Server  BY DEF IT, ITb, I0
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF JFacts, LogCond, VoterCond

LEMMA JFTimeout ==
  ASSUME JB2, TypeOK, IT, NEW i \in Server, Timeout(i)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF Timeout
<1>2. JB2'  BY <1>1, JB2Pres
<1>3. voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]  BY DEF Timeout
<1>4. UNCHANGED log  BY DEF Timeout, logVars
<1>5. DOMAIN voterStageEntries = Server  BY DEF IT, ITb, I0
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF JFacts, LogCond, VoterCond

LEMMA JFRequestVote ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, RequestVote(i, j)  PROVE JFacts
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest  BY DEF RequestVote
<1> QED BY <1>1, SendDomain, JFQuiet, MsgDistinct DEF RequestVote, serverVars, candidateVars, logVars, JB2one

LEMMA JFRequestLeadership ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, RequestLeadership(i, j)  PROVE JFacts
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest  BY DEF RequestLeadership
<1> QED BY <1>1, SendDomain, JFQuiet, MsgDistinct DEF RequestLeadership, serverVars, candidateVars, logVars, JB2one

LEMMA JFAppendStageEntries ==
  ASSUME JB2, JB4, NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)  PROVE JFacts
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest /\ m.mterm = currentTerm[i]
              /\ m.msource = i /\ m.mdest = j /\ m.mentry \in StageEntriesOfTerm(stageEntries[i], currentTerm[i])
  BY DEF AppendStageEntries
<1>a. state[i] = Proleptor /\ i # j  BY DEF AppendStageEntries
<1>b. ProleptorOf(currentTerm[i]) = i  BY <1>a DEF JB4
<1>c. m.mentry.term = currentTerm[i]  BY <1>1 DEF StageEntriesOfTerm
<1>2. JB2one(m)  BY <1>1, <1>a, <1>b, <1>c, MsgDistinct DEF JB2one
<1> QED BY <1>1, <1>2, SendDomain, JFQuiet DEF AppendStageEntries, serverVars, candidateVars, logVars

LEMMA JFAdvance ==
  ASSUME JB2, NEW i \in Server, AdvanceCommitIndex(i)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF AdvanceCommitIndex
<1> QED BY <1>1, JFQuiet DEF AdvanceCommitIndex, serverVars, candidateVars, logVars

LEMMA JFDuplicate ==
  ASSUME JB2, NEW m \in DOMAIN messages, DuplicateMessage(m)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1>2. JB2one(m)  BY DEF JB2
<1> QED BY <1>1, <1>2, JFQuiet DEF DuplicateMessage, serverVars, candidateVars, logVars

LEMMA JFDrop ==
  ASSUME JB2, NEW m \in DOMAIN messages, DropMessage(m)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, JFQuiet DEF DropMessage, serverVars, candidateVars, logVars

LEMMA JFDropStale ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, NEW m, DropStaleResponse(i, j, m)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, JFQuiet DEF DropStaleResponse, serverVars, candidateVars, logVars

LEMMA JFHandleRLReq ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m)  PROVE JFacts
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
<1> QED BY <1>1, ReplyDomain, JFQuiet, MsgDistinct DEF HandleRequestLeadershipRequest, serverVars, candidateVars, logVars, JB2one

LEMMA JFHandleRLResp ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, JFQuiet DEF HandleRequestLeadershipResponse, serverVars, candidateVars, logVars

LEMMA JFHandleAEResp ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, JFQuiet DEF HandleAppendEntriesResponse, serverVars, candidateVars, logVars

LEMMA JFHandleASEResp ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, JFQuiet DEF HandleAppendStageEntriesResponse, serverVars, candidateVars, logVars

LEMMA JFHandleASEReq ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m)  PROVE JFacts
<1>1. \/ Discard(m)
      \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  BY DEF HandleAppendStageEntriesRequest
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, JFQuiet DEF HandleAppendStageEntriesRequest, serverVars, candidateVars, logVars
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse  BY <1>3
  <2>2. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <2>1, ReplyDomain
  <2>3. JB2one(r)  BY <2>1, MsgDistinct DEF JB2one
  <2>4. UNCHANGED <<log, voterStageEntries, state, currentTerm>>
    BY DEF HandleAppendStageEntriesRequest, serverVars, candidateVars, logVars
  <2> QED BY <2>2, <2>3, <2>4, JFQuiet
<1> QED BY <1>1, <1>2, <1>3

LEMMA JFUpdateTerm ==
  ASSUME JB2, NEW i \in Server, NEW j \in Server, NEW m, UpdateTerm(i, j, m)
  PROVE  LogCond /\ VoterCond /\ JB2'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF UpdateTerm
<1>2. JB2'  BY <1>1, JB2Pres
<1>3. UNCHANGED <<log, voterStageEntries>>  BY DEF UpdateTerm, logVars, candidateVars
<1> QED BY <1>2, <1>3 DEF LogCond, VoterCond


LEMMA JFAppendEntries ==
  ASSUME JB1, JB2, TypeOK, IT, NEW i \in Server, NEW j \in Server, AppendEntries(i, j)  PROVE JFacts
<1> USE DEF AppendEntries
<1>0. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1 /\ Typed(log[i])  BY DEF IT, ITb, I0, I1, I2
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ m.mterm = currentTerm[i]
       /\ m.mlog = log[i]
       /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
  OBVIOUS
<1>2. Len(log[i]) \in Nat  BY <1>0, TypedLen
<1>3. Min({Len(log[i]), nextIndex[i][j]}) \in Nat /\ Min({Len(log[i]), nextIndex[i][j]}) <= Len(log[i])
  BY <1>0, <1>2, MinTwo
<1>4. \A k \in 1..Len(m.mentries) : m.mentries[k].term <= m.mterm
  <2> SUFFICES ASSUME NEW k \in 1..Len(m.mentries) PROVE m.mentries[k].term <= m.mterm  OBVIOUS
  <2>1. Len(m.mentries) = IF nextIndex[i][j] <= Min({Len(log[i]), nextIndex[i][j]})
                          THEN Min({Len(log[i]), nextIndex[i][j]}) - nextIndex[i][j] + 1 ELSE 0
    BY <1>0, <1>1, <1>3, TypedSubSeq
  <2>2. m.mentries[k] = log[i][nextIndex[i][j] + k - 1]  BY <1>0, <1>1, <1>3, TypedSubSeq, <2>1
  <2>3. nextIndex[i][j] + k - 1 \in 1..Len(log[i])  BY <2>1, <1>0, <1>2, <1>3
  <2> QED BY <2>2, <2>3, <1>1 DEF JB1
<1>5. \A k \in 1..Len(m.mlog) : m.mlog[k].term <= m.mterm  BY <1>1 DEF JB1
<1>6. JB2one(m)  BY <1>1, <1>4, <1>5, MsgDistinct DEF JB2one
<1>7. DOMAIN messages' \subseteq DOMAIN messages \cup {m}  BY <1>1, SendDomain
<1>8. JB2'  BY <1>6, <1>7, JB2Pres
<1> QED BY <1>8 DEF JFacts, LogCond, VoterCond, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA JFHandleRVReq ==
  ASSUME JB2, TypeOK, IT, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         HandleRequestVoteRequest(i, j, m)  PROVE JFacts
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse /\ r.mterm = currentTerm[i]
              /\ r.mstageEntries = PastStageEntries(i, m.mterm) /\ m.mterm <= currentTerm[i]
  BY DEF HandleRequestVoteRequest
<1>2. \A e \in r.mstageEntries : e.term < r.mterm
  <2> SUFFICES ASSUME NEW e \in r.mstageEntries PROVE e.term < r.mterm  OBVIOUS
  <2>1. e.term < m.mterm /\ e \in stageEntries[i]  BY <1>1 DEF PastStageEntries
  <2>2. e.term \in Nat  BY <2>1 DEF IT, ITb, I3, StgOK
  <2>3. m.mterm \in Nat /\ currentTerm[i] \in Nat  BY DEF TypeOK, MsgOK
  <2> QED BY <2>1, <2>2, <2>3, <1>1, SMT
<1>3. JB2one(r)  BY <1>1, <1>2, MsgDistinct DEF JB2one
<1>4. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <1>1, ReplyDomain
<1>5. JB2'  BY <1>3, <1>4, JB2Pres
<1> QED BY <1>5 DEF JFacts, LogCond, VoterCond, HandleRequestVoteRequest, serverVars, candidateVars, logVars

LEMMA JFHandleRVResp ==
  ASSUME JB2, TypeOK, IT, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, m.msource = j, m.mdest = i,
         HandleRequestVoteResponse(i, j, m)  PROVE JFacts
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1>2. JB2'  BY <1>1, JB2Pres
<1>3. voterStageEntries' = [voterStageEntries EXCEPT ![i][j] = voterStageEntries[i][j] \cup m.mstageEntries]
  BY DEF HandleRequestVoteResponse
<1>4. m.mterm = currentTerm[i] /\ UNCHANGED <<log, currentTerm>>
  BY DEF HandleRequestVoteResponse, serverVars, logVars
<1>5. \A e \in m.mstageEntries : e.term < m.mterm  BY DEF JB2, JB2one
<1>6. VoterCond
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW e \in voterStageEntries'[a][b]
               PROVE  e \in voterStageEntries[a][b] \/ e.term < currentTerm'[a]
    BY DEF VoterCond
  <2>1. DOMAIN voterStageEntries = Server /\ \A x \in Server : DOMAIN voterStageEntries[x] = Server
    BY DEF IT, ITb, I0
  <2>2. CASE a = i /\ b = j  BY <2>2, <1>3, <1>4, <1>5, <2>1
  <2>3. CASE ~(a = i /\ b = j)  BY <2>3, <1>3, <2>1
  <2> QED BY <2>2, <2>3
<1> QED BY <1>2, <1>6, <1>4 DEF JFacts, LogCond


LEMMA JFHandleAEReq ==
  ASSUME JB1, JB2, TypeOK, IT, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(i, j, m)
  PROVE  JFacts
<1>0. UNCHANGED <<voterStageEntries, currentTerm, state>> \/ state' = [state EXCEPT ![i] = Follower]
  BY DEF HandleAppendEntriesRequest, serverVars, candidateVars
<1>1. UNCHANGED voterStageEntries  BY DEF HandleAppendEntriesRequest, candidateVars
<1>2. JB2one(m)  BY DEF JB2
<1>3. \/ /\ UNCHANGED log
         /\ \/ UNCHANGED messages
            \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
      \/ /\ m.mentries # << >>
         /\ Len(log[i]) >= m.mprevLogIndex + 1
         /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
         /\ UNCHANGED <<messages, serverVars>> /\ state[i] = Follower /\ m.mterm = currentTerm[i]
      \/ /\ m.mentries # << >>
         /\ Len(log[i]) = m.mprevLogIndex
         /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
         /\ UNCHANGED <<messages, serverVars>> /\ state[i] = Follower /\ m.mterm = currentTerm[i]
  <2> DEFINE r1 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                    mmatchIndex |-> 0, msource |-> i, mdest |-> j]
  <2> DEFINE r2 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
  <2>1. \/ /\ UNCHANGED log /\ Reply(r1, m)
        \/ /\ UNCHANGED log /\ Reply(r2, m)
        \/ UNCHANGED <<log, messages>>
        \/ /\ m.mentries # << >>
           /\ Len(log[i]) >= m.mprevLogIndex + 1
           /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
           /\ UNCHANGED <<messages, serverVars>> /\ state[i] = Follower /\ m.mterm = currentTerm[i]
        \/ /\ m.mentries # << >>
           /\ Len(log[i]) = m.mprevLogIndex
           /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
           /\ UNCHANGED <<messages, serverVars>> /\ state[i] = Follower /\ m.mterm = currentTerm[i]
    BY DEF HandleAppendEntriesRequest, serverVars, logVars
  <2> QED BY <2>1, MsgDistinct DEF r1, r2
\* The common part: messages.
<1>4. JB2'
  <2>1. CASE UNCHANGED messages  BY <2>1, JB2Pres DEF JB2
  <2>2. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
    <3>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <2>2
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <3>1, ReplyDomain
    <3>3. JB2one(r)  BY <3>1, MsgDistinct DEF JB2one
    <3> QED BY <3>2, <3>3, JB2Pres
  <2> QED BY <1>3, <2>1, <2>2
<1>5. LogCond
  <2>1. CASE UNCHANGED log  BY <2>1 DEF LogCond
  <2>2. CASE ~UNCHANGED log
    <3>1. Typed(log[i]) /\ Typed(m.mentries)  BY DEF IT, ITb, I1, I6, MTy
    <3>2. DOMAIN log = Server  BY DEF IT, ITb, I0
    <3>3. \A k \in Server : k # i => log'[k] = log[k]
      BY <2>2, <1>3, <3>2 DEF LogCond
    <3>4. state[i] = Follower /\ m.mterm = currentTerm[i] /\ UNCHANGED <<state, currentTerm>>
      BY <2>2, <1>3 DEF serverVars
    <3>5. CASE m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
                /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
      <4>1. Len(log[i]) \in Nat /\ Len(log[i]) >= 1  BY <3>1, <3>5, TypedLen, IT DEF IT, ITb, I6, MTy
      <4>2. log'[i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]  BY <3>5, <3>2
      <4>3. \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm'[i]
        <5> SUFFICES ASSUME NEW k \in 1..Len(log'[i]) PROVE log'[i][k].term <= currentTerm'[i]  OBVIOUS
        <5>1. Len(log'[i]) = Len(log[i]) - 1  BY <4>1, <4>2, <3>1, TypedPrefix
        <5>2. k \in 1..Len(log[i]) /\ log'[i][k] = log[i][k]  BY <4>1, <4>2, <5>1, <3>1, TypedPrefix
        <5> QED BY <5>2, <3>4 DEF JB1
      <4> QED BY <4>3, <3>4, StateAssm, <3>3 DEF LogCond
    <3>6. CASE m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex
                /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
      <4>1. Len(m.mentries) \in Nat /\ Len(m.mentries) >= 1
        <5>1. PICK S : m.mentries \in Seq(S)  BY <3>1 DEF Typed, IsSeq
        <5> QED BY <5>1, <3>6, EmptySeq, <3>1, TypedLen
      <4>2. Ent(m.mentries[1]) /\ m.mentries[1].term <= m.mterm
        BY <4>1, <3>1, <1>2 DEF Typed, JB2one
      <4>3. Typed(Append(log[i], m.mentries[1])) /\ Len(Append(log[i], m.mentries[1])) = Len(log[i]) + 1
            /\ \A k \in 1..Len(log[i]) : Append(log[i], m.mentries[1])[k] = log[i][k]
            /\ Append(log[i], m.mentries[1])[Len(log[i]) + 1] = m.mentries[1]
        BY <3>1, <4>2, TypedAppend
      <4>3b. Append(log[i], m.mentries[1])[Len(log[i]) + 1] = m.mentries[1]  BY <3>1, <4>2, TypedAppend
      <4>4. log'[i] = Append(log[i], m.mentries[1])  BY <3>6, <3>2
      <4>5. \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm'[i]
        <5> SUFFICES ASSUME NEW k \in 1..Len(log'[i]) PROVE log'[i][k].term <= currentTerm'[i]  OBVIOUS
        <5>1. Len(log[i]) \in Nat  BY <3>1, TypedLen
        <5>2. CASE k <= Len(log[i])  BY <5>2, <4>3, <4>4, <5>1, <3>4 DEF JB1
        <5>3. CASE ~(k <= Len(log[i]))
          <6>1. k = Len(log[i]) + 1  BY <5>3, <4>3, <4>4, <5>1
          <6>2. log'[i][k] = m.mentries[1]  BY <6>1, <4>3b, <4>4
          <6>3. currentTerm'[i] = currentTerm[i]  BY <3>4
          <6> QED BY <6>2, <6>3, <4>2, <3>4
        <5> QED BY <5>2, <5>3
      <4> QED BY <4>5, <3>4, StateAssm, <3>3 DEF LogCond
    <3> QED BY <1>3, <2>2, <3>5, <3>6
  <2> QED BY <2>1, <2>2
<1>6. VoterCond  BY <1>1 DEF VoterCond
<1> QED BY <1>4, <1>5, <1>6 DEF JFacts


LEMMA JFClientRequest ==
  ASSUME JB1, JB2, TypeOK, IT, NEW i \in Server, NEW v \in Value, ClientRequest(i, v)  PROVE JFacts
<1>1. UNCHANGED <<messages, serverVars, candidateVars>>  BY DEF ClientRequest
<1>2. JB2'  BY <1>1, JB2Pres DEF JB2, JB2one
<1>3. VoterCond  BY <1>1 DEF VoterCond, candidateVars
<1>4. LogCond
  <2>1. CASE state[i] = Leader
    <3> DEFINE entry == [term |-> currentTerm[i], value |-> v, canonicalized |-> FALSE]
    <3>1. log' = [log EXCEPT ![i] = Append(log[i], entry)]  BY <2>1, StateAssm DEF ClientRequest
    <3>2. Typed(log[i]) /\ Ent(entry)  BY DEF IT, ITb, I1, TypeOK, Ent
    <3>3. Typed(Append(log[i], entry)) /\ Len(Append(log[i], entry)) = Len(log[i]) + 1
      BY <3>2, TypedAppend
    <3>3a. \A k \in 1..Len(log[i]) : Append(log[i], entry)[k] = log[i][k]  BY <3>2, TypedAppend
    <3>3b. Append(log[i], entry)[Len(log[i]) + 1] = entry  BY <3>2, TypedAppend
    <3>4. DOMAIN log = Server  BY DEF IT, ITb, I0
    <3>5. state' = state /\ currentTerm' = currentTerm  BY <1>1 DEF serverVars
    <3>6. \A k \in Server : k # i => log'[k] = log[k]  BY <3>1, <3>4
    <3>7. \A k \in 1..Len(log'[i]) : log'[i][k].term <= currentTerm'[i]
      <4> SUFFICES ASSUME NEW k \in 1..Len(log'[i]) PROVE log'[i][k].term <= currentTerm'[i]  OBVIOUS
      <4>1. log'[i] = Append(log[i], entry)  BY <3>1, <3>4
      <4>2. Len(log[i]) \in Nat  BY <3>2, TypedLen
      <4>3. CASE k <= Len(log[i])  BY <4>3, <4>1, <3>3a, <3>5 DEF JB1
      <4>4. CASE ~(k <= Len(log[i]))
        <5>1. k = Len(log[i]) + 1  BY <4>4, <3>3, <4>1, <4>2
        <5> QED BY <5>1, <3>3b, <4>1, <3>5 DEF TypeOK
      <4> QED BY <4>3, <4>4
    <3>8. state'[i] \notin {Candidate, Proleptor}  BY <3>5, <2>1, StateAssm
    <3> QED BY <3>6, <3>7, <3>8 DEF LogCond
  <2>2. CASE state[i] # Leader
    <3>1. state[i] = Proleptor  BY <2>2 DEF ClientRequest
    <3>2. UNCHANGED log  BY <3>1, StateAssm DEF ClientRequest, logVars
    <3> QED BY <3>2 DEF LogCond
  <2> QED BY <2>1, <2>2
<1> QED BY <1>2, <1>3, <1>4 DEF JFacts

LEMMA JFStart ==
  ASSUME TypeOK, IT, JB1, JB2, NEW i \in Server, NEW xlog, Typed(xlog),
         \A k \in 1..Len(xlog) : xlog[k].term <= currentTerm[i],
         StartLeadership(i, xlog)
  PROVE  JFacts
<1>1. UNCHANGED <<messages, candidateVars, currentTerm>>  BY DEF StartLeadership
<1>2. state' = [state EXCEPT ![i] = Leader] /\ log' = [log EXCEPT ![i] = xlog]  BY DEF StartLeadership
<1>3. DOMAIN log = Server /\ DOMAIN state = Server  BY DEF IT, ITb, I0, TypeOK
<1>4. JB2'  BY <1>1, JB2Pres DEF JB2, JB2one
<1>5. VoterCond  BY <1>1 DEF VoterCond, candidateVars
<1>6. LogCond
  <2> SUFFICES ASSUME NEW k \in Server
               PROVE  log'[k] = log[k] \/ (state'[k] \notin {Candidate, Proleptor}
                        /\ \A n \in 1..Len(log'[k]) : log'[k][n].term <= currentTerm'[k])
    BY DEF LogCond
  <2>1. CASE k = i
    <3>1. log'[i] = xlog /\ state'[i] = Leader  BY <1>2, <1>3
    <3> QED BY <3>1, <2>1, <1>1, StateAssm
  <2>2. CASE k # i  BY <2>2, <1>2, <1>3
  <2> QED BY <2>1, <2>2
<1> QED BY <1>4, <1>5, <1>6 DEF JFacts

LEMMA JFBecomeLeaderP ==
  ASSUME TypeOK, IT, JB1, JB2, NEW i \in Server, BecomeLeaderFromProleptor(i)  PROVE JFacts
<1>1. PICK xlog : xlog = log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i])
                  /\ StartLeadership(i, xlog) /\ state[i] = Proleptor
  BY DEF BecomeLeaderFromProleptor
<1>2. StgSet(stageEntries[i]) /\ BoundOK(stageEntries[i])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF IT, ITb, I4
  <2> QED BY <2>1 DEF IT, ITb, I3, StgSet, BoundOK
<1>3. currentTerm[i] \in Nat  BY DEF TypeOK
<1>4. Typed(CanonicalLogEntries(stageEntries[i], currentTerm[i]))
      /\ Len(CanonicalLogEntries(stageEntries[i], currentTerm[i])) = MaxStageEntrySeq(stageEntries[i], currentTerm[i])
  BY <1>2, <1>3, CLETyped
<1>4a. \A k \in 1..MaxStageEntrySeq(stageEntries[i], currentTerm[i]) :
         CanonicalLogEntries(stageEntries[i], currentTerm[i])[k].term = currentTerm[i]
  BY <1>2, <1>3, CLETyped
<1>5. Typed(log[i])  BY DEF IT, ITb, I1
<1>6. Typed(xlog) /\ Len(xlog) = Len(log[i]) + Len(CanonicalLogEntries(stageEntries[i], currentTerm[i]))
  BY <1>1, <1>4, <1>5, TypedConcat
<1>6a. \A k \in 1..Len(log[i]) : xlog[k] = log[i][k]  BY <1>1, <1>4, <1>5, TypedConcat
<1>6b. \A k \in 1..Len(CanonicalLogEntries(stageEntries[i], currentTerm[i])) :
         xlog[Len(log[i]) + k] = CanonicalLogEntries(stageEntries[i], currentTerm[i])[k]
  BY <1>1, <1>4, <1>5, TypedConcat
<1>7. \A k \in 1..Len(xlog) : xlog[k].term <= currentTerm[i]
  <2> SUFFICES ASSUME NEW k \in 1..Len(xlog) PROVE xlog[k].term <= currentTerm[i]  OBVIOUS
  <2>1. Len(log[i]) \in Nat  BY <1>5, TypedLen
  <2>2. CASE k <= Len(log[i])
    <3>1. xlog[k] = log[i][k]  BY <2>2, <1>6a
    <3> QED BY <3>1, <2>2 DEF JB1
  <2>3. CASE ~(k <= Len(log[i]))
    <3>1. k - Len(log[i]) \in 1..Len(CanonicalLogEntries(stageEntries[i], currentTerm[i]))
      BY <2>3, <1>6, <2>1, <1>4, TypedLen
    <3>2. xlog[Len(log[i]) + (k - Len(log[i]))] = CanonicalLogEntries(stageEntries[i], currentTerm[i])[k - Len(log[i])]
      BY <3>1, <1>6b
    <3>3. CanonicalLogEntries(stageEntries[i], currentTerm[i])[k - Len(log[i])].term = currentTerm[i]
      BY <3>1, <1>4, <1>4a
    <3> QED BY <3>2, <3>3, <2>1, <1>3
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>6, <1>7, JFStart


LEMMA JFBecomeLeaderC ==
  ASSUME TypeOK, IT, JB1, JB2, JB3, NEW i \in Server, BecomeLeaderFromCandidate(i)  PROVE JFacts
<1> DEFINE Z == CanonicalizableStageEntries(i)
<1>1. PICK xlog : xlog = Canonicalize(log[i], Z) /\ IsLogReadyForLeadership(log[i], Z)
                  /\ StartLeadership(i, xlog) /\ state[i] = Candidate
  BY DEF BecomeLeaderFromCandidate
<1>2. StgSet(Z) /\ BoundOK(Z)
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF IT, ITb, I4
  <2>2. \A e \in Z : \E j \in Server : \E k \in Server : e \in voterStageEntries[i][j] /\ e \in stageEntries[k]
    BY DEF CanonicalizableStageEntries, IT, ITb, I0, I5
  <2>3. StgSet(Z)  BY <2>2 DEF IT, ITb, I3, StgSet
  <2>4. BoundOK(Z)  BY <2>1, <2>2 DEF BoundOK
  <2> QED BY <2>3, <2>4
<1>3. Typed(log[i])  BY DEF IT, ITb, I1
<1>4. Typed(xlog)  BY <1>1, <1>2, <1>3, CanonTyped
<1>5. \A e \in Z : e.term < currentTerm[i]
  BY DEF CanonicalizableStageEntries, JB3, IT, ITb, I0
<1>6. \A k \in 1..Len(xlog) : xlog[k].term <= currentTerm[i]
  <2> SUFFICES ASSUME NEW k \in 1..Len(xlog) PROVE xlog[k].term <= currentTerm[i]  OBVIOUS
  <2>1. CASE ~IsLogBehindStages(log[i], Z)
    <3>1. xlog = log[i]  BY <2>1, <1>1 DEF Canonicalize
    <3> QED BY <3>1 DEF JB1
  <2>2. CASE IsLogBehindStages(log[i], Z)
    <3>1. Z # {}  BY <2>2 DEF IsLogBehindStages
    <3> DEFINE lat == LatestStageEntry(Z)
    <3>2. lat \in Z /\ MaxStageEntrySeq(Z, lat.term) = lat.seq  BY <3>1, <1>2, LatestProps
    <3>3. StgOK(lat)  BY <3>2, <1>2 DEF StgSet
    <3>4. lat.baseIndex \in Nat /\ lat.term \in Nat  BY <3>3 DEF StgOK
    <3>5. Len(log[i]) \in Nat  BY <1>3, TypedLen
    <3>6. lat.baseIndex <= Len(log[i])
      <4>1. lat.baseIndex = 0 \/ (lat.baseIndex > 0 /\ lat.baseIndex <= Len(log[i]))
        BY <2>2, <1>1 DEF IsLogReadyForLeadership
      <4> QED BY <4>1, <3>5
    <3>7. xlog = SubSeq(log[i], 1, lat.baseIndex) \o CanonicalLogEntries(Z, lat.term)
      BY <2>2, <1>1 DEF Canonicalize
    <3>8. Typed(SubSeq(log[i], 1, lat.baseIndex)) /\ Len(SubSeq(log[i], 1, lat.baseIndex)) = lat.baseIndex
      BY <3>4, <3>6, <1>3, TypedSubSeq
    <3>8a. \A n \in 1..lat.baseIndex : SubSeq(log[i], 1, lat.baseIndex)[n] = log[i][n]
      BY <3>4, <3>6, <1>3, TypedSubSeq
    <3>9. Typed(CanonicalLogEntries(Z, lat.term)) /\ Len(CanonicalLogEntries(Z, lat.term)) = MaxStageEntrySeq(Z, lat.term)
      BY <3>2, <3>4, <1>2, CLETyped
    <3>9a. \A n \in 1..MaxStageEntrySeq(Z, lat.term) : CanonicalLogEntries(Z, lat.term)[n].term = lat.term
      BY <3>2, <3>4, <1>2, CLETyped
    <3>10. Len(xlog) = lat.baseIndex + Len(CanonicalLogEntries(Z, lat.term))
      BY <3>7, <3>8, <3>9, TypedConcat
    <3>10a. \A n \in 1..lat.baseIndex : xlog[n] = SubSeq(log[i], 1, lat.baseIndex)[n]
      BY <3>7, <3>8, <3>9, TypedConcat
    <3>10b. \A n \in 1..Len(CanonicalLogEntries(Z, lat.term)) :
              xlog[lat.baseIndex + n] = CanonicalLogEntries(Z, lat.term)[n]
      BY <3>7, <3>8, <3>9, TypedConcat
    <3>11. CASE k <= lat.baseIndex
      <4>0. k \in 1..lat.baseIndex  BY <3>11, <3>10, <3>4, <3>9, TypedLen
      <4>1a. xlog[k] = log[i][k]  BY <4>0, <3>10a, <3>8a
      <4>1b. k \in 1..Len(log[i])  BY <4>0, <3>6, <3>5, <3>4, SMT
      <4>1. xlog[k] = log[i][k] /\ k \in 1..Len(log[i])  BY <4>1a, <4>1b
      <4> QED BY <4>1 DEF JB1
    <3>12. CASE ~(k <= lat.baseIndex)
      <4>1. k - lat.baseIndex \in 1..Len(CanonicalLogEntries(Z, lat.term))  BY <3>12, <3>10, <3>4, <3>9, TypedLen
      <4>2. xlog[lat.baseIndex + (k - lat.baseIndex)] = CanonicalLogEntries(Z, lat.term)[k - lat.baseIndex]  BY <4>1, <3>10b
      <4>3. CanonicalLogEntries(Z, lat.term)[k - lat.baseIndex].term = lat.term  BY <4>1, <3>9, <3>9a
      <4>4. lat.term < currentTerm[i]  BY <3>2, <1>5
      <4> QED BY <4>2, <4>3, <4>4, <3>4 DEF TypeOK
    <3> QED BY <3>11, <3>12
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>4, <1>6, JFStart


JSF ==
  /\ \A i \in Server : state'[i] \in {Candidate, Proleptor} =>
        \/ state[i] = state'[i] /\ currentTerm'[i] = currentTerm[i]
        \/ currentTerm'[i] > currentTerm[i]
  /\ \A i \in Server : state'[i] = Proleptor =>
        \/ state[i] = Proleptor /\ currentTerm'[i] = currentTerm[i]
        \/ ProleptorOf(currentTerm'[i]) = i

THEOREM JSFacts == TypeOK /\ IT /\ PNext => JSF
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE JSF  OBVIOUS
<1>1. LCases  BY LCasesThm
<1>2. CASE LFr
  <2>1. \A i \in Server : state'[i] = Proleptor =>
          \/ state[i] = Proleptor /\ currentTerm'[i] = currentTerm[i]
          \/ ProleptorOf(currentTerm'[i]) = i
    <3> SUFFICES ASSUME NEW i \in Server, state'[i] = Proleptor
                 PROVE  \/ state[i] = Proleptor /\ currentTerm'[i] = currentTerm[i]
                        \/ ProleptorOf(currentTerm'[i]) = i
      OBVIOUS
    <3>1. \/ state[i] = Proleptor /\ currentTerm'[i] = currentTerm[i]
          \/ state[i] = Follower /\ ProleptorOf(currentTerm[i] + 1) = i /\ currentTerm'[i] = currentTerm[i] + 1
      BY <1>2 DEF LFr
    <3> QED BY <3>1
  <2> QED BY <1>2, <2>1 DEF LFr, JSF
<1>3. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>3
  <2>2. state' = state /\ currentTerm' = currentTerm  BY <2>1 DEF ClientRequest, serverVars
  <2> QED BY <2>2 DEF JSF
<1>4. CASE \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
  <2>0. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <1>4
  <2>1. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <2>0
  <2>2. state' = [state EXCEPT ![i] = Leader] /\ UNCHANGED currentTerm  BY <2>1 DEF StartLeadership
  <2>3. DOMAIN state = Server  BY DEF TypeOK
  <2> QED BY <2>2, <2>3, StateAssm DEF JSF
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF LCases

THEOREM JStep ==
  ASSUME TypeOK, Inv, IT, JB, PNext
  PROVE  JB'
<1>0. TypeOK' /\ Inv'  BY StepInv
<1>0a. IT'  BY ITStep
<1>0b. \A k \in Server : currentTerm'[k] >= currentTerm[k]  BY GoodStep DEF Good
<1>1. JSF  BY JSFacts
<1>2. JFacts
  <2>1. \/ \E i \in Server : Restart(i)
        \/ \E i \in Server : Timeout(i)
        \/ \E i, j \in Server : RequestVote(i, j)
        \/ \E i, j \in Server : RequestLeadership(i, j)
        \/ \E i \in Server : BecomeLeader(i)
        \/ \E i \in Server, v \in Value : ClientRequest(i, v)
        \/ \E i, j \in Server : AppendStageEntries(i, j)
        \/ \E i \in Server : AdvanceCommitIndex(i)
        \/ \E i, j \in Server : AppendEntries(i, j)
        \/ \E m \in DOMAIN messages : Receive(m)
        \/ \E m \in DOMAIN messages : DuplicateMessage(m)
        \/ \E m \in DOMAIN messages : DropMessage(m)
    BY DEF PNext, Next
  <2>2. CASE \E i \in Server : Restart(i)  BY <2>2, JFRestart DEF JB
  <2>3. CASE \E i \in Server : Timeout(i)  BY <2>3, JFTimeout DEF JB
  <2>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <2>4, JFRequestVote DEF JB
  <2>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <2>5, JFRequestLeadership DEF JB
  <2>6. CASE \E i \in Server : BecomeLeader(i)
    <3>1. PICK i \in Server : BecomeLeader(i)  BY <2>6
    <3> QED BY <3>1, JFBecomeLeaderP, JFBecomeLeaderC DEF BecomeLeader, JB
  <2>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <2>7, JFClientRequest DEF JB
  <2>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <2>8, JFAppendStageEntries DEF JB
  <2>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <2>9, JFAdvance DEF JB
  <2>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <2>10, JFAppendEntries DEF JB
  <2>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <2>11, JFDuplicate DEF JB
  <2>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <2>12, JFDrop DEF JB
  <2>13. CASE \E m \in DOMAIN messages : Receive(m)
    <3>1. PICK m \in DOMAIN messages : Receive(m)  BY <2>13
    <3>2. m.mdest \in Server /\ m.msource \in Server  BY <3>1 DEF TypeOK, MsgOK
    <3>3. Receive(m) <=> (
            \/ UpdateTerm(m.mdest, m.msource, m)
            \/ m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
            \/ m.mtype = RequestVoteResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestVoteResponse(m.mdest, m.msource, m))
            \/ m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m)
            \/ m.mtype = RequestLeadershipResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestLeadershipResponse(m.mdest, m.msource, m))
            \/ m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
            \/ m.mtype = AppendEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendEntriesResponse(m.mdest, m.msource, m))
            \/ m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m)
            \/ m.mtype = AppendStageEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendStageEntriesResponse(m.mdest, m.msource, m)))
      BY DEF Receive
    <3>5. UpdateTerm(m.mdest, m.msource, m) => JFacts  BY <3>2, JFUpdateTerm DEF JB, JFacts
    <3>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => JFacts  BY <3>1, <3>2, JFHandleRVReq DEF JB
    <3>7. m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m) => JFacts
      BY <3>1, <3>2, JFHandleRVResp DEF JB
    <3>8. DropStaleResponse(m.mdest, m.msource, m) => JFacts  BY <3>2, JFDropStale DEF JB
    <3>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => JFacts  BY <3>2, JFHandleRLReq DEF JB
    <3>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => JFacts  BY <3>2, JFHandleRLResp DEF JB
    <3>11. m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) => JFacts
      BY <3>1, <3>2, JFHandleAEReq DEF JB
    <3>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => JFacts  BY <3>2, JFHandleAEResp DEF JB
    <3>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => JFacts  BY <3>2, JFHandleASEReq DEF JB
    <3>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => JFacts  BY <3>2, JFHandleASEResp DEF JB
    <3> QED BY <3>1, <3>3, <3>5, <3>6, <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, <3>13, <3>14
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13
<1>3. JB2'  BY <1>2 DEF JFacts
<1>4. JB1' /\ JB3' /\ JB4'
  <2>1. LogCond /\ VoterCond  BY <1>2 DEF JFacts
  <2> QED BY <1>0, <1>0a, <1>0b, <1>1, <2>1, JBState DEF JB, LogCond, VoterCond, JSF
<1> QED BY <1>3, <1>4 DEF JB


\* Fact 6 (Ongaro Lemma 6, strengthened) and the role invariant, for all reachable states.
THEOREM Fact6 == PSpec => [](TypeOK /\ Inv /\ IT /\ LInv /\ JB)
<1>1. PInit => TypeOK /\ Inv /\ IT /\ LInv /\ JB
  BY InitInv, InitIT, LInit, JInit
<1>2. TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ [PNext]_<<vars, vh>> => (TypeOK /\ Inv /\ IT /\ LInv /\ JB)'
  <2> SUFFICES ASSUME TypeOK, Inv, IT, LInv, JB, [PNext]_<<vars, vh>> PROVE (TypeOK /\ Inv /\ IT /\ LInv /\ JB)'
    OBVIOUS
  <2>1. CASE PNext  BY <2>1, StepInv, ITStep, LStepInv, JStep
  <2>2. CASE UNCHANGED <<vars, vh>>
    BY <2>2 DEF TypeOK, Inv, IT, ITb, I0, I1, I2, I3, I4, I5, I6, I7, MTy, LInv, LInv1, LInv2, LInv3,
                JB, JB1, JB2, JB2one, JB3, JB4,
                vars, serverVars, candidateVars, leaderVars, logVars, stageVars, MsgOK, IsGrant
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, PTL DEF PSpec

=============================================================================
