------------------------------ MODULE ProlepsisLao ------------------------------
(***************************************************************************)
(* Fact 3 (Leader Append-Only, Ongaro Lemma 3) for the history-extended    *)
(* spec, plus the bookkeeping facts about election records that the later  *)
(* modules need:                                                           *)
(*   LInv1: a Leader's log extends the elog recorded at its election.      *)
(*   LInv2: an election record's term is <= the leader's term, and < it    *)
(*          while the leader is Candidate/Proleptor.                       *)
(*   LInv3: two election records with the same term are equal (E_u).       *)
(***************************************************************************)
EXTENDS ProlepsisIT

\* a is a prefix of b
Pre(a, b) == Len(a) <= Len(b) /\ \A k \in 1..Len(a) : a[k] = b[k]

LEMMA PreRefl ==
  ASSUME NEW a, Typed(a)
  PROVE  Pre(a, a)
BY TypedLen DEF Pre

LEMMA PreTrans ==
  ASSUME NEW a, NEW b, NEW c, Typed(a), Typed(b), Typed(c), Pre(a, b), Pre(b, c)
  PROVE  Pre(a, c)
<1>1. Len(a) \in Nat /\ Len(b) \in Nat /\ Len(c) \in Nat  BY TypedLen
<1> QED BY <1>1 DEF Pre

LEMMA PreAppend ==
  ASSUME NEW l, NEW x, Typed(l), Ent(x)
  PROVE  Pre(l, Append(l, x))
<1>1. Len(Append(l, x)) = Len(l) + 1 /\ \A k \in 1..Len(l) : Append(l, x)[k] = l[k]
  BY TypedAppend
<1>2. Len(l) \in Nat  BY TypedLen
<1> QED BY <1>1, <1>2 DEF Pre

LInv1 == \A i \in Server : state[i] = Leader =>
           \E e \in elections : e.eleader = i /\ e.eterm = currentTerm[i] /\ Pre(e.elog, log[i])

LInv2 == \A e \in elections :
           /\ e.eterm <= currentTerm[e.eleader]
           /\ state[e.eleader] \in {Candidate, Proleptor} => e.eterm < currentTerm[e.eleader]

LInv3 == \A e1, e2 \in elections : e1.eterm = e2.eterm => e1 = e2

-----------------------------------------------------------------------------
\* One-step facts about Leaders.
StepL ==
  \A i \in Server : state'[i] = Leader =>
    \/ /\ state[i] = Leader /\ currentTerm'[i] = currentTerm[i]
       /\ Pre(log[i], log'[i]) /\ elections \subseteq elections'
    \/ /\ state[i] \in {Candidate, Proleptor} /\ currentTerm'[i] = currentTerm[i]
       /\ \E e \in elections' : e.eleader = i /\ e.eterm = currentTerm[i] /\ e.elog = log'[i]

\* the frame: nobody becomes Leader, term/log of Leaders unchanged
LEMMA StepLFrame ==
  ASSUME TypeOK, IT,
         \A i \in Server : state'[i] = Leader => (state[i] = Leader /\ currentTerm'[i] = currentTerm[i]
                                                    /\ log'[i] = log[i]),
         elections' = elections
  PROVE  StepL
<1> SUFFICES ASSUME NEW i \in Server, state'[i] = Leader
             PROVE  /\ state[i] = Leader /\ currentTerm'[i] = currentTerm[i]
                    /\ Pre(log[i], log'[i]) /\ elections \subseteq elections'
    BY DEF StepL
<1>1. Typed(log[i])  BY DEF IT, ITb, I1
<1> QED BY <1>1, PreRefl


LFr == /\ \A i \in Server : state'[i] = Leader =>
          (state[i] = Leader /\ currentTerm'[i] = currentTerm[i] /\ log'[i] = log[i])
       /\ elections' = elections
       /\ \A i \in Server : state'[i] \in {Candidate, Proleptor} =>
          \/ state[i] = state'[i] /\ currentTerm'[i] = currentTerm[i]
          \/ currentTerm'[i] > currentTerm[i]
       /\ \A i \in Server : state[i] \in {Candidate, Proleptor} => log'[i] = log[i]
       /\ \A i \in Server : state'[i] = Proleptor =>
          \/ state[i] = Proleptor /\ currentTerm'[i] = currentTerm[i]
          \/ state[i] = Follower /\ ProleptorOf(currentTerm[i] + 1) = i /\ currentTerm'[i] = currentTerm[i] + 1

LEMMA LFrSame ==
  ASSUME UNCHANGED <<state, currentTerm, log, elections>>
  PROVE  LFr
BY DEF LFr

LEMMA LFrFollower ==
  ASSUME UNCHANGED <<currentTerm, log, elections>>,
         NEW k \in Server, state' = [state EXCEPT ![k] = Follower],
         state \in [Server -> {Follower, Candidate, Leader, Proleptor}]
  PROVE  LFr
<1>1. DOMAIN state = Server  OBVIOUS
<1> QED BY <1>1, StateAssm DEF LFr

LEMMA LRestart ==
  ASSUME TypeOK, NEW i \in Server, Restart(i)  PROVE LFr
BY LFrFollower DEF Restart, TypeOK

LEMMA LRequestVote ==
  ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j)  PROVE LFr
BY LFrSame DEF RequestVote, serverVars, logVars, leaderVars

LEMMA LRequestLeadership ==
  ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j)  PROVE LFr
BY LFrSame DEF RequestLeadership, serverVars, logVars, leaderVars

LEMMA LAppendStageEntries ==
  ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)  PROVE LFr
BY LFrSame DEF AppendStageEntries, serverVars, logVars, leaderVars

LEMMA LAdvance ==
  ASSUME NEW i \in Server, AdvanceCommitIndex(i)  PROVE LFr
BY LFrSame DEF AdvanceCommitIndex, serverVars, leaderVars

LEMMA LAppendEntries ==
  ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j)  PROVE LFr
BY LFrSame DEF AppendEntries, serverVars, logVars, leaderVars

LEMMA LDuplicate ==
  ASSUME NEW m, DuplicateMessage(m)  PROVE LFr
BY LFrSame DEF DuplicateMessage, serverVars, logVars, leaderVars

LEMMA LDrop ==
  ASSUME NEW m, DropMessage(m)  PROVE LFr
BY LFrSame DEF DropMessage, serverVars, logVars, leaderVars

LEMMA LDropStale ==
  ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m)  PROVE LFr
BY LFrSame DEF DropStaleResponse, serverVars, logVars, leaderVars

LEMMA LHandleRVReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m)  PROVE LFr
BY LFrSame DEF HandleRequestVoteRequest, serverVars, logVars, leaderVars

LEMMA LHandleRVResp ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m)  PROVE LFr
BY LFrSame DEF HandleRequestVoteResponse, serverVars, logVars, leaderVars

LEMMA LHandleRLReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m)  PROVE LFr
BY LFrSame DEF HandleRequestLeadershipRequest, serverVars, logVars, leaderVars

LEMMA LHandleRLResp ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m)  PROVE LFr
BY LFrSame DEF HandleRequestLeadershipResponse, serverVars, logVars, leaderVars

LEMMA LHandleAEResp ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m)  PROVE LFr
BY LFrSame DEF HandleAppendEntriesResponse, serverVars, logVars, leaderVars

LEMMA LHandleASEReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m)  PROVE LFr
BY LFrSame DEF HandleAppendStageEntriesRequest, serverVars, logVars, leaderVars

LEMMA LHandleASEResp ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m)  PROVE LFr
BY LFrSame DEF HandleAppendStageEntriesResponse, serverVars, logVars, leaderVars

LEMMA LUpdateTerm ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, UpdateTerm(i, j, m)  PROVE LFr
<1>1. state' = [state EXCEPT ![i] = Follower]  BY DEF UpdateTerm
<1>2. currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]  BY DEF UpdateTerm
<1>3. UNCHANGED <<log, elections>>  BY DEF UpdateTerm, logVars, leaderVars
<1>4. state \in [Server -> {Follower, Candidate, Leader, Proleptor}]  BY DEF TypeOK
<1>5. \A k \in Server : k # i => state'[k] = state[k] /\ currentTerm'[k] = currentTerm[k]
  BY <1>1, <1>2, <1>4 DEF TypeOK
<1>6. state'[i] = Follower  BY <1>1, <1>4
<1>7. elections' = elections  BY <1>3
<1>8. \A k \in Server : state'[k] = Leader => (state[k] = Leader /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k])
  BY <1>5, <1>6, <1>3, StateAssm, <1>4
<1>9. \A k \in Server : state'[k] \in {Candidate, Proleptor} =>
          \/ state[k] = state'[k] /\ currentTerm'[k] = currentTerm[k]
          \/ currentTerm'[k] > currentTerm[k]
  BY <1>5, <1>6, <1>4, StateAssm
<1>10. \A k \in Server : state[k] \in {Candidate, Proleptor} => log'[k] = log[k]  BY <1>3
<1>11. \A k \in Server : state'[k] = Proleptor =>
          \/ state[k] = Proleptor /\ currentTerm'[k] = currentTerm[k]
          \/ state[k] = Follower /\ ProleptorOf(currentTerm[k] + 1) = k /\ currentTerm'[k] = currentTerm[k] + 1
  BY <1>5, <1>6, <1>4, StateAssm
<1> QED BY <1>7, <1>8, <1>9, <1>10, <1>11 DEF LFr


LEMMA LTimeout ==
  ASSUME TypeOK, NEW i \in Server, Timeout(i)  PROVE LFr
<1>1. state' = [state EXCEPT ![i] = IF state[i] = Follower /\ ProleptorOf(currentTerm[i] + 1) = i
                                                  THEN Proleptor ELSE Candidate]
  BY DEF Timeout
<1>2. currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]  BY DEF Timeout
<1>3. UNCHANGED <<log, elections>>  BY DEF Timeout, logVars, leaderVars
<1>4. DOMAIN state = Server /\ DOMAIN currentTerm = Server  BY DEF TypeOK
<1>5. \A k \in Server : k # i => state'[k] = state[k] /\ currentTerm'[k] = currentTerm[k]
  BY <1>1, <1>2, <1>4
<1>6. state'[i] \in {Proleptor, Candidate} /\ currentTerm'[i] = currentTerm[i] + 1 /\ currentTerm[i] \in Nat
  BY <1>1, <1>2, <1>4 DEF TypeOK
<1>7. \A k \in Server : state'[k] = Leader => (state[k] = Leader /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k])
  BY <1>5, <1>6, <1>3, StateAssm
<1>8. \A k \in Server : state'[k] \in {Candidate, Proleptor} =>
          \/ state[k] = state'[k] /\ currentTerm'[k] = currentTerm[k]
          \/ currentTerm'[k] > currentTerm[k]
  BY <1>5, <1>6
<1>9. \A k \in Server : state[k] \in {Candidate, Proleptor} => log'[k] = log[k]  BY <1>3
<1>10. \A k \in Server : state'[k] = Proleptor =>
          \/ state[k] = Proleptor /\ currentTerm'[k] = currentTerm[k]
          \/ state[k] = Follower /\ ProleptorOf(currentTerm[k] + 1) = k /\ currentTerm'[k] = currentTerm[k] + 1
  <2> SUFFICES ASSUME NEW k \in Server, state'[k] = Proleptor
               PROVE  \/ state[k] = Proleptor /\ currentTerm'[k] = currentTerm[k]
                      \/ state[k] = Follower /\ ProleptorOf(currentTerm[k] + 1) = k /\ currentTerm'[k] = currentTerm[k] + 1
    OBVIOUS
  <2>1. CASE k # i  BY <2>1, <1>5
  <2>2. CASE k = i
    <3>1. state[i] = Follower /\ ProleptorOf(currentTerm[i] + 1) = i  BY <2>2, <1>1, <1>4, StateAssm
    <3> QED BY <2>2, <3>1, <1>6
  <2> QED BY <2>1, <2>2
<1> QED BY <1>3, <1>7, <1>8, <1>9, <1>10 DEF LFr

LEMMA LHandleAEReq ==
  ASSUME TypeOK, IT, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m)  PROVE LFr
<1>0. UNCHANGED <<currentTerm, elections>>  BY DEF HandleAppendEntriesRequest, serverVars, leaderVars
<1>1. \/ state' = state
      \/ state' = [state EXCEPT ![i] = Follower]
  BY DEF HandleAppendEntriesRequest, serverVars
<1>2. \A k \in Server : state[k] # Follower => log'[k] = log[k]
  <2> SUFFICES ASSUME NEW k \in Server, state[k] # Follower PROVE log'[k] = log[k]  OBVIOUS
  <2>1. DOMAIN log = Server  BY DEF IT, ITb, I0
  <2>2. CASE k # i
    <3>1. log' = log \/ \E ll : log' = [log EXCEPT ![i] = ll]  BY DEF HandleAppendEntriesRequest, logVars
    <3> QED BY <3>1, <2>2, <2>1
  <2>3. CASE k = i
    <3>1. UNCHANGED log  BY <2>3 DEF HandleAppendEntriesRequest, TypeOK, serverVars, logVars
    <3> QED BY <3>1
  <2> QED BY <2>2, <2>3
<1>3. state \in [Server -> {Follower, Candidate, Leader, Proleptor}]  BY DEF TypeOK
<1>4. CASE state' = state
  <2>1. \A k \in Server : state[k] \in {Candidate, Proleptor} => log'[k] = log[k]  BY <1>2, StateAssm, <1>3
  <2>2. \A k \in Server : state'[k] = Leader => (state[k] = Leader /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k])
    BY <1>4, <1>0, <1>2, StateAssm, <1>3
  <2>3. \A k \in Server : state'[k] \in {Candidate, Proleptor} =>
            \/ state[k] = state'[k] /\ currentTerm'[k] = currentTerm[k]
            \/ currentTerm'[k] > currentTerm[k]
    BY <1>4, <1>0
  <2>4. \A k \in Server : state'[k] = Proleptor =>
            \/ state[k] = Proleptor /\ currentTerm'[k] = currentTerm[k]
            \/ state[k] = Follower /\ ProleptorOf(currentTerm[k] + 1) = k /\ currentTerm'[k] = currentTerm[k] + 1
    BY <1>4, <1>0
  <2> QED BY <1>0, <2>1, <2>2, <2>3, <2>4 DEF LFr
<1>5. CASE state' = [state EXCEPT ![i] = Follower]
  <2>1. \A k \in Server : state'[k] = Leader => state[k] = Leader  BY <1>5, <1>3, StateAssm
  <2>2. \A k \in Server : k # i => state'[k] = state[k]  BY <1>5, <1>3
  <2>3. state'[i] = Follower  BY <1>5, <1>3
  <2>4. \A k \in Server : state[k] \in {Candidate, Proleptor} => log'[k] = log[k]  BY <1>2, StateAssm, <1>3
  <2>5. \A k \in Server : state'[k] \in {Candidate, Proleptor} =>
            \/ state[k] = state'[k] /\ currentTerm'[k] = currentTerm[k]
            \/ currentTerm'[k] > currentTerm[k]
    BY <2>2, <2>3, <1>0, StateAssm
  <2>6. \A k \in Server : state'[k] = Proleptor =>
            \/ state[k] = Proleptor /\ currentTerm'[k] = currentTerm[k]
            \/ state[k] = Follower /\ ProleptorOf(currentTerm[k] + 1) = k /\ currentTerm'[k] = currentTerm[k] + 1
    BY <2>2, <2>3, <1>0, StateAssm
  <2>7. \A k \in Server : state'[k] = Leader => (state[k] = Leader /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k])
    BY <2>1, <2>2, <1>0, <1>2, StateAssm, <1>3
  <2> QED BY <1>0, <2>7, <2>5, <2>6, <2>4 DEF LFr
<1> QED BY <1>1, <1>4, <1>5


LEMMA LStepFromFr ==
  ASSUME TypeOK, IT, LFr
  PROVE  StepL
BY StepLFrame DEF LFr

LEMMA LClientRequest ==
  ASSUME TypeOK, IT, NEW i \in Server, NEW v \in Value, ClientRequest(i, v)  PROVE StepL
<1>0. UNCHANGED <<serverVars, elections>>
  BY DEF ClientRequest, leaderVars
<1>1. state' = state /\ currentTerm' = currentTerm  BY <1>0 DEF serverVars
<1>2. DOMAIN log = Server  BY DEF IT, ITb, I0
<1> SUFFICES ASSUME NEW k \in Server, state'[k] = Leader
             PROVE  /\ state[k] = Leader /\ currentTerm'[k] = currentTerm[k]
                    /\ Pre(log[k], log'[k]) /\ elections \subseteq elections'
  BY DEF StepL
<1>3. state[k] = Leader  BY <1>1
<1>4. Typed(log[k])  BY DEF IT, ITb, I1
<1>5. CASE k # i
  <2>1. log'[k] = log[k]
    <3>1. log' = log \/ \E ll : log' = [log EXCEPT ![i] = ll]  BY DEF ClientRequest, logVars
    <3> QED BY <3>1, <1>5, <1>2
  <2> QED BY <2>1, <1>1, <1>3, <1>4, <1>0, PreRefl
<1>6. CASE k = i
  <2>1. state[i] = Leader  BY <1>3, <1>6
  <2>2. log' = [log EXCEPT ![i] = Append(log[i], [term |-> currentTerm[i], value |-> v, canonicalized |-> FALSE])]
    BY <2>1, StateAssm DEF ClientRequest
  <2>3. Ent([term |-> currentTerm[i], value |-> v, canonicalized |-> FALSE])  BY DEF TypeOK, Ent
  <2>4. Pre(log[i], log'[i])  BY <2>2, <2>3, <1>4, <1>6, <1>2, PreAppend
  <2> QED BY <2>4, <1>1, <2>1, <1>6, <1>0
<1> QED BY <1>5, <1>6

LEMMA LStart ==
  ASSUME TypeOK, IT, NEW i \in Server, NEW xlog, state[i] \in {Candidate, Proleptor},
         StartLeadership(i, xlog)
  PROVE  StepL
<1>1. state' = [state EXCEPT ![i] = Leader] /\ log' = [log EXCEPT ![i] = xlog]
      /\ elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                        evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
      /\ UNCHANGED currentTerm
  BY DEF StartLeadership
<1>2. DOMAIN log = Server /\ DOMAIN state = Server  BY DEF IT, ITb, I0, TypeOK
<1> SUFFICES ASSUME NEW k \in Server, state'[k] = Leader
             PROVE  \/ /\ state[k] = Leader /\ currentTerm'[k] = currentTerm[k]
                       /\ Pre(log[k], log'[k]) /\ elections \subseteq elections'
                    \/ /\ state[k] \in {Candidate, Proleptor} /\ currentTerm'[k] = currentTerm[k]
                       /\ \E e \in elections' : e.eleader = k /\ e.eterm = currentTerm[k] /\ e.elog = log'[k]
  BY DEF StepL
<1>3. CASE k = i
  <2>1. log'[i] = xlog  BY <1>1, <1>2
  <2> QED BY <1>3, <2>1, <1>1
<1>4. CASE k # i
  <2>1. state[k] = Leader /\ log'[k] = log[k]  BY <1>4, <1>1, <1>2
  <2>2. Typed(log[k])  BY DEF IT, ITb, I1
  <2> QED BY <2>1, <2>2, <1>1, PreRefl
<1> QED BY <1>3, <1>4

LEMMA LBecomeLeader ==
  ASSUME TypeOK, IT, NEW i \in Server, BecomeLeader(i)  PROVE StepL
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog) /\ state[i] = Candidate  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, LStart
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog) /\ state[i] = Proleptor  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, LStart
<1> QED BY <1>1, <1>2 DEF BecomeLeader


\* Classification of a step: a frame step, a ClientRequest, or a StartLeadership.
LCases ==
  \/ LFr
  \/ \E i \in Server, v \in Value : ClientRequest(i, v)
  \/ \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)

THEOREM LCasesThm == TypeOK /\ IT /\ PNext => LCases
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE LCases  OBVIOUS
<1>1. \/ \E i \in Server : Restart(i)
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, LRestart DEF LCases
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, LTimeout DEF LCases
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, LRequestVote DEF LCases
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, LRequestLeadership DEF LCases
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog) /\ state[i] = Candidate  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF LCases
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog) /\ state[i] = Proleptor  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF LCases
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7 DEF LCases
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, LAppendStageEntries DEF LCases
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, LAdvance DEF LCases
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, LAppendEntries DEF LCases
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, LDuplicate DEF LCases
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, LDrop DEF LCases
<1>13. CASE \E m \in DOMAIN messages : Receive(m)
  <2>1. PICK m \in DOMAIN messages : Receive(m)  BY <1>13
  <2>2. m.mdest \in Server /\ m.msource \in Server  BY <2>1 DEF TypeOK, MsgOK
  <2>3. Receive(m) <=> (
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => LFr  BY <2>2, LUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => LFr  BY <2>2, LDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleRLResp
  <2>11. HandleAppendEntriesRequest(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleAEResp
  <2>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => LFr  BY <2>2, LHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14 DEF LCases
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13


LInv == LInv1 /\ LInv2 /\ LInv3

THEOREM LInit == PInit => LInv
<1> SUFFICES ASSUME PInit PROVE LInv  OBVIOUS
<1>1. elections = {} BY DEF PInit, Init, InitHistoryVars
<1>2. state = [i \in Server |-> Follower]  BY DEF PInit, Init, InitServerVars
<1> QED BY <1>1, <1>2, StateAssm DEF LInv, LInv1, LInv2, LInv3

\* In the new election record / old state facts used repeatedly.
LEMMA LElectionsTyped ==
  ASSUME IT, NEW e \in elections
  PROVE  e.eterm \in Nat /\ e.eleader \in Server /\ Typed(e.elog)
BY DEF IT, ITb, I7

THEOREM LStepInv ==
  ASSUME TypeOK, Inv, IT, LInv, PNext
  PROVE  LInv'
<1>0. TypeOK' /\ Inv'  BY StepInv
<1>0a. IT'  BY ITStep
<1>0b. ElectionSafety'
  <2> SUFFICES ASSUME NEW e1 \in elections', NEW e2 \in elections', e1.eterm = e2.eterm
               PROVE  e1.eleader = e2.eleader
    BY DEF ElectionSafety
  <2>1. e1.evotes \in Quorum /\ e2.evotes \in Quorum  BY <1>0 DEF Inv
  <2>2. PICK j \in e1.evotes \cap e2.evotes : TRUE
    <3>1. e1.evotes \in SUBSET Server /\ e2.evotes \in SUBSET Server  BY <2>1 DEF Quorum
    <3> QED BY <2>1, <3>1, QuorumIntersect
  <2>3. <<j, e1.eterm, e1.eleader>> \in vh' /\ <<j, e2.eterm, e2.eleader>> \in vh'  BY <2>2, <1>0 DEF Inv
  <2> QED BY <2>3, <1>0 DEF Inv
<1>0c. \A k \in Server : currentTerm'[k] >= currentTerm[k]  BY GoodStep DEF Good
<1>1. LCases  BY LCasesThm
<1>2. StepL
  <2>1. CASE LFr  BY <2>1, LStepFromFr
  <2>2. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
    <3>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <2>2
    <3> QED BY <3>1, LClientRequest
  <2>3. CASE \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
    <3>0. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <2>3
    <3>1. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <3>0
    <3> QED BY <3>1, LStart
  <2> QED BY <1>1, <2>1, <2>2, <2>3 DEF LCases
\* --- LInv1
<1>3. LInv1'
  <2> SUFFICES ASSUME NEW i \in Server, state'[i] = Leader
               PROVE  \E e \in elections' : e.eleader = i /\ e.eterm = currentTerm'[i] /\ Pre(e.elog, log'[i])
    BY DEF LInv1
  <2>1. Typed(log'[i])  BY <1>0a DEF IT, ITb, I1
  <2>2. Typed(log[i])  BY DEF IT, ITb, I1
  <2>3. CASE /\ state[i] = Leader /\ currentTerm'[i] = currentTerm[i]
             /\ Pre(log[i], log'[i]) /\ elections \subseteq elections'
    <3>1. PICK e \in elections : e.eleader = i /\ e.eterm = currentTerm[i] /\ Pre(e.elog, log[i])
      BY <2>3 DEF LInv, LInv1
    <3>2. Typed(e.elog)  BY <3>1, LElectionsTyped
    <3>3. Pre(e.elog, log'[i])  BY <3>1, <3>2, <2>1, <2>2, <2>3, PreTrans
    <3> QED BY <3>1, <3>3, <2>3
  <2>4. CASE /\ state[i] \in {Candidate, Proleptor} /\ currentTerm'[i] = currentTerm[i]
             /\ \E e \in elections' : e.eleader = i /\ e.eterm = currentTerm[i] /\ e.elog = log'[i]
    <3>1. PICK e \in elections' : e.eleader = i /\ e.eterm = currentTerm[i] /\ e.elog = log'[i]  BY <2>4
    <3> QED BY <3>1, <2>4, <2>1, PreRefl
  <2> QED BY <1>2, <2>3, <2>4 DEF StepL
\* --- LInv2
<1>4. LInv2'
  <2> SUFFICES ASSUME NEW e \in elections'
               PROVE  /\ e.eterm <= currentTerm'[e.eleader]
                      /\ state'[e.eleader] \in {Candidate, Proleptor} => e.eterm < currentTerm'[e.eleader]
    BY DEF LInv2
  <2>1. CASE e \in elections
    <3>1. e.eterm <= currentTerm[e.eleader] /\ e.eleader \in Server /\ e.eterm \in Nat
      BY <2>1, LElectionsTyped DEF LInv, LInv2
    <3>2. e.eterm <= currentTerm'[e.eleader]
      <4>1. currentTerm[e.eleader] \in Nat /\ currentTerm'[e.eleader] \in Nat  BY <3>1, <1>0 DEF TypeOK
      <4> QED BY <3>1, <1>0c, <4>1, SMT
    <3>3. state'[e.eleader] \in {Candidate, Proleptor} => e.eterm < currentTerm'[e.eleader]
      <4> SUFFICES ASSUME state'[e.eleader] \in {Candidate, Proleptor}  PROVE e.eterm < currentTerm'[e.eleader]
        OBVIOUS
      <4>0. currentTerm[e.eleader] \in Nat /\ currentTerm'[e.eleader] \in Nat  BY <3>1, <1>0 DEF TypeOK
      <4>1. CASE LFr
        <5>1. \/ state[e.eleader] = state'[e.eleader] /\ currentTerm'[e.eleader] = currentTerm[e.eleader]
              \/ currentTerm'[e.eleader] > currentTerm[e.eleader]
          BY <4>1, <3>1 DEF LFr
        <5>2. state[e.eleader] \in {Candidate, Proleptor} => e.eterm < currentTerm[e.eleader]
          BY <2>1 DEF LInv, LInv2
        <5> QED BY <5>1, <5>2, <3>1, <4>0
      <4>2. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
        <5>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <4>2
        <5>2. UNCHANGED serverVars  BY <5>1 DEF ClientRequest
        <5>3. state' = state /\ currentTerm' = currentTerm  BY <5>2 DEF serverVars
        <5> QED BY <5>3, <2>1, <3>1 DEF LInv, LInv2
      <4>3. CASE \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
        <5>0. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <4>3
        <5>1. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <5>0
        <5>2. state' = [state EXCEPT ![i] = Leader] /\ UNCHANGED currentTerm  BY <5>1 DEF StartLeadership
        <5>3. e.eleader # i  BY <5>2, StateAssm, <3>1 DEF TypeOK
        <5>4. state'[e.eleader] = state[e.eleader]  BY <5>2, <5>3, <3>1 DEF TypeOK
        <5> QED BY <5>2, <5>4, <2>1, <3>1 DEF LInv, LInv2
      <4> QED BY <4>1, <4>2, <4>3, <1>1 DEF LCases
    <3> QED BY <3>2, <3>3
  <2>2. CASE e \notin elections
    <3>1. \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
          /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                  evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
      BY <2>2, <1>1 DEF LCases, LFr, StartLeadership, ClientRequest, leaderVars
    <3>1a. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
          /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                  evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
      BY <3>1
    <3>2. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
          /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                  evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
      BY <3>1a
    <3>3. state' = [state EXCEPT ![i] = Leader] /\ UNCHANGED currentTerm  BY <3>2 DEF StartLeadership
    <3>4. currentTerm[i] \in Nat /\ state \in [Server -> {Follower, Candidate, Leader, Proleptor}]  BY DEF TypeOK
    <3> QED BY <3>2, <3>3, <3>4, StateAssm
  <2> QED BY <2>1, <2>2
\* --- LInv3
<1>5. LInv3'
  <2> SUFFICES ASSUME NEW e1 \in elections', NEW e2 \in elections', e1.eterm = e2.eterm PROVE e1 = e2
    BY DEF LInv3
  <2>1. CASE elections' = elections  BY <2>1 DEF LInv, LInv3
  <2>2. CASE elections' # elections
    <3>1. \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
      BY <2>2, <1>1 DEF LCases, LFr, StartLeadership, ClientRequest, leaderVars
    <3>2. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <3>1
    <3>3. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <3>2
    <3> DEFINE R == [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                     evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
    <3>4. elections' = elections \cup {R}  BY <3>3 DEF StartLeadership
    <3>5. \A e \in elections : e.eterm = currentTerm[i] => e.eleader = i
      <4> SUFFICES ASSUME NEW e \in elections, e.eterm = currentTerm[i] PROVE e.eleader = i  OBVIOUS
      <4>1. e \in elections' /\ R \in elections'  BY <3>4
      <4>2. R.eterm = e.eterm  BY DEF R
      <4> QED BY <4>1, <4>2, <1>0b DEF ElectionSafety, R
    <3>6. \A e \in elections : e.eterm # currentTerm[i]
      <4> SUFFICES ASSUME NEW e \in elections, e.eterm = currentTerm[i] PROVE FALSE  OBVIOUS
      <4>1. e.eleader = i  BY <3>5
      <4>2. e.eterm < currentTerm[i]  BY <4>1, <3>3 DEF LInv, LInv2
      <4> QED BY <4>2, <4>1, <3>2 DEF TypeOK
    <3>7. e1 \in elections \/ e1 = R
      BY <3>4
    <3>8. e2 \in elections \/ e2 = R
      BY <3>4
    <3> QED BY <3>6, <3>7, <3>8 DEF LInv, LInv3, R
  <2> QED BY <2>1, <2>2
<1> QED BY <1>3, <1>4, <1>5 DEF LInv

\* Fact 3 (Leader Append-Only), step form: while E.leader stays Leader its log is
\* only extended (Pre(log, log')), its term is unchanged, and it becomes Leader only by
\* an election whose record has elog = its new log.
THEOREM LeaderAppendOnlyStep == TypeOK /\ IT /\ PNext => StepL
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE StepL  OBVIOUS
<1>1. LCases  BY LCasesThm
<1>2. CASE LFr  BY <1>2, LStepFromFr
<1>3. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>3
  <2> QED BY <2>1, LClientRequest
<1>4. CASE \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
  <2>0. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <1>4
  <2>1. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <2>0
  <2> QED BY <2>1, LStart
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF LCases

THEOREM Fact3 == PSpec => [](TypeOK /\ Inv /\ IT /\ LInv)
<1>1. PInit => TypeOK /\ Inv /\ IT /\ LInv
  BY InitInv, InitIT, LInit
<1>2. TypeOK /\ Inv /\ IT /\ LInv /\ [PNext]_<<vars, vh>> => (TypeOK /\ Inv /\ IT /\ LInv)'
  <2> SUFFICES ASSUME TypeOK, Inv, IT, LInv, [PNext]_<<vars, vh>> PROVE (TypeOK /\ Inv /\ IT /\ LInv)'  OBVIOUS
  <2>1. CASE PNext  BY <2>1, StepInv, ITStep, LStepInv
  <2>2. CASE UNCHANGED <<vars, vh>>
    BY <2>2 DEF TypeOK, Inv, IT, ITb, I0, I1, I2, I3, I4, I5, I6, I7, MTy, LInv, LInv1, LInv2, LInv3,
                vars, serverVars, candidateVars, leaderVars, logVars, stageVars, MsgOK, IsGrant
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, PTL DEF PSpec

=============================================================================
