------------------------------ MODULE ProlepsisStage ------------------------------
(***************************************************************************)
(* Fact B (structure of stage entries) and Fact C (Election Safety          *)
(* strengthening): invariants KB of stage entries, and the consequences.    *)
(***************************************************************************)
EXTENDS ProlepsisTerm

K0 == \A i \in Server : currentTerm[i] >= 1
K1 == \A i \in Server : \A e \in stageEntries[i] : e.term <= currentTerm[i] /\ e.baseTerm < e.term
K2 == \A i \in Server : \A e \in stageEntries[i] :
         ProleptorOf(e.term) \in Server /\ e \in stageEntries[ProleptorOf(e.term)]
K3 == \A i \in Server : \A e \in stageEntries[i] : \A k \in 1..e.seq :
         \E e2 \in stageEntries[i] : e2.term = e.term /\ e2.seq = k
K4 == \A i \in Server : \A a, b \in stageEntries[i] :
         a.term = b.term /\ a.seq = b.seq => a = b
K5 == \A i \in Server : \A e \in stageEntries[i] : <<i, e.term, ProleptorOf(e.term)>> \in vh
K6 == \A p \in Server : state[p] = Proleptor =>
         \A e \in stageEntries[p] : e.term = currentTerm[p] =>
            e.baseIndex = Len(log[p]) /\ e.baseTerm = LastTerm(log[p])
K7 == \A p \in Server : \A a, b \in stageEntries[p] :
         ProleptorOf(a.term) = p /\ a.term = b.term =>
            a.baseIndex = b.baseIndex /\ a.baseTerm = b.baseTerm

KB == K0 /\ K1 /\ K2 /\ K3 /\ K4 /\ K5 /\ K6 /\ K7

THEOREM KInit == PInit => KB
<1> SUFFICES ASSUME PInit PROVE KB  OBVIOUS
<1>1. stageEntries = [i \in Server |-> {}] /\ currentTerm = [i \in Server |-> 1]
      /\ state = [i \in Server |-> Follower]
  BY DEF PInit, Init, InitStageVars, InitServerVars
<1> QED BY <1>1, StateAssm DEF KB, K0, K1, K2, K3, K4, K5, K6, K7

\* Classification of the step with respect to stageEntries.
ASEAcc(i, j, m) ==
  /\ CanVoteForProleptor(i, j, m.mterm)
  /\ \/ m.mentry.seq = 1
     \/ \E previous \in StageEntriesOfTerm(stageEntries[i], m.mterm) : previous.seq = m.mentry.seq - 1
  /\ Len(log[i]) = m.mentry.baseIndex
  /\ LastTerm(log[i]) = m.mentry.baseTerm
  /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageEntries(i, m.mterm))

SStepCases ==
  \/ stageEntries' = stageEntries
  \/ \E i \in Server, v \in Value :
       /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
  \/ \E i \in Server, j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>


THEOREM SStep == TypeOK /\ IT /\ PNext => SStepCases
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE SStepCases  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)
  <2>1. PICK i \in Server : Restart(i)  BY <1>2
  <2> QED BY <2>1 DEF Restart, SStepCases
<1>3. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>3
  <2> QED BY <2>1 DEF Timeout, SStepCases
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, SStepCases, stageVars
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, SStepCases, stageVars
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF StartLeadership, SStepCases, stageVars
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF StartLeadership, SStepCases, stageVars
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2>2. CASE state[i] = Leader
    <3>1. UNCHANGED stageVars  BY <2>1, <2>2, StateAssm DEF ClientRequest, stageVars
    <3> QED BY <3>1 DEF SStepCases, stageVars
  <2>3. CASE state[i] = Proleptor
    <3>1. votedFor[i] = i /\ ClientRequest(i, v)  BY <2>1, <2>3, StateAssm DEF ClientRequest
    <3>2. stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
      BY <2>1, <2>3, StateAssm DEF ClientRequest
    <3>3. \E i2 \in Server, v2 \in Value :
       /\ state[i2] = Proleptor /\ votedFor[i2] = i2 /\ ClientRequest(i2, v2)
       /\ stageEntries' = [stageEntries EXCEPT ![i2] = stageEntries[i2] \cup
              {[term |-> currentTerm[i2],
                seq |-> MaxStageEntrySeq(stageEntries[i2], currentTerm[i2]) + 1,
                baseIndex |-> Len(log[i2]), baseTerm |-> LastTerm(log[i2]), value |-> v2]}]
      <4> WITNESS i \in Server, v \in Value
      <4> QED BY <2>3, <3>1, <3>2
    <3> QED BY <3>3 DEF SStepCases
  <2> QED BY <2>1, <2>2, <2>3 DEF ClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, SStepCases, stageVars
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, SStepCases, stageVars
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, SStepCases, stageVars
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, SStepCases, stageVars
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, SStepCases, stageVars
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF UpdateTerm, stageVars
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF HandleRequestVoteRequest, stageVars
  <2>6. HandleRequestVoteResponse(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF HandleRequestVoteResponse, stageVars
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF DropStaleResponse, stageVars
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF HandleRequestLeadershipRequest, stageVars
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF HandleRequestLeadershipResponse, stageVars
  <2>10. HandleAppendEntriesRequest(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF HandleAppendEntriesRequest, stageVars
  <2>11. HandleAppendEntriesResponse(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF HandleAppendEntriesResponse, stageVars
  <2>12. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => stageEntries' = stageEntries
    BY DEF HandleAppendStageEntriesResponse
  <2>13. m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => SStepCases
    <3> SUFFICES ASSUME m.mtype = AppendStageEntriesRequest, HandleAppendStageEntriesRequest(m.mdest, m.msource, m)
                 PROVE  SStepCases  OBVIOUS
    <3>1. CASE ASEAcc(m.mdest, m.msource, m) /\ m.mterm <= currentTerm[m.mdest]
      <4>1. votedFor' = [votedFor EXCEPT ![m.mdest] = m.msource]
            /\ stageEntries' = [stageEntries EXCEPT ![m.mdest] = stageEntries[m.mdest] \cup {m.mentry}]
            /\ UNCHANGED <<state, currentTerm, log>>
        BY <3>1 DEF HandleAppendStageEntriesRequest, ASEAcc, serverVars, logVars
      <4>2. \E i2 \in Server, j2 \in Server : \E m2 \in DOMAIN messages :
         /\ m2.mtype = AppendStageEntriesRequest /\ m2.mdest = i2 /\ m2.msource = j2
         /\ m2.mterm <= currentTerm[i2] /\ ASEAcc(i2, j2, m2)
         /\ votedFor' = [votedFor EXCEPT ![i2] = j2]
         /\ stageEntries' = [stageEntries EXCEPT ![i2] = stageEntries[i2] \cup {m2.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>
        <5> USE <2>1, <2>2
        <5> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
        <5> QED BY <3>1, <4>1
      <4> QED BY <4>2 DEF SStepCases
    <3>2. CASE ~(ASEAcc(m.mdest, m.msource, m) /\ m.mterm <= currentTerm[m.mdest])
      BY <3>2 DEF HandleAppendStageEntriesRequest, ASEAcc, SStepCases
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13 DEF SStepCases
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13


KSFacts ==
  \A p \in Server : state'[p] = Proleptor =>
     \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
     \/ currentTerm'[p] > currentTerm[p]

THEOREM KSF == TypeOK /\ IT /\ PNext => KSFacts
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE KSFacts  OBVIOUS
<1>1. LCases  BY LCasesThm
<1>2. CASE LFr
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
               PROVE  \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
                      \/ currentTerm'[p] > currentTerm[p]
    BY DEF KSFacts
  <2>1. \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p]
        \/ state[p] = Follower /\ ProleptorOf(currentTerm[p] + 1) = p /\ currentTerm'[p] = currentTerm[p] + 1
    BY <1>2 DEF LFr
  <2>2. currentTerm[p] \in Nat  BY DEF TypeOK
  <2>3. CASE state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p]
    <3>1. log'[p] = log[p]  BY <2>3, <1>2 DEF LFr
    <3> QED BY <2>3, <3>1
  <2>4. CASE state[p] = Follower /\ currentTerm'[p] = currentTerm[p] + 1  BY <2>4, <2>2
  <2> QED BY <2>1, <2>3, <2>4
<1>3. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>3
  <2>2. state' = state /\ currentTerm' = currentTerm  BY <2>1 DEF ClientRequest, serverVars
  <2>3. DOMAIN log = Server  BY DEF IT, ITb, I0
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
               PROVE  log'[p] = log[p]
    BY <2>2 DEF KSFacts
  <2>4. CASE state[i] = Leader
    <3>1. p # i  BY <2>4, <2>2, StateAssm
    <3>2. log' = log \/ \E ll : log' = [log EXCEPT ![i] = ll]  BY <2>1 DEF ClientRequest, logVars
    <3> QED BY <3>1, <3>2, <2>3
  <2>5. CASE state[i] # Leader
    <3>1. UNCHANGED log  BY <2>5, <2>1, StateAssm DEF ClientRequest, logVars
    <3> QED BY <3>1
  <2> QED BY <2>4, <2>5
<1>4. CASE \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
  <2>0. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <1>4
  <2>1. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <2>0
  <2>2. state' = [state EXCEPT ![i] = Leader] /\ log' = [log EXCEPT ![i] = xlog] /\ UNCHANGED currentTerm
    BY <2>1 DEF StartLeadership
  <2>3. DOMAIN state = Server /\ DOMAIN log = Server  BY DEF TypeOK, IT, ITb, I0
  <2> QED BY <2>2, <2>3, StateAssm DEF KSFacts
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF LCases


LEMMA KStepSame ==
  ASSUME TypeOK, TypeOK', IT, JB, KB, PNext, KSFacts, stageEntries' = stageEntries,
         \A k \in Server : currentTerm'[k] >= currentTerm[k]
  PROVE  KB'
<1>0. vh \subseteq vh'  BY DEF PNext
<1>1. K0'
  <2> SUFFICES ASSUME NEW i \in Server PROVE currentTerm'[i] >= 1  BY DEF K0
  <2>1. currentTerm[i] >= 1 /\ currentTerm[i] \in Nat /\ currentTerm'[i] \in Nat  BY DEF KB, K0, TypeOK
  <2> QED BY <2>1, SMT
<1>2. K1'
  <2> SUFFICES ASSUME NEW i \in Server, NEW e \in stageEntries'[i]
               PROVE  e.term <= currentTerm'[i] /\ e.baseTerm < e.term
    BY DEF K1
  <2>1. e \in stageEntries[i]  OBVIOUS
  <2>2. e.term <= currentTerm[i] /\ e.baseTerm < e.term  BY <2>1 DEF KB, K1
  <2>3. currentTerm[i] \in Nat /\ currentTerm'[i] \in Nat /\ e.term \in Nat  BY <2>1 DEF TypeOK, IT, ITb, I3, StgOK
  <2> QED BY <2>2, <2>3, SMT
<1>3. K2'  BY DEF KB, K2
<1>4. K3'  BY DEF KB, K3
<1>5. K4'  BY DEF KB, K4
<1>6. K5'  BY <1>0 DEF KB, K5
<1>7. K6'
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor, NEW e \in stageEntries'[p], e.term = currentTerm'[p]
               PROVE  e.baseIndex = Len(log'[p]) /\ e.baseTerm = LastTerm(log'[p])
    BY DEF K6
  <2>1. CASE state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    <3>1. e \in stageEntries[p] /\ e.term = currentTerm[p] /\ state[p] = Proleptor  BY <2>1
    <3> QED BY <3>1, <2>1 DEF KB, K6
  <2>2. CASE currentTerm'[p] > currentTerm[p]
    <3>1. e \in stageEntries[p]  OBVIOUS
    <3>2. e.term <= currentTerm[p]  BY <3>1 DEF KB, K1
    <3> QED BY <3>2, <2>2, <3>1 DEF TypeOK, IT, ITb, I3, StgOK
  <2> QED BY <2>1, <2>2 DEF KSFacts
<1>8. K7'  BY DEF KB, K7
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF KB



LEMMA MaxSeqEmpty ==
  ASSUME NEW E, NEW u, StageEntriesOfTerm(E, u) = {}
  PROVE  MaxStageEntrySeq(E, u) = 0
<1>1. {0} \cup {e.seq : e \in StageEntriesOfTerm(E, u)} = {0}  BY SMT DEF StageEntriesOfTerm
<1>2. Max({0}) = 0  BY DEF Max
<1> QED BY <1>1, <1>2 DEF MaxStageEntrySeq

LEMMA KStepCR ==
  ASSUME TypeOK, Inv, IT, JB, KB, vh \subseteq vh', NEW i \in Server, NEW v \in Value,
         state[i] = Proleptor, votedFor[i] = i, ClientRequest(i, v)
  PROVE  KB'
<1> DEFINE M == MaxStageEntrySeq(stageEntries[i], currentTerm[i])
<1> DEFINE entry == [term |-> currentTerm[i], seq |-> M + 1, baseIndex |-> Len(log[i]),
                     baseTerm |-> LastTerm(log[i]), value |-> v]
<1>0. UNCHANGED <<serverVars, logVars>> /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {entry}]
  BY StateAssm DEF ClientRequest, serverVars, logVars
<1>1. state' = state /\ currentTerm' = currentTerm /\ log' = log  BY <1>0 DEF serverVars, logVars
<1>2. DOMAIN stageEntries = Server  BY DEF IT, ITb, I0
<1>3. stageEntries'[i] = stageEntries[i] \cup {entry}
      /\ \A k \in Server : k # i => stageEntries'[k] = stageEntries[k]
  BY <1>0, <1>2
<1>4. ProleptorOf(currentTerm[i]) = i  BY DEF JB, JB4
<1>5. StgSet(stageEntries[i]) /\ BoundOK(stageEntries[i])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF IT, ITb, I4
  <2> QED BY <2>1 DEF IT, ITb, I3, StgSet, BoundOK
<1>6. M \in Nat /\ (\A e \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) : e.seq <= M)
      /\ (StageEntriesOfTerm(stageEntries[i], currentTerm[i]) # {} =>
            (M >= 1 /\ (\E e \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) : e.seq = M)))
  BY <1>5, MaxSeqProps DEF TypeOK
<1>7. LastTerm(log[i]) < currentTerm[i]
  <2>1. Typed(log[i]) /\ Len(log[i]) \in Nat  BY TypedLen DEF IT, ITb, I1
  <2>2. CASE Len(log[i]) = 0
    <3>1. currentTerm[i] >= 1  BY DEF KB, K0
    <3>2. LastTerm(log[i]) = 0  BY <2>2 DEF LastTerm
    <3> QED BY <3>1, <3>2, SMT DEF KB, K0, TypeOK
  <2>3. CASE Len(log[i]) # 0
    <3>1. Len(log[i]) \in 1..Len(log[i])  BY <2>1, <2>3
    <3>2. log[i][Len(log[i])].term < currentTerm[i]  BY <3>1, <1>1 DEF JB, JB1
    <3> QED BY <3>2, <2>3 DEF LastTerm
  <2> QED BY <2>2, <2>3
<1>8. StgOK(entry)
  <2>1. Typed(log[i]) /\ Len(log[i]) \in Nat  BY TypedLen DEF IT, ITb, I1
  <2>2. LastTerm(log[i]) \in Nat
    <3>1. CASE Len(log[i]) = 0  BY <3>1 DEF LastTerm
    <3>2. CASE Len(log[i]) # 0
      <4>1. Ent(log[i][Len(log[i])])  BY <3>2, <2>1 DEF Typed
      <4> QED BY <4>1, <3>2 DEF LastTerm, Ent
    <3> QED BY <3>1, <3>2
  <2> QED BY <1>6, <2>1, <2>2 DEF StgOK, TypeOK
<1>9. K0'  BY <1>1 DEF KB, K0
<1>10. K1'
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
               PROVE  e.term <= currentTerm'[k] /\ e.baseTerm < e.term
    BY DEF K1
  <2>1. CASE k = i /\ e = entry  BY <2>1, <1>7, <1>1, SMT DEF entry, TypeOK
  <2>2. CASE ~(k = i /\ e = entry)
    <3>1. e \in stageEntries[k]  BY <2>2, <1>3
    <3> QED BY <3>1, <1>1 DEF KB, K1
  <2> QED BY <2>1, <2>2
<1>11. K2'
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
               PROVE  ProleptorOf(e.term) \in Server /\ e \in stageEntries'[ProleptorOf(e.term)]
    BY DEF K2
  <2>1. CASE k = i /\ e = entry  BY <2>1, <1>3, <1>4
  <2>2. CASE ~(k = i /\ e = entry)
    <3>1. e \in stageEntries[k]  BY <2>2, <1>3
    <3>2. ProleptorOf(e.term) \in Server /\ e \in stageEntries[ProleptorOf(e.term)]  BY <3>1 DEF KB, K2
    <3>3. \A x \in Server : stageEntries[x] \subseteq stageEntries'[x]  BY <1>3
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>12. K3'
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k], NEW n \in 1..e.seq
               PROVE  \E e2 \in stageEntries'[k] : e2.term = e.term /\ e2.seq = n
    BY DEF K3
  <2>1. \A x \in Server : stageEntries[x] \subseteq stageEntries'[x]  BY <1>3
  <2>2. CASE ~(k = i /\ e = entry)
    <3>1. e \in stageEntries[k]  BY <2>2, <1>3
    <3>2. PICK e2 \in stageEntries[k] : e2.term = e.term /\ e2.seq = n  BY <3>1 DEF KB, K3
    <3> QED BY <3>2, <2>1
  <2>3. CASE k = i /\ e = entry
    <3>1. e.seq = M + 1 /\ e.term = currentTerm[i]  BY <2>3
    <3>2. CASE n = M + 1  BY <3>2, <3>1, <2>3, <1>3
    <3>3. CASE n # M + 1
      <4>1. n \in 1..M  BY <3>3, <3>1, <1>6
      <4>2. n >= 1 /\ M >= 1  BY <4>1, <1>6, SMT
      <4>3. StageEntriesOfTerm(stageEntries[i], currentTerm[i]) # {}
        BY <4>2, MaxSeqEmpty
      <4>4. PICK e0 \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) : e0.seq = M  BY <1>6, <4>3
      <4>5. e0 \in stageEntries[i] /\ e0.term = currentTerm[i]  BY <4>4 DEF StageEntriesOfTerm
      <4>6. n \in 1..e0.seq  BY <4>1, <4>4
      <4>7. PICK e2 \in stageEntries[i] : e2.term = e0.term /\ e2.seq = n  BY <4>5, <4>6 DEF KB, K3
      <4> QED BY <4>7, <4>5, <3>1, <2>3, <2>1
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>2, <2>3
<1>13. K4'
  <2> SUFFICES ASSUME NEW k \in Server, NEW a \in stageEntries'[k], NEW b \in stageEntries'[k],
                      a.term = b.term, a.seq = b.seq
               PROVE  a = b
    BY DEF K4
  <2>1. CASE k # i  BY <2>1, <1>3 DEF KB, K4
  <2>2. CASE k = i
    <3>1. a \in stageEntries[i] \/ a = entry  BY <2>2, <1>3
    <3>2. b \in stageEntries[i] \/ b = entry  BY <2>2, <1>3
    <3>3. CASE a \in stageEntries[i] /\ b \in stageEntries[i]  BY <3>3 DEF KB, K4
    <3>4. CASE a = entry /\ b \in stageEntries[i]
      <4>1. b \in StageEntriesOfTerm(stageEntries[i], currentTerm[i])  BY <3>4 DEF StageEntriesOfTerm
      <4> QED BY <4>1, <3>4, <1>6
    <3>5. CASE a \in stageEntries[i] /\ b = entry
      <4>1. a \in StageEntriesOfTerm(stageEntries[i], currentTerm[i])  BY <3>5 DEF StageEntriesOfTerm
      <4> QED BY <4>1, <3>5, <1>6
    <3>6. CASE a = entry /\ b = entry  BY <3>6
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
  <2> QED BY <2>1, <2>2
<1>14. K5'
  <2>1. <<i, currentTerm[i], votedFor[i]>> \in vh  BY NilAssm DEF Inv, TypeOK
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
               PROVE  <<k, e.term, ProleptorOf(e.term)>> \in vh'
    BY DEF K5
  <2>2. CASE k = i /\ e = entry  BY <2>2, <2>1, <1>4
  <2>3. CASE ~(k = i /\ e = entry)
    <3>1. e \in stageEntries[k]  BY <2>3, <1>3
    <3> QED BY <3>1 DEF KB, K5
  <2> QED BY <2>2, <2>3
<1>15. K6'
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor, NEW e \in stageEntries'[p], e.term = currentTerm'[p]
               PROVE  e.baseIndex = Len(log'[p]) /\ e.baseTerm = LastTerm(log'[p])
    BY DEF K6
  <2>1. state[p] = Proleptor  BY <1>1
  <2>2. CASE p = i /\ e = entry  BY <2>2, <1>1
  <2>3. CASE ~(p = i /\ e = entry)
    <3>1. e \in stageEntries[p]  BY <2>3, <1>3
    <3> QED BY <3>1, <2>1, <1>1 DEF KB, K6
  <2> QED BY <2>2, <2>3
<1>16. K7'
  <2> SUFFICES ASSUME NEW p \in Server, NEW a \in stageEntries'[p], NEW b \in stageEntries'[p],
                      ProleptorOf(a.term) = p, a.term = b.term
               PROVE  a.baseIndex = b.baseIndex /\ a.baseTerm = b.baseTerm
    BY DEF K7
  <2>1. CASE p # i  BY <2>1, <1>3 DEF KB, K7
  <2>2. CASE p = i
    <3>1. state[i] = Proleptor  OBVIOUS
    <3>2. \A x \in stageEntries[i] : x.term = currentTerm[i] =>
            x.baseIndex = Len(log[i]) /\ x.baseTerm = LastTerm(log[i])
      BY <3>1 DEF KB, K6
    <3>3. a \in stageEntries[i] \/ a = entry  BY <2>2, <1>3
    <3>4. b \in stageEntries[i] \/ b = entry  BY <2>2, <1>3
    <3>5. CASE a \in stageEntries[i] /\ b \in stageEntries[i]  BY <3>5, <2>2 DEF KB, K7
    <3>6. CASE a = entry /\ b \in stageEntries[i]  BY <3>6, <3>2
    <3>7. CASE a \in stageEntries[i] /\ b = entry  BY <3>7, <3>2
    <3>8. CASE a = entry /\ b = entry  BY <3>8
    <3> QED BY <3>3, <3>4, <3>5, <3>6, <3>7, <3>8
  <2> QED BY <2>1, <2>2
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16 DEF KB



LEMMA KStepASE ==
  ASSUME TypeOK, IT, JB, KB, vh \subseteq vh',
         \A k \in Server : votedFor'[k] # Nil => <<k, currentTerm'[k], votedFor'[k]>> \in vh',
         NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesRequest, m.mdest = i, m.msource = j,
         m.mterm <= currentTerm[i], ASEAcc(i, j, m),
         votedFor' = [votedFor EXCEPT ![i] = j],
         stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}],
         UNCHANGED <<state, currentTerm, log>>
  PROVE  KB'
<1> DEFINE e0 == m.mentry
<1>1. m.mterm = currentTerm[i] /\ ProleptorOf(m.mterm) = j  BY DEF ASEAcc, CanVoteForProleptor
<1>2. e0 \in stageEntries[j]  BY DEF IT, ITb, I6, MTy
<1>3. e0.term = m.mterm /\ j # i /\ ProleptorOf(m.mterm) = j  BY DEF JB, JB2, JB2one
<1>4. DOMAIN stageEntries = Server  BY DEF IT, ITb, I0
<1>5. stageEntries'[i] = stageEntries[i] \cup {e0} /\ \A k \in Server : k # i => stageEntries'[k] = stageEntries[k]
  BY <1>4
<1>6. \A x \in Server : stageEntries[x] \subseteq stageEntries'[x]  BY <1>5
<1>7. e0.term = currentTerm[i] /\ ProleptorOf(e0.term) = j  BY <1>1, <1>3
<1>8. StgOK(e0)  BY <1>2 DEF IT, ITb, I3, StgOK
<1>9. K0'  BY DEF KB, K0
<1>10. K1'
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
               PROVE  e.term <= currentTerm'[k] /\ e.baseTerm < e.term
    BY DEF K1
  <2>1. CASE k = i /\ e = e0
    <3>1. e0.baseTerm < e0.term  BY <1>2 DEF KB, K1
    <3>2. currentTerm'[i] = currentTerm[i] /\ currentTerm[i] \in Nat  BY DEF TypeOK
    <3> QED BY <2>1, <3>1, <3>2, <1>7, SMT
  <2>2. CASE ~(k = i /\ e = e0)
    <3>1. e \in stageEntries[k]  BY <2>2, <1>5
    <3> QED BY <3>1 DEF KB, K1
  <2> QED BY <2>1, <2>2
<1>11. K2'
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
               PROVE  ProleptorOf(e.term) \in Server /\ e \in stageEntries'[ProleptorOf(e.term)]
    BY DEF K2
  <2>1. e \in stageEntries[k] \/ (k = i /\ e = e0)  BY <1>5
  <2>2. CASE e \in stageEntries[k]
    <3>1. ProleptorOf(e.term) \in Server /\ e \in stageEntries[ProleptorOf(e.term)]  BY <2>2 DEF KB, K2
    <3> QED BY <3>1, <1>6
  <2>3. CASE k = i /\ e = e0
    <3>1. ProleptorOf(e0.term) \in Server /\ e0 \in stageEntries[ProleptorOf(e0.term)]  BY <1>2 DEF KB, K2
    <3> QED BY <3>1, <2>3, <1>6
  <2> QED BY <2>1, <2>2, <2>3
<1>12. K3'
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k], NEW n \in 1..e.seq
               PROVE  \E e2 \in stageEntries'[k] : e2.term = e.term /\ e2.seq = n
    BY DEF K3
  <2>1. e \in stageEntries[k] \/ (k = i /\ e = e0)  BY <1>5
  <2>2. CASE e \in stageEntries[k]
    <3>1. PICK e2 \in stageEntries[k] : e2.term = e.term /\ e2.seq = n  BY <2>2 DEF KB, K3
    <3> QED BY <3>1, <1>6
  <2>3. CASE k = i /\ e = e0
    <3>1. CASE n = e0.seq  BY <3>1, <2>3, <1>5
    <3>2. CASE n # e0.seq
      <4>1. e0.seq \in Nat /\ e0.seq >= 1 /\ n \in Nat /\ n < e0.seq  BY <3>2, <1>8, <2>3 DEF StgOK
      <4>2. e0.seq # 1  BY <4>1
      <4>3. \E previous \in StageEntriesOfTerm(stageEntries[i], m.mterm) : previous.seq = e0.seq - 1
        BY <4>2 DEF ASEAcc
      <4>4. PICK prev \in StageEntriesOfTerm(stageEntries[i], m.mterm) : prev.seq = e0.seq - 1  BY <4>3
      <4>5. prev \in stageEntries[i] /\ prev.term = m.mterm  BY <4>4 DEF StageEntriesOfTerm
      <4>6. n \in 1..prev.seq  BY <4>1, <4>4
      <4>7. PICK e2 \in stageEntries[i] : e2.term = prev.term /\ e2.seq = n  BY <4>5, <4>6 DEF KB, K3
      <4> QED BY <4>7, <4>5, <1>3, <2>3, <1>6
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2, <2>3
<1>13. K4'
  <2> SUFFICES ASSUME NEW k \in Server, NEW a \in stageEntries'[k], NEW b \in stageEntries'[k],
                      a.term = b.term, a.seq = b.seq
               PROVE  a = b
    BY DEF K4
  <2>1. CASE k # i  BY <2>1, <1>5 DEF KB, K4
  <2>2. CASE k = i
    <3>1. a \in stageEntries[i] \/ a = e0  BY <2>2, <1>5
    <3>2. b \in stageEntries[i] \/ b = e0  BY <2>2, <1>5
    <3>3. CASE a \in stageEntries[i] /\ b \in stageEntries[i]  BY <3>3 DEF KB, K4
    <3>4. CASE a = e0 /\ b \in stageEntries[i]
      <4>1. ProleptorOf(b.term) \in Server /\ b \in stageEntries[ProleptorOf(b.term)]  BY <3>4 DEF KB, K2
      <4>2. ProleptorOf(e0.term) \in Server /\ e0 \in stageEntries[ProleptorOf(e0.term)]  BY <1>2 DEF KB, K2
      <4>3. ProleptorOf(b.term) = ProleptorOf(e0.term)  BY <3>4
      <4> QED BY <4>1, <4>2, <4>3, <3>4 DEF KB, K4
    <3>5. CASE a \in stageEntries[i] /\ b = e0
      <4>1. ProleptorOf(a.term) \in Server /\ a \in stageEntries[ProleptorOf(a.term)]  BY <3>5 DEF KB, K2
      <4>2. ProleptorOf(e0.term) \in Server /\ e0 \in stageEntries[ProleptorOf(e0.term)]  BY <1>2 DEF KB, K2
      <4>3. ProleptorOf(a.term) = ProleptorOf(e0.term)  BY <3>5
      <4> QED BY <4>1, <4>2, <4>3, <3>5 DEF KB, K4
    <3>6. CASE a = e0 /\ b = e0  BY <3>6
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
  <2> QED BY <2>1, <2>2
<1>14. K5'
  <2> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
               PROVE  <<k, e.term, ProleptorOf(e.term)>> \in vh'
    BY DEF K5
  <2>1. e \in stageEntries[k] \/ (k = i /\ e = e0)  BY <1>5
  <2>2. CASE e \in stageEntries[k]  BY <2>2 DEF KB, K5
  <2>3. CASE k = i /\ e = e0
    <3>1. votedFor'[i] = j /\ j # Nil  BY NilAssm DEF TypeOK
    <3>2. <<i, currentTerm'[i], votedFor'[i]>> \in vh'  BY <3>1
    <3> QED BY <3>1, <3>2, <2>3, <1>7
  <2> QED BY <2>1, <2>2, <2>3
<1>15. K6'
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor, NEW e \in stageEntries'[p], e.term = currentTerm'[p]
               PROVE  e.baseIndex = Len(log'[p]) /\ e.baseTerm = LastTerm(log'[p])
    BY DEF K6
  <2>1. state[p] = Proleptor /\ log'[p] = log[p] /\ currentTerm'[p] = currentTerm[p]  OBVIOUS
  <2>2. p # i
    <3> SUFFICES ASSUME p = i PROVE FALSE  OBVIOUS
    <3>1. ProleptorOf(currentTerm[i]) = i  BY <2>1 DEF JB, JB4
    <3> QED BY <3>1, <1>1, <1>3
  <2>3. e \in stageEntries[p]  BY <2>2, <1>5
  <2> QED BY <2>1, <2>3 DEF KB, K6
<1>16. K7'
  <2> SUFFICES ASSUME NEW p \in Server, NEW a \in stageEntries'[p], NEW b \in stageEntries'[p],
                      ProleptorOf(a.term) = p, a.term = b.term
               PROVE  a.baseIndex = b.baseIndex /\ a.baseTerm = b.baseTerm
    BY DEF K7
  <2>1. CASE p # i  BY <2>1, <1>5 DEF KB, K7
  <2>2. CASE p = i
    <3>1. a \in stageEntries[i] \/ a = e0  BY <2>2, <1>5
    <3>2. b \in stageEntries[i] \/ b = e0  BY <2>2, <1>5
    <3>3. a # e0 /\ b # e0
      <4>1. CASE a = e0  BY <4>1, <1>7, <1>3, <2>2
      <4>2. CASE b = e0  BY <4>2, <1>7, <1>3, <2>2
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <3>3, <2>2 DEF KB, K7
  <2> QED BY <2>1, <2>2
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13, <1>14, <1>15, <1>16 DEF KB


THEOREM KStep ==
  ASSUME TypeOK, Inv, IT, JB, KB, PNext
  PROVE  KB'
<1>0. TypeOK'  BY StepInv
<1>0b. \A k \in Server : currentTerm'[k] >= currentTerm[k]  BY GoodStep DEF Good
<1>0c. vh \subseteq vh'  BY DEF PNext
<1>0d. \A k \in Server : votedFor'[k] # Nil => <<k, currentTerm'[k], votedFor'[k]>> \in vh'  BY DEF PNext
<1>1. SStepCases  BY SStep
<1>2. KSFacts  BY KSF
<1>3. CASE stageEntries' = stageEntries  BY <1>3, <1>0, <1>0b, <1>2, KStepSame
<1>4. CASE \E i \in Server, v \in Value :
       /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
  <2>0. PICK i \in Server : \E v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)  BY <1>4
  <2>1. PICK v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)  BY <2>0
  <2> QED BY <2>1, <1>0c, KStepCR
<1>5. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>
  <2>0. PICK i \in Server : \E j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <1>5
  <2>1. PICK j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <2>0
  <2>2. PICK m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <2>1
  <2> QED BY <2>2, <1>0c, <1>0d, KStepASE
<1> QED BY <1>1, <1>3, <1>4, <1>5 DEF SStepCases

\* Facts B (structure of stage entries) and C (Election Safety strengthening), for all reachable states.
THEOREM FactB == PSpec => [](TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB)
<1>1. PInit => TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB
  BY InitInv, InitIT, LInit, JInit, KInit
<1>2. TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB /\ [PNext]_<<vars, vh>> =>
        (TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB)'
  <2> SUFFICES ASSUME TypeOK, Inv, IT, LInv, JB, KB, [PNext]_<<vars, vh>>
               PROVE  (TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB)'
    OBVIOUS
  <2>1. CASE PNext  BY <2>1, StepInv, ITStep, LStepInv, JStep, KStep
  <2>2. CASE UNCHANGED <<vars, vh>>
    <3>1. TypeOK'  BY <2>2 DEF TypeOK, vars, serverVars, candidateVars, leaderVars, logVars, stageVars, MsgOK
    <3>2. Inv'  BY <2>2 DEF Inv, vars, serverVars, candidateVars, leaderVars, logVars, stageVars, IsGrant
    <3>3. IT'  BY <2>2 DEF IT, ITb, I0, I1, I2, I3, I4, I5, I6, I7, MTy, vars, serverVars, candidateVars, leaderVars, logVars, stageVars
    <3>4. LInv'  BY <2>2 DEF LInv, LInv1, LInv2, LInv3, vars, serverVars, candidateVars, leaderVars, logVars, stageVars
    <3>5. JB'  BY <2>2 DEF JB, JB1, JB2, JB2one, JB3, JB4, vars, serverVars, candidateVars, leaderVars, logVars, stageVars
    <3>6. KB'  BY <2>2 DEF KB, K0, K1, K2, K3, K4, K5, K6, K7, vars, serverVars, candidateVars, leaderVars, logVars, stageVars
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, PTL DEF PSpec


\* Fact B(1): a stage entry <k, u> is global: same term and seq anywhere means the same entry,
\* and all term-u entries have the same baseIndex and baseTerm (the proleptor's base).
THEOREM StageUnique ==
  ASSUME KB, NEW i \in Server, NEW i2 \in Server, NEW a \in stageEntries[i], NEW b \in stageEntries[i2],
         a.term = b.term, a.seq = b.seq
  PROVE  a = b
<1>1. ProleptorOf(a.term) \in Server /\ a \in stageEntries[ProleptorOf(a.term)]  BY DEF KB, K2
<1>2. ProleptorOf(b.term) \in Server /\ b \in stageEntries[ProleptorOf(b.term)]  BY DEF KB, K2
<1> QED BY <1>1, <1>2 DEF KB, K4

THEOREM StageSameBase ==
  ASSUME KB, NEW i \in Server, NEW i2 \in Server, NEW a \in stageEntries[i], NEW b \in stageEntries[i2],
         a.term = b.term
  PROVE  a.baseIndex = b.baseIndex /\ a.baseTerm = b.baseTerm
<1>1. ProleptorOf(a.term) \in Server /\ a \in stageEntries[ProleptorOf(a.term)]  BY DEF KB, K2
<1>2. ProleptorOf(b.term) \in Server /\ b \in stageEntries[ProleptorOf(b.term)]  BY DEF KB, K2
<1> QED BY <1>1, <1>2 DEF KB, K7

\* Fact B(2): a server holding <k, u> holds <1..k, u>  (K3); Fact B(3): it voted for p_u in term u (K5);
\* Fact B(1) also says baseTerm < term (K1), and entries are created by p_u only (K2).

\* Fact C (Election Safety strengthening): if the servers holding a stage entry x of term u form a
\* quorum, every election of term u was won by p_u (so it is a proleption).
THEOREM FactCThm ==
  ASSUME TypeOK, Inv, KB, NEW x, NEW k0 \in Server, x \in stageEntries[k0],
         {k \in Server : x \in stageEntries[k]} \in Quorum,
         NEW e \in elections, e.eterm = x.term
  PROVE  e.eleader = ProleptorOf(x.term)
<1> DEFINE T == {k \in Server : x \in stageEntries[k]}
<1>1. e.evotes \in Quorum /\ \A j \in e.evotes : <<j, e.eterm, e.eleader>> \in vh  BY DEF Inv
<1>2. T \in Quorum  OBVIOUS
<1>3. e.evotes \in SUBSET Server /\ T \in SUBSET Server  BY <1>1, <1>2 DEF Quorum
<1>4. PICK j \in e.evotes \cap T : TRUE  BY <1>1, <1>2, <1>3, QuorumIntersect
<1>5. <<j, e.eterm, e.eleader>> \in vh  BY <1>1, <1>4
<1>6. j \in Server /\ x \in stageEntries[j]  BY <1>4 DEF T
<1>7. <<j, x.term, ProleptorOf(x.term)>> \in vh  BY <1>6 DEF KB, K5
<1>8. \A a, b \in vh : (a[1] = b[1] /\ a[2] = b[2]) => a[3] = b[3]  BY DEF Inv
<1> QED BY <1>5, <1>7, <1>8

=============================================================================
