------------------------------ MODULE ProlepsisH2 ------------------------------
(***************************************************************************)
(* Lemma H part 2: typing and evidence invariants HP for commitIndex,      *)
(* matchIndex, stageMatchSeq, AppendEntries commit fields, hl vs elections.*)
(***************************************************************************)
EXTENDS ProlepsisH1

GP == R14 /\ AB5

T1 == /\ commitIndex \in [Server -> Nat]
      /\ matchIndex \in [Server -> [Server -> Nat]]
      /\ stageMatchSeq \in [Server -> [Server -> Nat]]
AEc == \A m \in DOMAIN messages : m.mtype = AppendEntriesRequest =>
         (m.mcommitIndex \in Nat /\ m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries))
M1 == \A i \in Server : state[i] = Leader => \A k \in Server : matchIndex[i][k] > 0 =>
        \E r \in hm : /\ r.mtype = AppendEntriesResponse /\ r.msuccess
                      /\ r.msource = k /\ r.mdest = i /\ r.mterm = currentTerm[i]
                      /\ r.mmatchIndex >= matchIndex[i][k]
S1 == \A i \in Server : state[i] \in {Candidate, Proleptor, Leader} => \A k \in Server : stageMatchSeq[i][k] > 0 =>
        \E r \in hm : /\ r.mtype = AppendStageEntriesResponse
                      /\ r.msource = k /\ r.mdest = i /\ r.mterm = currentTerm[i]
                      /\ r.mmatchSeq >= stageMatchSeq[i][k]
A1 == \A r \in hm : r.mtype = AppendStageEntriesResponse =>
        (ProleptorOf(r.mterm) = r.mdest /\ r.mmatchSeq \in Nat)
L6 == \A e \in elections : <<e.eterm, e.elog>> \in hl
HP == T1 /\ AEc /\ M1 /\ S1 /\ A1 /\ L6

THEOREM HPInit == TInit => HP
<1> SUFFICES ASSUME TInit PROVE HP  OBVIOUS
<1>1. DOMAIN messages = {} /\ hm = {} /\ elections = {} /\ state = [i \in Server |-> Follower]
      /\ commitIndex = [i \in Server |-> 0] /\ matchIndex = [i \in Server |-> [j \in Server |-> 0]]
      /\ stageMatchSeq = [i \in Server |-> [j \in Server |-> 0]]
  BY DEF TInit, SInit, RInit, QInit, PInit, Init, InitServerVars, InitHistoryVars, InitLeaderVars, InitLogVars, InitStageVars
<1> QED BY <1>1, StateAssm DEF HP, T1, AEc, M1, S1, A1, L6

LEMMA StepFacts ==
  ASSUME R14, AB5, TNext
  PROVE  /\ PNext /\ TypeOK' /\ Inv' /\ IT' /\ NewAE5 /\ NewSh /\ HCases /\ LCases /\ StepL
         /\ hl \subseteq hl' /\ hm \subseteq hm' /\ elections \subseteq elections'
         /\ (\A m : m \in hm' <=> (m \in hm \/ m \in DOMAIN messages'))
         /\ hl' = hl \cup {<<currentTerm'[k], log'[k]>> : k \in {k2 \in Server : state'[k2] = Leader}}
<1>P. RNext /\ PNext  BY DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT  BY DEF R14, R13, R12, R11, R10, R9, B7
<1>1. TypeOK' /\ Inv'  BY <1>P, <1>0, StepInv
<1>2. IT'  BY <1>P, <1>0, ITStep
<1>3. NewAE5  BY <1>P, <1>0, NewAE5Thm
<1>4. NewSh  BY <1>P, <1>0, NewShThm DEF R14, R13, R12, R11, R10, R9, B7
<1>5. HCases  BY <1>P, <1>0, HCls
<1>6. LCases  BY <1>P, <1>0, LCasesThm
<1>7. StepL  BY <1>P, <1>0, LeaderAppendOnlyStep
<1>8. hl \subseteq hl' /\ hm \subseteq hm'  BY DEF TNext, SNext, RNext
<1>9. elections \subseteq elections'  BY <1>P, <1>0, ElecMono
<1>10. \A m : m \in hm' <=> (m \in hm \/ m \in DOMAIN messages')  BY DEF TNext, SNext
<1>11. hl' = hl \cup {<<currentTerm'[k], log'[k]>> : k \in {k2 \in Server : state'[k2] = Leader}}  BY DEF TNext, SNext, RNext
<1> QED BY <1>P, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11

LEMMA AdvNat ==
  ASSUME TypeOK, IT, T1, NEW i \in Server, AdvanceCommitIndex(i)
  PROVE  commitIndex' \in [Server -> Nat]
<1>1. Typed(log[i]) /\ Len(log[i]) \in Nat  BY TypedLen DEF IT, ITb, I1
<1> DEFINE AI == {x \in 1..Len(log[i]) : ({i} \cup {k \in Server : matchIndex[i][k] >= x}) \in Quorum}
<1> DEFINE AE == {en \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) :
                    ({i} \cup {k \in Server : stageMatchSeq[i][k] >= en.seq}) \in SuperQuorum}
<1>2. AI \in SUBSET Nat /\ \A x \in AI : x <= Len(log[i])  BY <1>1
<1>3. (AI # {} => Max(AI) \in Nat) /\ (AI # {} => Max(AI) \in 1..Len(log[i]))
  BY <1>1, <1>2, MaxProps
<1>4. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
  BY DEF IT, ITb, I4
<1>5. StageAckedIndex(i) \in Nat
  <2> DEFINE SS == {en.baseIndex + en.seq : en \in AE}
  <2>1. \A en \in AE : en \in stageEntries[i] /\ en.baseIndex \in Nat /\ en.seq \in Nat /\ en.baseIndex + en.seq <= B + B
    BY <1>4 DEF IT, ITb, I3, StgOK, StageEntriesOfTerm
  <2>2. SS \in SUBSET Nat /\ \A x \in SS : x <= B + B  BY <2>1
  <2>3. AE # {} => Max(SS) \in Nat  BY <2>2, MaxProps
  <2>4. StageAckedIndex(i) = IF AE # {} THEN Max(SS) ELSE 0  BY DEF StageAckedIndex
  <2> QED BY <2>3, <2>4
<1>6. commitIndex' = [commitIndex EXCEPT ![i] = Max({IF AI # {} /\ log[i][Max(AI)].term = currentTerm[i] THEN Max(AI) ELSE commitIndex[i], StageAckedIndex(i)})]
  BY DEF AdvanceCommitIndex
<1>7. (IF AI # {} /\ log[i][Max(AI)].term = currentTerm[i] THEN Max(AI) ELSE commitIndex[i]) \in Nat
  BY <1>3 DEF T1
<1>8. Max({IF AI # {} /\ log[i][Max(AI)].term = currentTerm[i] THEN Max(AI) ELSE commitIndex[i], StageAckedIndex(i)}) \in Nat
  BY <1>5, <1>7, MaxTwo
<1> QED BY <1>6, <1>8 DEF T1

LEMMA T1Step ==
  ASSUME R14, AB5, T1, AEc, A1, TNext
  PROVE  T1'
<1>0. PNext /\ HCases /\ TypeOK /\ IT
  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1>1. CASE UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY <1>1 DEF T1
<1>2. CASE \E i \in Server : Restart(i)
  <2>1. PICK i \in Server : Restart(i)  BY <1>2
  <2> QED BY <2>1 DEF T1, Restart
<1>3. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>3
  <2> QED BY <2>1 DEF T1, Timeout, leaderVars, logVars
<1>4. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>4
  <2>2. PICK xlog : StartLeadership(i, xlog)  BY <2>1 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
  <2>3. matchIndex' = [matchIndex EXCEPT ![i] = [j \in Server |-> 0]] /\ UNCHANGED <<commitIndex, stageMatchSeq>>
    BY <2>2 DEF StartLeadership, stageVars
  <2> QED BY <2>3 DEF T1
<1>5. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>5
  <2>2. commitIndex' \in [Server -> Nat]  BY <2>1, <1>0, AdvNat
  <2> QED BY <2>1, <2>2 DEF T1, AdvanceCommitIndex, leaderVars, stageVars
<1>6. CASE \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesRequest(i, j, m)
  <2>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesRequest(i, j, m)
    BY <1>6
  <2>2. m.mcommitIndex \in Nat  BY <2>1 DEF AEc
  <2>3. commitIndex' = commitIndex \/ commitIndex' = [commitIndex EXCEPT ![i] = m.mcommitIndex]
    BY <2>1 DEF HandleAppendEntriesRequest, logVars
  <2>4. UNCHANGED <<matchIndex, stageMatchSeq>>  BY <2>1 DEF HandleAppendEntriesRequest, leaderVars, stageVars
  <2> QED BY <2>2, <2>3, <2>4 DEF T1
<1>7. CASE \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesResponse(i, j, m)
  <2>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesResponse(i, j, m)
    BY <1>7
  <2>2. m \in hm  BY <2>1 DEF R14, R13, R12, GA, G1a
  <2>3. m.msuccess => m.mmatchIndex \in Nat  BY <2>1, <2>2 DEF AB5, AK
  <2>4. UNCHANGED <<commitIndex, stageMatchSeq>>  BY <2>1 DEF HandleAppendEntriesResponse, logVars, stageVars
  <2>6. CASE m.msuccess
    <3>1. matchIndex' = [matchIndex EXCEPT ![i][j] = m.mmatchIndex]  BY <2>1, <2>6 DEF HandleAppendEntriesResponse
    <3> QED BY <3>1, <2>3, <2>4, <2>6 DEF T1
  <2>7. CASE ~m.msuccess
    <3>1. UNCHANGED matchIndex  BY <2>1, <2>7 DEF HandleAppendEntriesResponse
    <3> QED BY <3>1, <2>4 DEF T1
  <2> QED BY <2>6, <2>7
<1>8. CASE \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendStageEntriesResponse(i, j, m)
  <2>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendStageEntriesResponse(i, j, m)
    BY <1>8
  <2>2. m \in hm  BY <2>1 DEF R14, R13, R12, GA, G1a
  <2>3. m.mmatchSeq \in Nat  BY <2>1, <2>2 DEF A1
  <2>4. stageMatchSeq' = [stageMatchSeq EXCEPT ![i][j] = Max({stageMatchSeq[i][j], m.mmatchSeq})]  BY <2>1 DEF HandleAppendStageEntriesResponse
  <2>5. Max({stageMatchSeq[i][j], m.mmatchSeq}) \in Nat  BY <2>3, MaxTwo DEF T1
  <2>6. UNCHANGED <<commitIndex, matchIndex>>  BY <2>1 DEF HandleAppendStageEntriesResponse, leaderVars, logVars
  <2> QED BY <2>4, <2>5, <2>6 DEF T1
<1> QED BY <1>0, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF HCases

LEMMA SubLen ==
  ASSUME NEW L, Typed(L), NEW a \in Nat, a >= 1, a <= Len(L) + 1, NEW c \in Nat
  PROVE  /\ Min({c, Min({Len(L), a})}) \in Nat
         /\ Min({c, Min({Len(L), a})}) <= (a - 1) + Len(SubSeq(L, a, Min({Len(L), a})))
<1>1. Len(L) \in Nat  BY TypedLen
<1>2. Min({Len(L), a}) \in {Len(L), a} /\ Min({Len(L), a}) <= Len(L) /\ Min({Len(L), a}) <= a  BY <1>1, MinTwo
<1> DEFINE b == Min({Len(L), a})
<1>3. b \in Nat  BY <1>1, <1>2
<1>4. Min({c, b}) \in {c, b} /\ Min({c, b}) <= c /\ Min({c, b}) <= b  BY <1>3, MinTwo
<1>5. Typed(SubSeq(L, a, b)) /\ Len(SubSeq(L, a, b)) = (IF a <= b THEN b - a + 1 ELSE 0)
  BY <1>3, <1>2, TypedSubSeq
<1>6. Len(SubSeq(L, a, b)) \in Nat  BY <1>5, TypedLen
<1>7. CASE a <= b
  <2>1. b = a  BY <1>2, <1>7, <1>3, SMT
  <2>2. Len(SubSeq(L, a, b)) = 1  BY <1>5, <1>7, <2>1, SMT
  <2> QED BY <1>4, <2>1, <2>2, <1>3, SMT
<1>8. CASE ~(a <= b)
  <2>1. Len(SubSeq(L, a, b)) = 0  BY <1>5, <1>8
  <2>2. b = Len(L)  BY <1>2, <1>8, <1>1, SMT
  <2>3. a = Len(L) + 1  BY <2>2, <1>8, <1>1, <1>3, SMT
  <2> QED BY <1>4, <2>1, <2>2, <2>3, <1>3, <1>1, SMT
<1> QED BY <1>4, <1>7, <1>8, <1>3 

LEMMA AEcStep ==
  ASSUME R14, AB5, T1, AEc, TNext
  PROVE  AEc'
<1>0. NewAE5 /\ IT /\ IT'  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesRequest
             PROVE  m.mcommitIndex \in Nat /\ m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries)
  BY DEF AEc
<1>1. CASE m \in DOMAIN messages  BY <1>1 DEF AEc
<1>2. CASE m \notin DOMAIN messages
  <2>1. AEC5(m)  BY <1>2, <1>0 DEF NewAE5
  <2>2. PICK i \in Server, j \in Server : /\ state[i] = Leader
        /\ m.mprevLogIndex = nextIndex[i][j] - 1
        /\ m.mcommitIndex = Min({commitIndex[i], Min({Len(log[i]), nextIndex[i][j]})})
        /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
    BY <2>1 DEF AEC5
  <2>3. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1 /\ Typed(log[i]) /\ commitIndex[i] \in Nat
    BY <1>0 DEF IT, ITb, I0, I1, I2, T1
  <2>4. nextIndex[i][j] <= Len(log[i]) + 1  BY <2>2 DEF AB5, NI
  <2>5. Min({commitIndex[i], Min({Len(log[i]), nextIndex[i][j]})}) \in Nat
        /\ Min({commitIndex[i], Min({Len(log[i]), nextIndex[i][j]})}) <= (nextIndex[i][j] - 1) + Len(SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]})))
    BY <2>3, <2>4, SubLen
  <2> QED BY <2>2, <2>5
<1> QED BY <1>1, <1>2

LEMMA A1Step ==
  ASSUME R14, AB5, A1, TNext
  PROVE  A1'
<1>0. NewSh /\ IT /\ (\A m : m \in hm' <=> (m \in hm \/ m \in DOMAIN messages'))  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1> SUFFICES ASSUME NEW r \in hm', r.mtype = AppendStageEntriesResponse
             PROVE  ProleptorOf(r.mterm) = r.mdest /\ r.mmatchSeq \in Nat
  BY DEF A1
<1>1. CASE r \in hm  BY <1>1 DEF A1
<1>2. CASE r \notin hm
  <2>1. r \in DOMAIN messages' /\ r \notin DOMAIN messages  BY <1>2, <1>0 DEF R14, R13, R12, GA, G1a
  <2>2. Sh(r)  BY <2>1, <1>0 DEF NewSh
  <2>3. PICK i \in Server, req \in DOMAIN messages : /\ req.mtype = AppendStageEntriesRequest /\ r.msource = i /\ r.mdest = req.msource
          /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = req.mentry.seq /\ ASEAcc(i, req.msource, req) /\ req.mterm <= currentTerm[i]
    BY <2>2 DEF Sh
  <2>4. req.mterm = currentTerm[i] /\ ProleptorOf(req.mterm) = req.msource  BY <2>3 DEF ASEAcc, CanVoteForProleptor
  <2>5. req.msource \in Server /\ req.mentry \in stageEntries[req.msource]  BY <2>3, <1>0 DEF IT, ITb, I6, MTy
  <2>6. req.mentry.seq \in Nat  BY <2>5, <1>0 DEF IT, ITb, I3, StgOK
  <2> QED BY <2>3, <2>4, <2>6
<1> QED BY <1>1, <1>2

LEMMA L6Step ==
  ASSUME R14, AB5, L6, TNext
  PROVE  L6'
<1>0. LCases /\ hl \subseteq hl' /\ hl' = hl \cup {<<currentTerm'[k], log'[k]>> : k \in {k2 \in Server : state'[k2] = Leader}}
      /\ elections \subseteq elections'
  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1> SUFFICES ASSUME NEW e \in elections' PROVE <<e.eterm, e.elog>> \in hl'  BY DEF L6
<1>1. CASE e \in elections  BY <1>1, <1>0 DEF L6
<1>2. CASE e \notin elections
  <2>1. ~LFr  BY <1>2, <1>0 DEF LFr
  <2>2. ~(\E i \in Server, v \in Value : ClientRequest(i, v))
    <3> SUFFICES ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE FALSE  OBVIOUS
    <3> QED BY <1>2 DEF ClientRequest, leaderVars
  <2>3. PICK i, xlog : i \in Server /\ state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
    BY <1>0, <2>1, <2>2 DEF LCases
  <2>4a. elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
         /\ state' = [state EXCEPT ![i] = Leader] /\ log' = [log EXCEPT ![i] = xlog] /\ UNCHANGED currentTerm
    BY <2>3 DEF StartLeadership
  <2>4b. DOMAIN state = Server /\ DOMAIN log = Server  BY DEF TypeOK, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I0
  <2>4i. i \in Server  BY <2>3
  <2>4s. state'[i] = Leader  BY <2>4a, <2>4b, <2>4i
  <2>4t. currentTerm'[i] = currentTerm[i]  BY <2>4a
  <2>4l. log'[i] = xlog  BY <2>4a, <2>4b, <2>4i
  <2>4. state'[i] = Leader /\ currentTerm'[i] = currentTerm[i] /\ log'[i] = xlog  BY <2>4s, <2>4t, <2>4l
  <2>5. e.eterm = currentTerm[i] /\ e.elog = xlog  BY <1>2, <2>4a
  <2>6. <<currentTerm'[i], log'[i]>> \in hl'
    <3>1. i \in {k2 \in Server : state'[k2] = Leader}  BY <2>4s, <2>4i
    <3> QED BY <3>1, <1>0
  <2> QED BY <2>4, <2>5, <2>6
<1> QED BY <1>1, <1>2

LEMMA M1Step ==
  ASSUME R14, AB5, T1, M1, TNext
  PROVE  M1'
<1>0. HCases /\ LCases /\ hm \subseteq hm' /\ TypeOK /\ IT
  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1>0d. DOMAIN state = Server /\ DOMAIN matchIndex = Server /\ \A a \in Server : DOMAIN matchIndex[a] = Server
  BY <1>0 DEF TypeOK, T1
<1> SUFFICES ASSUME NEW i \in Server, state'[i] = Leader, NEW k \in Server, matchIndex'[i][k] > 0
             PROVE  \E r \in hm' : /\ r.mtype = AppendEntriesResponse /\ r.msuccess
                      /\ r.msource = k /\ r.mdest = i /\ r.mterm = currentTerm'[i]
                      /\ r.mmatchIndex >= matchIndex'[i][k]
  BY DEF M1
<1>1. state[i] = Leader /\ currentTerm'[i] = currentTerm[i]
  <2>1. CASE LFr  BY <2>1 DEF LFr
  <2>2. CASE \E i0 \in Server, v \in Value : ClientRequest(i0, v)
    <3>1. PICK i0 \in Server, v \in Value : ClientRequest(i0, v)  BY <2>2
    <3> QED BY <3>1 DEF ClientRequest, serverVars
  <2>3. CASE \E i0 \in Server : \E xlog : state[i0] \in {Candidate, Proleptor} /\ StartLeadership(i0, xlog)
    <3>1. PICK i0, xlog : i0 \in Server /\ state[i0] \in {Candidate, Proleptor} /\ StartLeadership(i0, xlog)  BY <2>3
    <3>2. state' = [state EXCEPT ![i0] = Leader] /\ matchIndex' = [matchIndex EXCEPT ![i0] = [j \in Server |-> 0]] /\ UNCHANGED currentTerm
      BY <3>1 DEF StartLeadership
    <3>3. i # i0  BY <3>2, <1>0d, StateAssm
    <3> QED BY <3>2, <3>3, <1>0d
  <2> QED BY <1>0, <2>1, <2>2, <2>3 DEF LCases
<1>2. matchIndex'[i][k] = matchIndex[i][k]
      \/ \E m \in DOMAIN messages : /\ m.mtype = AppendEntriesResponse /\ m.msuccess /\ m.mdest = i /\ m.msource = k
                                     /\ m.mterm = currentTerm[i] /\ matchIndex'[i][k] = m.mmatchIndex
  <2>1. CASE UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY <2>1
  <2>2. CASE \E i0 \in Server : Restart(i0)
    <3>1. PICK i0 \in Server : Restart(i0)  BY <2>2
    <3>2. state' = [state EXCEPT ![i0] = Follower] /\ matchIndex' = [matchIndex EXCEPT ![i0] = [j \in Server |-> 0]]  BY <3>1 DEF Restart
    <3>3. i # i0  BY <3>2, <1>0d, StateAssm
    <3> QED BY <3>2, <3>3, <1>0d
  <2>3. CASE \E i0 \in Server : Timeout(i0)
    <3>1. PICK i0 \in Server : Timeout(i0)  BY <2>3
    <3> QED BY <3>1 DEF Timeout, leaderVars
  <2>4. CASE \E i0 \in Server : BecomeLeader(i0)
    <3>1. PICK i0 \in Server : BecomeLeader(i0)  BY <2>4
    <3>2. state[i0] \in {Candidate, Proleptor} /\ (\E xlog : StartLeadership(i0, xlog))
      BY <3>1 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
    <3>3. PICK xlog : StartLeadership(i0, xlog)  BY <3>2
    <3>4. matchIndex' = [matchIndex EXCEPT ![i0] = [j \in Server |-> 0]]  BY <3>3 DEF StartLeadership
    <3>5. i # i0  BY <3>2, <1>1, StateAssm
    <3> QED BY <3>4, <3>5, <1>0d
  <2>5. CASE \E i0 \in Server : AdvanceCommitIndex(i0)
    <3>1. PICK i0 \in Server : AdvanceCommitIndex(i0)  BY <2>5
    <3> QED BY <3>1 DEF AdvanceCommitIndex, leaderVars
  <2>6. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendEntriesRequest(i0, j0, m)
    <3>1. PICK i0, j0, m : HandleAppendEntriesRequest(i0, j0, m)  BY <2>6
    <3> QED BY <3>1 DEF HandleAppendEntriesRequest, leaderVars
  <2>7. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendEntriesResponse(i0, j0, m)
    <3>1. PICK i0 \in Server, j0 \in Server, m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendEntriesResponse(i0, j0, m)
      BY <2>7
    <3>2. CASE i0 = i /\ j0 = k /\ m.msuccess
      <4>1. matchIndex' = [matchIndex EXCEPT ![i0][j0] = m.mmatchIndex] /\ m.mterm = currentTerm[i0]
        BY <3>1, <3>2 DEF HandleAppendEntriesResponse
      <4> QED BY <3>1, <3>2, <4>1, <1>0d
    <3>3. CASE ~(i0 = i /\ j0 = k /\ m.msuccess)
      <4>1. matchIndex' = matchIndex \/ matchIndex' = [matchIndex EXCEPT ![i0][j0] = m.mmatchIndex]
        BY <3>1 DEF HandleAppendEntriesResponse
      <4>2. CASE matchIndex' = matchIndex  BY <4>2
      <4>3. CASE matchIndex' = [matchIndex EXCEPT ![i0][j0] = m.mmatchIndex] /\ ~(i0 = i /\ j0 = k)
        BY <4>3, <1>0d
      <4>4. CASE matchIndex' # matchIndex /\ i0 = i /\ j0 = k /\ ~m.msuccess
        BY <3>1, <4>4 DEF HandleAppendEntriesResponse
      <4> QED BY <3>3, <4>1, <4>2, <4>3, <4>4, <3>1
    <3> QED BY <3>2, <3>3
  <2>8. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendStageEntriesResponse(i0, j0, m)
    <3>1. PICK i0, j0, m : HandleAppendStageEntriesResponse(i0, j0, m)  BY <2>8
    <3> QED BY <3>1 DEF HandleAppendStageEntriesResponse, leaderVars
  <2> QED BY <1>0, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF HCases
<1>3. CASE matchIndex'[i][k] = matchIndex[i][k]
  <2>1. matchIndex[i][k] > 0  BY <1>3
  <2>2. PICK r \in hm : /\ r.mtype = AppendEntriesResponse /\ r.msuccess /\ r.msource = k /\ r.mdest = i
                         /\ r.mterm = currentTerm[i] /\ r.mmatchIndex >= matchIndex[i][k]
    BY <1>1, <2>1 DEF M1
  <2> QED BY <2>2, <1>3, <1>1, <1>0
<1>4. CASE \E m \in DOMAIN messages : /\ m.mtype = AppendEntriesResponse /\ m.msuccess /\ m.mdest = i /\ m.msource = k
                                     /\ m.mterm = currentTerm[i] /\ matchIndex'[i][k] = m.mmatchIndex
  <2>1. PICK m \in DOMAIN messages : /\ m.mtype = AppendEntriesResponse /\ m.msuccess /\ m.mdest = i /\ m.msource = k
                                     /\ m.mterm = currentTerm[i] /\ matchIndex'[i][k] = m.mmatchIndex  BY <1>4
  <2>2. m \in hm  BY <2>1 DEF R14, R13, R12, GA, G1a
  <2>3. m \in hm'  BY <2>2, <1>0
  <2>4. m.mmatchIndex >= matchIndex'[i][k]  BY <2>1, <2>2 DEF AB5, AK
  <2> QED BY <2>1, <2>3, <1>1, <2>4
<1> QED BY <1>2, <1>3, <1>4

LEMMA S1Step ==
  ASSUME R14, AB5, T1, S1, A1, TNext
  PROVE  S1'
<1>0. HCases /\ LCases /\ hm \subseteq hm' /\ TypeOK /\ IT /\ PNext
  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1>0a. currentTerm' = currentTerm \/ (\E i0 \in Server : Timeout(i0)) \/ (\E i0, j0 \in Server : \E m \in DOMAIN messages : UpdateTerm(i0, j0, m))
  BY <1>0, TermCls
<1>0d. DOMAIN state = Server /\ DOMAIN stageMatchSeq = Server /\ \A a \in Server : DOMAIN stageMatchSeq[a] = Server /\ DOMAIN currentTerm = Server
  BY <1>0 DEF TypeOK, T1
<1> SUFFICES ASSUME NEW i \in Server, state'[i] \in {Candidate, Proleptor, Leader}, NEW k \in Server, stageMatchSeq'[i][k] > 0
             PROVE  \E r \in hm' : /\ r.mtype = AppendStageEntriesResponse
                      /\ r.msource = k /\ r.mdest = i /\ r.mterm = currentTerm'[i]
                      /\ r.mmatchSeq >= stageMatchSeq'[i][k]
  BY DEF S1
<1>1. state[i] \in {Candidate, Proleptor, Leader} /\ currentTerm'[i] = currentTerm[i]
  <2>1. CASE LFr
    <3>1. CASE state'[i] = Leader  BY <3>1, <2>1 DEF LFr
    <3>2. CASE state'[i] \in {Candidate, Proleptor}
      <4>1. CASE state[i] = state'[i] /\ currentTerm'[i] = currentTerm[i]  BY <4>1, <3>2
      <4>2. CASE currentTerm'[i] > currentTerm[i]
        <5>1. CASE \E i0 \in Server : Timeout(i0)
          <6>1. PICK i0 \in Server : Timeout(i0)  BY <5>1
          <6>2. currentTerm' = [currentTerm EXCEPT ![i0] = currentTerm[i0] + 1] /\ stageMatchSeq' = [stageMatchSeq EXCEPT ![i0] = [j \in Server |-> 0]]
            BY <6>1 DEF Timeout
          <6>3. i # i0  BY <6>2, <4>2, <1>0d
          <6> QED BY <6>2, <6>3, <1>0d, <4>2
        <5>2. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : UpdateTerm(i0, j0, m)
          <6>1. PICK i0, j0, m : i0 \in Server /\ UpdateTerm(i0, j0, m)  BY <5>2
          <6>2. currentTerm' = [currentTerm EXCEPT ![i0] = m.mterm] /\ state' = [state EXCEPT ![i0] = Follower]  BY <6>1 DEF UpdateTerm
          <6>3. i # i0  BY <6>2, <3>2, <1>0d, StateAssm
          <6> QED BY <6>2, <6>3, <1>0d, <4>2
        <5>3. CASE currentTerm' = currentTerm  BY <5>3, <4>2
        <5> QED BY <1>0a, <5>1, <5>2, <5>3
      <4>0. (state[i] = state'[i] /\ currentTerm'[i] = currentTerm[i]) \/ currentTerm'[i] > currentTerm[i]
        BY <3>2, <2>1 DEF LFr
      <4> QED BY <4>0, <4>1, <4>2, <3>2
    <3> QED BY <3>1, <3>2
  <2>2. CASE \E i0 \in Server, v \in Value : ClientRequest(i0, v)
    <3>1. PICK i0 \in Server, v \in Value : ClientRequest(i0, v)  BY <2>2
    <3> QED BY <3>1 DEF ClientRequest, serverVars
  <2>3. CASE \E i0 \in Server : \E xlog : state[i0] \in {Candidate, Proleptor} /\ StartLeadership(i0, xlog)
    <3>1. PICK i0, xlog : i0 \in Server /\ state[i0] \in {Candidate, Proleptor} /\ StartLeadership(i0, xlog)  BY <2>3
    <3>2. state' = [state EXCEPT ![i0] = Leader] /\ UNCHANGED currentTerm  BY <3>1 DEF StartLeadership
    <3> QED BY <3>1, <3>2, <1>0d
  <2> QED BY <1>0, <2>1, <2>2, <2>3 DEF LCases
<1>2. stageMatchSeq'[i][k] = stageMatchSeq[i][k]
      \/ \E m \in DOMAIN messages : /\ m.mtype = AppendStageEntriesResponse /\ m.mdest = i /\ m.msource = k
                                     /\ m.mterm = currentTerm[i] /\ stageMatchSeq'[i][k] = Max({stageMatchSeq[i][k], m.mmatchSeq})
  <2>1. CASE UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY <2>1
  <2>2. CASE \E i0 \in Server : Restart(i0)
    <3>1. PICK i0 \in Server : Restart(i0)  BY <2>2
    <3>2. stageMatchSeq' = [stageMatchSeq EXCEPT ![i0] = [j \in Server |-> 0]]  BY <3>1 DEF Restart
    <3>3. i # i0  BY <3>2, <1>0d
    <3> QED BY <3>2, <3>3, <1>0d
  <2>3. CASE \E i0 \in Server : Timeout(i0)
    <3>1. PICK i0 \in Server : Timeout(i0)  BY <2>3
    <3>2. stageMatchSeq' = [stageMatchSeq EXCEPT ![i0] = [j \in Server |-> 0]]  BY <3>1 DEF Timeout
    <3>3. i # i0  BY <3>2, <1>0d
    <3> QED BY <3>2, <3>3, <1>0d
  <2>4. CASE \E i0 \in Server : BecomeLeader(i0)
    <3>1. PICK i0 \in Server : BecomeLeader(i0)  BY <2>4
    <3>2. PICK xlog : StartLeadership(i0, xlog)  BY <3>1 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
    <3> QED BY <3>2 DEF StartLeadership, stageVars
  <2>5. CASE \E i0 \in Server : AdvanceCommitIndex(i0)
    <3>1. PICK i0 \in Server : AdvanceCommitIndex(i0)  BY <2>5
    <3> QED BY <3>1 DEF AdvanceCommitIndex, stageVars
  <2>6. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendEntriesRequest(i0, j0, m)
    <3>1. PICK i0, j0, m : HandleAppendEntriesRequest(i0, j0, m)  BY <2>6
    <3> QED BY <3>1 DEF HandleAppendEntriesRequest, stageVars
  <2>7. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendEntriesResponse(i0, j0, m)
    <3>1. PICK i0, j0, m : HandleAppendEntriesResponse(i0, j0, m)  BY <2>7
    <3> QED BY <3>1 DEF HandleAppendEntriesResponse, stageVars
  <2>8. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendStageEntriesResponse(i0, j0, m)
    <3>1. PICK i0 \in Server, j0 \in Server, m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendStageEntriesResponse(i0, j0, m)
      BY <2>8
    <3>2. stageMatchSeq' = [stageMatchSeq EXCEPT ![i0][j0] = Max({stageMatchSeq[i0][j0], m.mmatchSeq})] /\ m.mterm = currentTerm[i0]
      BY <3>1 DEF HandleAppendStageEntriesResponse
    <3>3. CASE i0 = i /\ j0 = k  BY <3>1, <3>2, <3>3, <1>0d
    <3>4. CASE ~(i0 = i /\ j0 = k)  BY <3>2, <3>4, <1>0d
    <3> QED BY <3>3, <3>4
  <2> QED BY <1>0, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8 DEF HCases
<1>3. CASE stageMatchSeq'[i][k] = stageMatchSeq[i][k]
  <2>1. PICK r \in hm : /\ r.mtype = AppendStageEntriesResponse /\ r.msource = k /\ r.mdest = i
                         /\ r.mterm = currentTerm[i] /\ r.mmatchSeq >= stageMatchSeq[i][k]
    BY <1>1, <1>3 DEF S1
  <2> QED BY <2>1, <1>3, <1>1, <1>0
<1>4. CASE \E m \in DOMAIN messages : /\ m.mtype = AppendStageEntriesResponse /\ m.mdest = i /\ m.msource = k
                                     /\ m.mterm = currentTerm[i] /\ stageMatchSeq'[i][k] = Max({stageMatchSeq[i][k], m.mmatchSeq})
  <2>1. PICK m \in DOMAIN messages : /\ m.mtype = AppendStageEntriesResponse /\ m.mdest = i /\ m.msource = k
                                     /\ m.mterm = currentTerm[i] /\ stageMatchSeq'[i][k] = Max({stageMatchSeq[i][k], m.mmatchSeq})  BY <1>4
  <2>2. m \in hm /\ m.mmatchSeq \in Nat  BY <2>1 DEF R14, R13, R12, GA, G1a, A1
  <2>3. stageMatchSeq[i][k] \in Nat  BY DEF T1
  <2>4. Max({stageMatchSeq[i][k], m.mmatchSeq}) \in {stageMatchSeq[i][k], m.mmatchSeq}
        /\ Max({stageMatchSeq[i][k], m.mmatchSeq}) >= stageMatchSeq[i][k] /\ Max({stageMatchSeq[i][k], m.mmatchSeq}) >= m.mmatchSeq
    BY <2>2, <2>3, MaxTwo
  <2>5. CASE stageMatchSeq'[i][k] = m.mmatchSeq
    <3>1. m \in hm'  BY <2>2, <1>0
    <3>2. m.mmatchSeq >= stageMatchSeq'[i][k]  BY <2>5, <2>2
    <3> QED BY <3>1, <3>2, <2>1, <1>1
  <2>6. CASE stageMatchSeq'[i][k] = stageMatchSeq[i][k]  BY <2>6, <1>3
  <2> QED BY <2>1, <2>4, <2>5, <2>6
<1> QED BY <1>2, <1>3, <1>4

THEOREM HPStep == ASSUME R14, AB5, HP, TNext PROVE HP'
<1>1. T1'  BY T1Step DEF HP
<1>2. AEc'  BY AEcStep DEF HP
<1>3. M1'  BY M1Step DEF HP
<1>4. S1'  BY S1Step DEF HP
<1>5. A1'  BY A1Step DEF HP
<1>6. L6'  BY L6Step DEF HP
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF HP

THEOREM FactHP == TSpec => [](R14 /\ AB5 /\ HP)
<1>1. TSpec => [](R14 /\ AB5)  BY FactAB5
<1>2. TInit => HP  BY HPInit
<1>3. R14 /\ AB5 /\ HP /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> => HP'
  <2> SUFFICES ASSUME R14, AB5, HP, [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> PROVE HP'  OBVIOUS
  <2>1. CASE TNext  BY <2>1, HPStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
    <3>1. UNCHANGED <<messages, state, currentTerm, elections, commitIndex, matchIndex, stageMatchSeq, hl, hm>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars, stageVars
    <3> QED BY <3>1 DEF HP, T1, AEc, M1, S1, A1, L6
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF TSpec

=============================================================================
