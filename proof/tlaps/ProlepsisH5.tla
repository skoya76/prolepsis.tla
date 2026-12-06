------------------------------ MODULE ProlepsisH5 ------------------------------
(***************************************************************************)
(* Lemma H part 5: the inductive step for LHB = SM1 /\ SM2 /\ SM3.          *)
(***************************************************************************)
EXTENDS ProlepsisH4

LEMMA TermMono ==
  ASSUME R14, AB5, TNext
  PROVE  \A i \in Server : currentTerm'[i] \in Nat /\ currentTerm[i] \in Nat /\ currentTerm'[i] >= currentTerm[i]
<1>0. PNext /\ TypeOK /\ IT /\ TypeOK'  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1>1. currentTerm' = currentTerm \/ (\E i \in Server : Timeout(i)) \/ (\E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m))
  BY <1>0, TermCls
<1> SUFFICES ASSUME NEW i \in Server
             PROVE  currentTerm'[i] \in Nat /\ currentTerm[i] \in Nat /\ currentTerm'[i] >= currentTerm[i]
  OBVIOUS
<1>2. currentTerm'[i] \in Nat /\ currentTerm[i] \in Nat  BY <1>0 DEF TypeOK
<1>3. CASE currentTerm' = currentTerm  BY <1>3, <1>2
<1>4. CASE \E i0 \in Server : Timeout(i0)
  <2>1. PICK i0 \in Server : Timeout(i0)  BY <1>4
  <2>2. currentTerm' = [currentTerm EXCEPT ![i0] = currentTerm[i0] + 1]  BY <2>1 DEF Timeout
  <2>3. DOMAIN currentTerm = Server  BY <1>0 DEF TypeOK
  <2> QED BY <2>2, <2>3, <1>2
<1>5. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : UpdateTerm(i0, j0, m)
  <2>1. PICK i0, j0, m : i0 \in Server /\ UpdateTerm(i0, j0, m)  BY <1>5
  <2>2. currentTerm' = [currentTerm EXCEPT ![i0] = m.mterm] /\ m.mterm > currentTerm[i0]  BY <2>1 DEF UpdateTerm
  <2>3. DOMAIN currentTerm = Server  BY <1>0 DEF TypeOK
  <2> QED BY <2>2, <2>3, <1>2
<1> QED BY <1>1, <1>3, <1>4, <1>5

LEMMA DtMono ==
  ASSUME R14, AB5, TNext
  PROVE  \A i \in Server : (IF state'[i] \in {Candidate, Proleptor} THEN currentTerm'[i] - 1 ELSE currentTerm'[i]) >= dt(i)
<1>0. LCases /\ TypeOK  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1>1. \A i \in Server : currentTerm'[i] \in Nat /\ currentTerm[i] \in Nat /\ currentTerm'[i] >= currentTerm[i]  BY TermMono
<1> SUFFICES ASSUME NEW i \in Server
             PROVE  (IF state'[i] \in {Candidate, Proleptor} THEN currentTerm'[i] - 1 ELSE currentTerm'[i]) >= dt(i)
  OBVIOUS
<1>2. CASE LFr
  <2>1. CASE state'[i] \in {Candidate, Proleptor}
    <3>1. (state[i] = state'[i] /\ currentTerm'[i] = currentTerm[i]) \/ currentTerm'[i] > currentTerm[i]
      BY <2>1, <1>2 DEF LFr
    <3> QED BY <3>1, <2>1, <1>1 DEF dt
  <2>2. CASE state'[i] \notin {Candidate, Proleptor}  BY <2>2, <1>1 DEF dt
  <2> QED BY <2>1, <2>2
<1>3. CASE \E i0 \in Server, v \in Value : ClientRequest(i0, v)
  <2>1. PICK i0 \in Server, v \in Value : ClientRequest(i0, v)  BY <1>3
  <2> QED BY <2>1, <1>1 DEF ClientRequest, serverVars, dt
<1>4. CASE \E i0 \in Server : \E xlog : state[i0] \in {Candidate, Proleptor} /\ StartLeadership(i0, xlog)
  <2>1. PICK i0, xlog : i0 \in Server /\ state[i0] \in {Candidate, Proleptor} /\ StartLeadership(i0, xlog)  BY <1>4
  <2>2. state' = [state EXCEPT ![i0] = Leader] /\ UNCHANGED currentTerm  BY <2>1 DEF StartLeadership
  <2>3. DOMAIN state = Server  BY <1>0 DEF TypeOK
  <2>4. CASE i = i0  BY <2>4, <2>2, <2>3, <2>1, <1>1, StateAssm DEF dt
  <2>5. CASE i # i0  BY <2>5, <2>2, <2>3, <1>1 DEF dt
  <2> QED BY <2>4, <2>5
<1> QED BY <1>0, <1>2, <1>3, <1>4 DEF LCases

LEMMA RetPre ==
  ASSUME NEW a, NEW b, NEW c \in Nat, Len(a) \in Nat, Len(b) \in Nat, c <= Len(a), Pre(a, b)
  PROVE  Len(b) >= c /\ \A k \in 1..c : b[k] = a[k]
<1>1. Len(b) >= c  BY SMT DEF Pre
<1>2. \A k \in 1..c : b[k] = a[k]
  <2> SUFFICES ASSUME NEW k \in 1..c PROVE b[k] = a[k]  OBVIOUS
  <2>1. k \in 1..Len(a)  BY SMT
  <2> QED BY <2>1 DEF Pre
<1> QED BY <1>1, <1>2

LEMMA HAERLogA ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m)
  PROVE  \/ log' = log
         \/ /\ state[i] = Follower /\ m.mterm = currentTerm[i] /\ m.mentries # << >>
            /\ Len(log[i]) >= m.mprevLogIndex + 1 /\ log[i][m.mprevLogIndex + 1].term # m.mentries[1].term
         \/ /\ state[i] = Follower /\ m.mterm = currentTerm[i] /\ m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex
BY DEF HandleAppendEntriesRequest, logVars

LEMMA HAERLogB ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m),
         m.mprevLogIndex \in Nat, Len(log[i]) \in Nat,
         m.mentries # << >>, Len(log[i]) >= m.mprevLogIndex + 1, log[i][m.mprevLogIndex + 1].term # m.mentries[1].term, log' # log
  PROVE  /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
         /\ commitIndex' = commitIndex
<1>1. Len(log[i]) # m.mprevLogIndex  BY SMT
<1> QED BY <1>1 DEF HandleAppendEntriesRequest, logVars

LEMMA HAERLogC ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m),
         m.mprevLogIndex \in Nat, Len(log[i]) \in Nat,
         m.mentries # << >>, Len(log[i]) = m.mprevLogIndex, log' # log
  PROVE  /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
         /\ commitIndex' = commitIndex
<1>1. ~(Len(log[i]) >= m.mprevLogIndex + 1)  BY SMT
<1> QED BY <1>1 DEF HandleAppendEntriesRequest, logVars

LEMMA HAERCommit ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m), commitIndex' # commitIndex
  PROVE  /\ state[i] = Follower /\ m.mterm = currentTerm[i] /\ commitIndex' = [commitIndex EXCEPT ![i] = m.mcommitIndex]
         /\ log' = log /\ UNCHANGED serverVars
         /\ (m.mprevLogIndex = 0 \/ (m.mprevLogIndex > 0 /\ m.mprevLogIndex <= Len(log[i]) /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term))
         /\ (m.mentries # << >> => Len(log[i]) >= m.mprevLogIndex + 1 /\ log[i][m.mprevLogIndex + 1].term = m.mentries[1].term)
BY DEF HandleAppendEntriesRequest, logVars

LEMMA RetStart ==
  ASSUME R14, AB5, SM2, L8', LMAg', TNext, NEW i0 \in Server, NEW xlog, state[i0] \in {Candidate, Proleptor},
         StartLeadership(i0, xlog), commitIndex[i0] > 0, commitIndex[i0] \in Nat
  PROVE  Len(xlog) >= commitIndex[i0] /\ \A k \in 1..commitIndex[i0] : xlog[k] = log[i0][k]
<1>0. DOMAIN log = Server /\ currentTerm[i0] \in Nat /\ Typed(xlog)
  <2>1. IT' /\ TypeOK /\ IT  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
  <2>2. log' = [log EXCEPT ![i0] = xlog]  BY DEF StartLeadership
  <2>3. DOMAIN log = Server  BY <2>1 DEF IT, ITb, I0
  <2> QED BY <2>1, <2>2, <2>3 DEF TypeOK, IT, ITb, I1
<1>1. PICK x \in Nat, t \in Nat, P \in AL : IC(x, t) /\ Has(P, x, t) /\ commitIndex[i0] <= x /\ t <= dt(i0) /\ CP(log[i0], commitIndex[i0], P)
  BY DEF SM2, Cert
<1>2. t <= currentTerm[i0] - 1  BY <1>1, StateAssm DEF dt
<1>3. IC(x, t)'  BY <1>1, ICMono
<1>4. elections' = elections \cup {[eterm |-> currentTerm[i0], eleader |-> i0, elog |-> xlog, evotes |-> votesGranted[i0], evoterLog |-> voterLog[i0]]}
      /\ log' = [log EXCEPT ![i0] = xlog]
  BY DEF StartLeadership
<1>5. Has(xlog, x, t)
  <2>1. [eterm |-> currentTerm[i0], eleader |-> i0, elog |-> xlog, evotes |-> votesGranted[i0], evoterLog |-> voterLog[i0]] \in elections'  BY <1>4
  <2>2. currentTerm[i0] > t  BY <1>2, <1>0, SMT
  <2> QED BY <2>1, <2>2, <1>3 DEF L8
<1>6. xlog \in AL'  BY <1>4, <1>0 DEF AL
<1>7. P \in AL'  BY <1>1, StepMono
<1>8. Typed(P)  BY <1>1 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I1, AL
<1>9. Len(P) \in Nat /\ Len(xlog) \in Nat  BY <1>0, <1>8, TypedLen
<1>10. \A k \in 1..x : xlog[k] = P[k]
  BY <1>5, <1>6, <1>7, <1>1, <1>9 DEF LMAg, Has
<1>11. Len(xlog) >= commitIndex[i0]  BY <1>5, <1>1, <1>9, SMT DEF Has
<1>12. \A k \in 1..commitIndex[i0] : xlog[k] = log[i0][k]
  <2> SUFFICES ASSUME NEW k \in 1..commitIndex[i0] PROVE xlog[k] = log[i0][k]  OBVIOUS
  <2>1. k \in 1..x  BY <1>1, SMT
  <2>2. log[i0][k] = P[k]  BY <1>1 DEF CP
  <2> QED BY <2>1, <2>2, <1>10
<1> QED BY <1>11, <1>12

LEMMA Ret ==
  ASSUME R14, AB5, HP, SM1, SM2, L8, L8', LMAg', TNext, NEW i \in Server,
         commitIndex[i] > 0, commitIndex'[i] = commitIndex[i]
  PROVE  Len(log'[i]) >= commitIndex[i] /\ \A k \in 1..commitIndex[i] : log'[i][k] = log[i][k]
<1>0. PNext /\ TypeOK /\ IT /\ IT' /\ StepL  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1>0a. LogCases  BY <1>0, LogStep
<1>1. commitIndex[i] \in Nat /\ Typed(log[i]) /\ Len(log[i]) \in Nat /\ commitIndex[i] <= Len(log[i]) /\ DOMAIN log = Server
  BY <1>0, TypedLen DEF HP, T1, SM1, IT, ITb, I0, I1
<1>2. CASE log' = log  BY <1>2, <1>1
<1>3. CASE \E i0 \in Server, v \in Value : state[i0] = Leader /\ ClientRequest(i0, v)
  <2>1. PICK i0 \in Server, v \in Value : state[i0] = Leader /\ ClientRequest(i0, v)  BY <1>3
  <2>2. UNCHANGED serverVars  BY <2>1, StateAssm DEF ClientRequest
  <2>3. CASE i = i0
    <3>1. state'[i] = Leader  BY <2>1, <2>2, <2>3 DEF serverVars
    <3>2. Pre(log[i], log'[i])  BY <3>1, <1>0, <2>1, <2>3, StateAssm DEF StepL
    <3>3. Typed(log'[i])  BY <1>0 DEF IT, ITb, I1
    <3>4. Len(log'[i]) \in Nat  BY <3>3, TypedLen
    <3> QED BY <3>2, <3>4, <1>1, RetPre
  <2>4. CASE i # i0
    <3>1. log' = log \/ \E ll : log' = [log EXCEPT ![i0] = ll]  BY <2>1 DEF ClientRequest, logVars
    <3> QED BY <3>1, <2>4, <1>1
  <2> QED BY <2>3, <2>4
<1>4. CASE \E i0 \in Server, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j0, m)
  <2>1. PICK i0 \in Server, j0 \in Server, m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j0, m)  BY <1>4
  <2>2. CASE log' = log  BY <2>2, <1>1
  <2>3x. CASE log' # log /\ i # i0
    <3>1. log' = log \/ \E ll : log' = [log EXCEPT ![i0] = ll]  BY <2>1 DEF HandleAppendEntriesRequest, logVars
    <3> QED BY <3>1, <2>3x, <1>1
  <2>3. CASE log' # log /\ i = i0
    <3>1. i = i0  BY <2>3
    <3>2. Typed(m.mentries) /\ m.mprevLogIndex \in Nat /\ Typed(m.mlog)  BY <2>1 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I6, MTy
    <3>3. (state[i0] = Follower /\ m.mterm = currentTerm[i0] /\ m.mentries # << >>
            /\ Len(log[i0]) >= m.mprevLogIndex + 1 /\ log[i0][m.mprevLogIndex + 1].term # m.mentries[1].term)
          \/ (state[i0] = Follower /\ m.mterm = currentTerm[i0] /\ m.mentries # << >> /\ Len(log[i0]) = m.mprevLogIndex)
      BY <2>1, <2>3, HAERLogA
    <3>4. CASE state[i0] = Follower /\ m.mterm = currentTerm[i0] /\ m.mentries # << >>
                /\ Len(log[i0]) >= m.mprevLogIndex + 1 /\ log[i0][m.mprevLogIndex + 1].term # m.mentries[1].term
      <4>1. log' = [log EXCEPT ![i0] = [k \in 1..(Len(log[i0]) - 1) |-> log[i0][k]]]  BY <3>4, <2>1, <2>3, <3>2, <1>1, <3>1, HAERLogB
      <4>2. PICK x \in Nat, t \in Nat, P \in AL : IC(x, t) /\ Has(P, x, t) /\ commitIndex[i] <= x /\ t <= dt(i) /\ CP(log[i], commitIndex[i], P)
        BY DEF SM2, Cert
      <4>3. t <= currentTerm[i0]  BY <4>2, <3>4, <3>1, StateAssm DEF dt
      <4>4. commitIndex[i] < m.mprevLogIndex + 1
        <5> SUFFICES ASSUME commitIndex[i] >= m.mprevLogIndex + 1 PROVE FALSE  BY <3>2, <1>1, SMT
        <5>1. m.mprevLogIndex + 1 \in 1..x  BY <4>2, <3>2, <1>1, SMT
        <5>2. m.mprevLogIndex + 1 <= Len(m.mlog) /\ m.mentries[1] = m.mlog[m.mprevLogIndex + 1]
          BY <3>4, <2>1 DEF R14, R13, R12, R11, R10, R9, B7, MB, M2, M2one
        <5>3. m.mterm >= t /\ m.mterm \in Nat  BY <3>4, <4>3, <2>1, <1>0 DEF TypeOK, MsgOK
        <5>4. m.mlog[m.mprevLogIndex + 1] = P[m.mprevLogIndex + 1]
          BY <4>2, <5>1, <5>2, <5>3, <2>1, AEAgree DEF HP, R14
        <5>5. log[i0][m.mprevLogIndex + 1] = P[m.mprevLogIndex + 1]  BY <4>2, <3>1, <3>2, <1>1, <5>1 DEF CP
        <5> QED BY <3>4, <5>2, <5>4, <5>5
      <4>5. commitIndex[i] <= Len(log[i0]) - 1  BY <4>4, <3>4, <3>2, <1>1, <3>1, SMT
      <4>6a. Len(log[i0]) - 1 \in Nat /\ Len(log[i0]) - 1 <= Len(log[i0])  BY <3>1, <1>1, <3>4, <3>2, SMT
      <4>6b. Typed(log[i0])  BY <3>1, <1>1
      <4>6. Typed([k \in 1..(Len(log[i0]) - 1) |-> log[i0][k]]) /\ Len([k \in 1..(Len(log[i0]) - 1) |-> log[i0][k]]) = Len(log[i0]) - 1
            /\ \A k \in 1..(Len(log[i0]) - 1) : [k2 \in 1..(Len(log[i0]) - 1) |-> log[i0][k2]][k] = log[i0][k]
        BY <4>6a, <4>6b, TypedPrefix
      <4>7. log'[i] = [k \in 1..(Len(log[i0]) - 1) |-> log[i0][k]]  BY <4>1, <3>1, <1>1
      <4> QED
        <5>1. \A k \in 1..commitIndex[i] : log'[i][k] = log[i][k]
          <6> SUFFICES ASSUME NEW k \in 1..commitIndex[i] PROVE log'[i][k] = log[i][k]  OBVIOUS
          <6>1. k \in 1..(Len(log[i0]) - 1)  BY <4>5, <3>1, <1>1, SMT
          <6> QED BY <6>1, <4>6, <4>7, <3>1
        <5> QED BY <5>1, <4>5, <4>6, <4>7, <3>1, <1>1, SMT
    <3>5. CASE state[i0] = Follower /\ m.mterm = currentTerm[i0] /\ m.mentries # << >> /\ Len(log[i0]) = m.mprevLogIndex
      <4>1. log' = [log EXCEPT ![i0] = Append(log[i0], m.mentries[1])]  BY <3>5, <2>1, <2>3, <3>2, <1>1, <3>1, HAERLogC
      <4>2a. Len(m.mentries) \in Nat  BY <3>2, TypedLen
      <4>2b. PICK S : m.mentries \in Seq(S)  BY <3>2 DEF Typed, IsSeq
      <4>2. Len(m.mentries) \in Nat /\ Len(m.mentries) >= 1  BY <4>2a, <4>2b, <3>5, EmptySeq, SMT
      <4>3. Ent(m.mentries[1])  BY <3>2, <4>2 DEF Typed
      <4>4. Typed(Append(log[i0], m.mentries[1])) /\ Len(Append(log[i0], m.mentries[1])) = Len(log[i0]) + 1
            /\ \A k \in 1..Len(log[i0]) : Append(log[i0], m.mentries[1])[k] = log[i0][k]
        BY <3>1, <1>1, <4>3, TypedAppend
      <4>5. log'[i] = Append(log[i0], m.mentries[1])  BY <4>1, <3>1, <1>1
      <4> QED BY <4>4, <4>5, <3>1, <1>1, SMT
    <3> QED BY <3>3, <3>4, <3>5
  <2> QED BY <2>2, <2>3, <2>3x
<1>5. CASE \E i0 \in Server : BecomeLeader(i0)
  <2>1. PICK i0 \in Server : BecomeLeader(i0)  BY <1>5
  <2>2. state[i0] \in {Candidate, Proleptor} /\ (\E xlog : StartLeadership(i0, xlog))
    BY <2>1 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
  <2>3. PICK xlog : StartLeadership(i0, xlog)  BY <2>2
  <2>4. log' = [log EXCEPT ![i0] = xlog]  BY <2>3 DEF StartLeadership
  <2>5. CASE i = i0
    <3>1. Len(xlog) >= commitIndex[i0] /\ \A k \in 1..commitIndex[i0] : xlog[k] = log[i0][k]
      BY <2>2, <2>3, <2>5, <1>1, RetStart DEF HP
    <3>2. log'[i0] = xlog  BY <2>4, <1>1
    <3> QED BY <3>1, <3>2, <2>5
  <2>6. CASE i # i0  BY <2>4, <2>6, <1>1
  <2> QED BY <2>5, <2>6
<1> QED BY <1>0a, <1>2, <1>3, <1>4, <1>5 DEF LogCases

=============================================================================
