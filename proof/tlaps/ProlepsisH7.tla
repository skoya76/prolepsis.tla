------------------------------ MODULE ProlepsisH7 ------------------------------
(***************************************************************************)
(* Lemma H part 7: LHB is inductive.                                       *)
(***************************************************************************)
EXTENDS ProlepsisH6

LEMMA Xfer2 ==
  ASSUME R14, AB5, TNext, NEW i \in Server, NEW c \in Nat, NEW T \in Int, Cert(log[i], c, T),
         commitIndex'[i] = c, c > 0,
         T <= (IF state'[i] \in {Candidate, Proleptor} THEN currentTerm'[i] - 1 ELSE currentTerm'[i]),
         c <= Len(log'[i]), \A k \in 1..c : log'[i][k] = log[i][k],
         currentTerm'[i] \in Nat
  PROVE  Cert(log[i], commitIndex[i], dt(i))'
<1> PICK l2, c2, T2 : l2 = log'[i] /\ c2 = commitIndex'[i] /\ T2 = (IF state'[i] \in {Candidate, Proleptor} THEN currentTerm'[i] - 1 ELSE currentTerm'[i])
  OBVIOUS
<1>1. T2 \in Int  BY SMT
<1>2. Cert(l2, c2, T2)'  BY <1>1, CertXfer
<1> QED BY <1>2 DEF dt

LEMMA LHBi ==
  ASSUME R14, AB5, HP, SM1, SM2, SM3, L8, L8', LMAg', TNext, NEW i \in Server
  PROVE  commitIndex'[i] <= Len(log'[i]) /\ (commitIndex'[i] > 0 => Cert(log[i], commitIndex[i], dt(i))')
<1>0. HCases /\ TypeOK /\ IT /\ IT' /\ currentTerm'[i] \in Nat /\ currentTerm[i] \in Nat /\ PNext
  BY StepFacts, TermMono DEF R14, R13, R12, R11, R10, R9, B7
<1>0t. T1'  BY T1Step DEF HP
<1>0a. commitIndex[i] \in Nat /\ commitIndex'[i] \in Nat /\ Typed(log'[i]) /\ Len(log'[i]) \in Nat /\ DOMAIN commitIndex = Server
  BY <1>0, <1>0t, TypedLen DEF HP, T1, IT, ITb, I1
<1>0b. (IF state'[i] \in {Candidate, Proleptor} THEN currentTerm'[i] - 1 ELSE currentTerm'[i]) >= dt(i)  BY DtMono
<1>1. CASE commitIndex'[i] = 0  BY <1>1, <1>0a
<1>2. CASE commitIndex'[i] > 0 /\ commitIndex'[i] = commitIndex[i]
  <2>1. Len(log'[i]) >= commitIndex[i] /\ \A k \in 1..commitIndex[i] : log'[i][k] = log[i][k]  BY <1>2, Ret
  <2>2. Cert(log[i], commitIndex[i], dt(i))  BY <1>2 DEF SM2
  <2>3. dt(i) \in Int  BY <1>0 DEF dt, TypeOK
  <2>4. Cert(log[i], commitIndex[i], dt(i))'  BY <1>2, <1>0a, <1>0b, <1>0, <2>1, <2>2, <2>3, Xfer2
  <2> QED BY <2>1, <2>4, <1>2
<1>3. CASE commitIndex'[i] > 0 /\ commitIndex'[i] # commitIndex[i]
  <2>1. \E x \in Nat : x = commitIndex'[i]  BY <1>0a
  <2>2. CASE \E i0 \in Server : AdvanceCommitIndex(i0)
    <3>1. PICK i0 \in Server : AdvanceCommitIndex(i0)  BY <2>2
    <3>2. commitIndex' = [commitIndex EXCEPT ![i0] = commitIndex'[i0]] /\ UNCHANGED <<serverVars, log>>
      BY <3>1 DEF AdvanceCommitIndex
    <3>3. i = i0  BY <3>2, <1>3, <1>0a
    <3>4. Cert(log[i], commitIndex'[i], currentTerm[i]) /\ state[i] = Leader  BY <3>1, <3>3, <1>3, AdvNew DEF HP
    <3>5. state'[i] = Leader /\ currentTerm'[i] = currentTerm[i] /\ log'[i] = log[i]  BY <3>2, <3>4 DEF serverVars
    <3>6. commitIndex'[i] <= Len(log[i])  BY <3>4 DEF Cert, CP
    <3>7. Cert(log[i], commitIndex[i], dt(i))'
      BY <3>4, <3>5, <3>6, <1>0a, <1>0, <1>3, StateAssm, Xfer2 DEF Cert, CP
    <3> QED BY <3>5, <3>6, <3>7
  <2>3. CASE \E i0 \in Server, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j0, m)
    <3>1. PICK i0 \in Server, j0 \in Server, m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j0, m)  BY <2>3
    <3>2. commitIndex' # commitIndex  BY <1>3
    <3>3. commitIndex' = [commitIndex EXCEPT ![i0] = m.mcommitIndex]  BY <3>1, <3>2, HAERCommit
    <3>4. i = i0  BY <3>3, <1>3, <1>0a
    <3>5. Cert(log[i], commitIndex'[i], currentTerm[i]) /\ state[i] = Follower /\ log' = log /\ UNCHANGED serverVars
      BY <3>1, <3>2, <3>4, <1>3, HAERNew DEF HP
    <3>6. state'[i] = Follower /\ currentTerm'[i] = currentTerm[i]  BY <3>5 DEF serverVars
    <3>7. commitIndex'[i] <= Len(log[i])  BY <3>5 DEF Cert, CP
    <3>8. Cert(log[i], commitIndex[i], dt(i))'
      BY <3>5, <3>6, <3>7, <1>0a, <1>0, <1>3, StateAssm, Xfer2 DEF Cert, CP
    <3> QED BY <3>5, <3>7, <3>8
  <2>4. CASE commitIndex' = commitIndex  BY <2>4, <1>3
  <2>5. CASE \E i0 \in Server : Restart(i0)
    <3>1. PICK i0 \in Server : Restart(i0)  BY <2>5
    <3>2. commitIndex' = [commitIndex EXCEPT ![i0] = 0]  BY <3>1 DEF Restart
    <3> QED BY <3>2, <1>3, <1>0a
  <2>6. CASE \E i0 \in Server : Timeout(i0)
    <3>1. PICK i0 \in Server : Timeout(i0)  BY <2>6
    <3> QED BY <3>1, <1>3 DEF Timeout, logVars
  <2>7. CASE \E i0 \in Server : BecomeLeader(i0)
    <3>1. PICK i0 \in Server : BecomeLeader(i0)  BY <2>7
    <3>2. PICK xlog : StartLeadership(i0, xlog)  BY <3>1 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
    <3> QED BY <3>2, <1>3 DEF StartLeadership
  <2>8. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendEntriesResponse(i0, j0, m)
    <3>1. PICK i0, j0, m : HandleAppendEntriesResponse(i0, j0, m)  BY <2>8
    <3> QED BY <3>1, <1>3 DEF HandleAppendEntriesResponse, logVars
  <2>9. CASE \E i0, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse /\ m.mdest = i0 /\ m.msource = j0 /\ HandleAppendStageEntriesResponse(i0, j0, m)
    <3>1. PICK i0, j0, m : HandleAppendStageEntriesResponse(i0, j0, m)  BY <2>9
    <3> QED BY <3>1, <1>3 DEF HandleAppendStageEntriesResponse, logVars
  <2> QED BY <1>0, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <1>3 DEF HCases
<1> QED BY <1>1, <1>2, <1>3, <1>0a

LEMMA SM3Step ==
  ASSUME R14, AB5, HP, SM1, SM2, SM3, TNext
  PROVE  SM3'
<1>0. NewAE5 /\ TypeOK /\ IT /\ PNext  BY StepFacts DEF R14, R13, R12, R11, R10, R9, B7
<1> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesRequest, m.mcommitIndex > 0
             PROVE  Cert(m.mlog, m.mcommitIndex, m.mterm)'
  BY DEF SM3
<1>1. CASE m \in DOMAIN messages
  <2>1. Cert(m.mlog, m.mcommitIndex, m.mterm)  BY <1>1 DEF SM3
  <2>2a. m.mcommitIndex \in Nat  BY <1>1 DEF HP, AEc
  <2>2b. m.mterm \in Int  BY <1>1, <1>0 DEF TypeOK, MsgOK
  <2>2. m.mcommitIndex \in Nat /\ m.mterm \in Int  BY <2>2a, <2>2b
  <2>3. PICK x \in Nat, t \in Nat, P \in AL : IC(x, t) /\ Has(P, x, t) /\ m.mcommitIndex <= x /\ t <= m.mterm /\ CP(m.mlog, m.mcommitIndex, P)
    BY <2>1 DEF Cert
  <2>4. \A k \in 1..m.mcommitIndex : m.mlog[k] = m.mlog[k]  OBVIOUS
  <2>5. m.mcommitIndex <= Len(m.mlog)  BY <2>3 DEF CP
  <2> QED BY <2>1, <2>2, <2>4, <2>5, CertXfer
<1>2. CASE m \notin DOMAIN messages
  <2>1. AEC5(m)  BY <1>2, <1>0 DEF NewAE5
  <2>2. PICK i \in Server, j \in Server : /\ state[i] = Leader /\ m.mterm = currentTerm[i] /\ m.mlog = log[i]
        /\ m.mcommitIndex = Min({commitIndex[i], Min({Len(log[i]), nextIndex[i][j]})})
    BY <2>1 DEF AEC5
  <2>3. commitIndex[i] \in Nat /\ Typed(log[i]) /\ Len(log[i]) \in Nat /\ nextIndex[i][j] \in Nat /\ currentTerm[i] \in Nat
    BY <1>0, TypedLen DEF HP, T1, IT, ITb, I0, I1, TypeOK
  <2>4. Min({Len(log[i]), nextIndex[i][j]}) \in Nat  BY <2>3, MinTwo
  <2>5. m.mcommitIndex \in Nat /\ m.mcommitIndex <= commitIndex[i]  BY <2>2, <2>3, <2>4, MinTwo
  <2>5a. m.mcommitIndex > 0  OBVIOUS
  <2>6. commitIndex[i] > 0  BY <2>5, <2>5a, <2>3, SMT
  <2>7. Cert(log[i], commitIndex[i], dt(i))  BY <2>6 DEF SM2
  <2>8. dt(i) = currentTerm[i]  BY <2>2, StateAssm DEF dt
  <2>9. PICK x \in Nat, t \in Nat, P \in AL : IC(x, t) /\ Has(P, x, t) /\ commitIndex[i] <= x /\ t <= dt(i) /\ CP(log[i], commitIndex[i], P)
    BY <2>7 DEF Cert
  <2>10. commitIndex[i] <= Len(log[i])  BY <2>9 DEF CP
  <2>11. Cert(log[i], m.mcommitIndex, currentTerm[i])
    <3>1. \A k \in 1..m.mcommitIndex : log[i][k] = P[k]
      <4> SUFFICES ASSUME NEW k \in 1..m.mcommitIndex PROVE log[i][k] = P[k]  OBVIOUS
      <4>1. k \in 1..commitIndex[i]  BY <2>5, <2>3, SMT
      <4> QED BY <4>1, <2>9 DEF CP
    <3>2. m.mcommitIndex <= x /\ t <= currentTerm[i] /\ m.mcommitIndex <= Len(log[i])  BY <2>9, <2>8, <2>5, <2>10, <2>3, SMT
    <3> QED BY <2>9, <3>1, <3>2 DEF Cert, CP
  <2>12. m.mterm \in Int  BY <2>2, <2>3
  <2>13. \A k \in 1..m.mcommitIndex : m.mlog[k] = log[i][k]  BY <2>2
  <2>14. m.mcommitIndex <= Len(m.mlog)  BY <2>2, <2>5, <2>10, <2>3, SMT
  <2>15. currentTerm[i] \in Int  BY <2>3
  <2> QED BY <2>11, <2>2, <2>5, <2>12, <2>13, <2>14, <2>15, CertXfer
<1> QED BY <1>1, <1>2

THEOREM LHBStep ==
  ASSUME R14, AB5, HP, LHB, L8, L8', LMAg', TNext
  PROVE  LHB'
<1>0. SM1 /\ SM2 /\ SM3  BY DEF LHB
<1>1. SM1'
  <2> SUFFICES ASSUME NEW i \in Server PROVE commitIndex'[i] <= Len(log'[i])  BY DEF SM1
  <2> QED BY <1>0, LHBi
<1>2. SM2'
  <2> SUFFICES ASSUME NEW i \in Server, commitIndex'[i] > 0 PROVE Cert(log[i], commitIndex[i], dt(i))'  BY DEF SM2
  <2> QED BY <1>0, LHBi
<1>3. SM3'  BY <1>0, SM3Step
<1> QED BY <1>1, <1>2, <1>3 DEF LHB

=============================================================================
