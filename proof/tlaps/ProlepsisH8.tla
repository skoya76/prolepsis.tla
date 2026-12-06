------------------------------ MODULE ProlepsisH8 ------------------------------
(***************************************************************************)
(* Lemma H part 8: State Machine Safety from the black box L8.             *)
(***************************************************************************)
EXTENDS ProlepsisH7

THEOREM LHBInit == TInit => LHB
<1> SUFFICES ASSUME TInit PROVE LHB  OBVIOUS
<1>1. DOMAIN messages = {} /\ commitIndex = [i \in Server |-> 0] /\ log = [i \in Server |-> << >>]
  BY DEF TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars, InitLogVars
<1> QED BY <1>1 DEF LHB, SM1, SM2, SM3

THEOREM SMSFromLHB ==
  ASSUME R14, AB5, HP, L8, LHB
  PROVE  SMS
<1> SUFFICES ASSUME NEW i \in Server, NEW j \in Server, NEW x \in Nat, x >= 1, x <= commitIndex[i], x <= commitIndex[j]
             PROVE  x <= Len(log[i]) /\ x <= Len(log[j]) /\ log[i][x] = log[j][x]
  BY DEF SMS
<1>4. commitIndex[i] \in Nat /\ commitIndex[j] \in Nat  BY DEF HP, T1
<1>1. commitIndex[i] > 0 /\ commitIndex[j] > 0  BY <1>4, SMT
<1>2. PICK x1 \in Nat, t1 \in Nat, P1 \in AL : IC(x1, t1) /\ Has(P1, x1, t1) /\ commitIndex[i] <= x1 /\ CP(log[i], commitIndex[i], P1)
  BY <1>1 DEF LHB, SM2, Cert
<1>3. PICK x2 \in Nat, t2 \in Nat, P2 \in AL : IC(x2, t2) /\ Has(P2, x2, t2) /\ commitIndex[j] <= x2 /\ CP(log[j], commitIndex[j], P2)
  BY <1>1 DEF LHB, SM2, Cert
<1>5. P1[x] = P2[x]  BY <1>2, <1>3, <1>4, CompIC DEF HP
<1>6. log[i][x] = P1[x] /\ log[j][x] = P2[x] /\ x <= Len(log[i]) /\ x <= Len(log[j])
  <2>1. x \in 1..commitIndex[i] /\ x \in 1..commitIndex[j]  BY <1>4
  <2>2. log[i][x] = P1[x] /\ log[j][x] = P2[x]  BY <2>1, <1>2, <1>3 DEF CP
  <2>3. commitIndex[i] <= Len(log[i]) /\ commitIndex[j] <= Len(log[j])  BY <1>2, <1>3 DEF CP
  <2>3a. x <= commitIndex[i] /\ x <= commitIndex[j]  OBVIOUS
  <2>3b. Len(log[i]) \in Nat /\ Len(log[j]) \in Nat  BY TypedLen DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I1
  <2>4. x <= Len(log[i]) /\ x <= Len(log[j])  BY <2>3, <2>3a, <2>3b, <1>4, SMT
  <2> QED BY <2>2, <2>4
<1> QED BY <1>5, <1>6

THEOREM HCond == TSpec /\ [](L8) => [](SMS)
<1>1. TSpec => [](R14 /\ AB5 /\ HP)  BY FactHP
<1>2. [](R14) => [](LMAg)  BY LMAgFact, PTL
<1>3. TInit => LHB  BY LHBInit
<1>4. R14 /\ AB5 /\ HP /\ L8 /\ LMAg /\ LHB /\ (L8 /\ LMAg)' /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> => LHB'
  <2> SUFFICES ASSUME R14, AB5, HP, L8, LMAg, LHB, L8', LMAg', [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
               PROVE  LHB'  OBVIOUS
  <2>1. CASE TNext  BY <2>1, LHBStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
    <3>1. UNCHANGED <<messages, state, currentTerm, log, commitIndex, elections, hm, hl, hb, stageEntries, allLogs>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars, stageVars
    <3> QED BY <3>1 DEF LHB, SM1, SM2, SM3, Cert, CP, IC, ICa, ICb, Has, AL, dt
  <2> QED BY <2>1, <2>2
<1>5. R14 /\ AB5 /\ HP /\ L8 /\ LHB => SMS  BY SMSFromLHB
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF TSpec
=============================================================================
