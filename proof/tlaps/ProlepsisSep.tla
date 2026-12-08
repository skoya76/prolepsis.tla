------------------------------ MODULE ProlepsisSep ------------------------------
(***************************************************************************)
(* State Machine Safety with separate times (main.tex, final theorem):     *)
(* if server i has, at some time, an entry e1 at a position x <= its       *)
(* commitIndex and server j has, at some (other) time, an entry e2 at x    *)
(* <= its commitIndex, then e1 = e2.                                       *)
(***************************************************************************)
EXTENDS ProlepsisFinal

Com(i, x, e) == x \in Nat /\ x >= 1 /\ x <= commitIndex[i] /\ x <= Len(log[i]) /\ log[i][x] = e
Wit(x, e) == \E x1 \in Nat, t1 \in Nat, P1 \in AL :
               IC(x1, t1) /\ Has(P1, x1, t1) /\ x \in 1..x1 /\ P1[x] = e

THEOREM HAll == TSpec /\ [](L8) => [](R14 /\ AB5 /\ HP /\ LHB /\ L8 /\ LMAg)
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
<1> QED BY <1>1, <1>2, <1>3, <1>4, PTL DEF TSpec

LEMMA ComWit ==
  ASSUME R14, AB5, HP, LHB, NEW i \in Server, NEW x, NEW e, Com(i, x, e)
  PROVE  Wit(x, e)
<1>1. commitIndex[i] \in Nat  BY DEF HP, T1
<1>2. commitIndex[i] > 0  BY <1>1, SMT DEF Com
<1>3. PICK x1 \in Nat, t1 \in Nat, P1 \in AL : IC(x1, t1) /\ Has(P1, x1, t1) /\ commitIndex[i] <= x1 /\ CP(log[i], commitIndex[i], P1)
  BY <1>2 DEF LHB, SM2, Cert
<1>4. x \in 1..x1 /\ x \in 1..commitIndex[i]  BY <1>1, <1>3 DEF Com
<1>5. P1[x] = log[i][x]  BY <1>3, <1>4 DEF CP
<1> QED BY <1>3, <1>4, <1>5 DEF Wit, Com

LEMMA WitStable ==
  ASSUME R14, AB5, TNext, NEW x, NEW e, Wit(x, e)
  PROVE  Wit(x, e)'
<1>1. PICK x1 \in Nat, t1 \in Nat, P1 \in AL : IC(x1, t1) /\ Has(P1, x1, t1) /\ x \in 1..x1 /\ P1[x] = e  BY DEF Wit
<1>2. IC(x1, t1)'  BY <1>1, ICMono
<1>3. P1 \in AL'  BY <1>1, StepMono
<1> QED BY <1>1, <1>2, <1>3 DEF Wit, Has

LEMMA WitEq ==
  ASSUME R14, L8, HP, NEW x, NEW e1, NEW e2, Wit(x, e1), Wit(x, e2)
  PROVE  e1 = e2
<1>1. PICK x1 \in Nat, t1 \in Nat, P1 \in AL : IC(x1, t1) /\ Has(P1, x1, t1) /\ x \in 1..x1 /\ P1[x] = e1  BY DEF Wit
<1>2. PICK x2 \in Nat, t2 \in Nat, P2 \in AL : IC(x2, t2) /\ Has(P2, x2, t2) /\ x \in 1..x2 /\ P2[x] = e2  BY DEF Wit
<1>3. x \in Nat /\ x >= 1  BY <1>1, SMT
<1> QED BY <1>1, <1>2, <1>3, CompIC DEF HP

THEOREM SMSSeparateTimes ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW x, NEW e1, NEW e2
  PROVE  USpec => ((<>Com(i, x, e1) /\ <>Com(j, x, e2)) => e1 = e2)
<1>1. USpec => TSpec /\ [](L8)  BY UImpliesT, FactL8
<1>2. TSpec /\ [](L8) => [](R14 /\ AB5 /\ HP /\ LHB /\ L8 /\ LMAg)  BY HAll
<1>3. (R14 /\ AB5 /\ HP /\ LHB) => (Com(i, x, e1) => Wit(x, e1))  BY ComWit
<1>4. (R14 /\ AB5 /\ HP /\ LHB) => (Com(j, x, e2) => Wit(x, e2))  BY ComWit
<1>5. \A y, f : R14 /\ AB5 /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> /\ Wit(y, f) => Wit(y, f)'
  <2> SUFFICES ASSUME NEW y, NEW f, R14, AB5, [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>, Wit(y, f)
               PROVE  Wit(y, f)'  OBVIOUS
  <2>1. CASE TNext  BY <2>1, WitStable
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
    <3>1. UNCHANGED <<elections, hm, hl, hb, stageEntries, allLogs, log, state, currentTerm, messages>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars, stageVars
    <3> QED BY <3>1 DEF Wit, IC, ICa, ICb, Has, AL
  <2> QED BY <2>1, <2>2
<1>5a. R14 /\ AB5 /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> /\ Wit(x, e1) => Wit(x, e1)'  BY <1>5
<1>5b. R14 /\ AB5 /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> /\ Wit(x, e2) => Wit(x, e2)'  BY <1>5
<1>6. R14 /\ L8 /\ HP => ~(e1 # e2 /\ Wit(x, e1) /\ Wit(x, e2))  BY WitEq
<1>7. TSpec => [][TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>  BY PTL DEF TSpec
<1>8. TSpec /\ [](L8) => [](R14 /\ AB5 /\ HP /\ LHB /\ L8 /\ LMAg)  BY HAll
<1>9. USpec => TSpec /\ [](L8)  BY UImpliesT, FactL8
<1> SUFFICES ASSUME USpec PROVE (<>Com(i, x, e1) /\ <>Com(j, x, e2)) => e1 = e2  OBVIOUS
<1>10. [](R14 /\ AB5 /\ HP /\ LHB /\ L8 /\ LMAg)  BY <1>8, <1>9
<1>11. [][TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>  BY <1>7, <1>9
<1>12. [](Com(i, x, e1) => Wit(x, e1))  BY <1>10, <1>3, PTL
<1>13. [](Com(j, x, e2) => Wit(x, e2))  BY <1>10, <1>4, PTL
<1>14. Wit(x, e1) => [](Wit(x, e1))  BY <1>10, <1>11, <1>5a, PTL
<1>15. Wit(x, e2) => [](Wit(x, e2))  BY <1>10, <1>11, <1>5b, PTL
<1> SUFFICES ASSUME e1 # e2 PROVE ~(<>Com(i, x, e1) /\ <>Com(j, x, e2))  OBVIOUS
<1>17. <>Com(i, x, e1) => <>Wit(x, e1)  BY <1>12, PTL
<1>18. <>Com(j, x, e2) => <>Wit(x, e2)  BY <1>13, PTL
<1>6a. [](e1 # e2)  BY PTL
<1>16a. [](~(Wit(x, e1) /\ Wit(x, e2)))  BY <1>10, <1>6, <1>6a, PTL
<1>14a. [](Wit(x, e1) => [](Wit(x, e1)))  BY <1>10, <1>11, <1>5a, PTL
<1>15a. [](Wit(x, e2) => [](Wit(x, e2)))  BY <1>10, <1>11, <1>5b, PTL
<1>19. <>Wit(x, e1) /\ <>Wit(x, e2) => <>(Wit(x, e1) /\ Wit(x, e2))  BY <1>14a, <1>15a, PTL
<1> QED BY <1>17, <1>18, <1>19, <1>16a, PTL


\* (a restatement for use in the refinement: USpec and UVars written as expressions)
THEOREM FinalSMSx == (UInit /\ [][UNext]_<<<<messages, allLogs, <<currentTerm, state, votedFor>>, <<votesResponded, votesGranted, voterLog, voterStageEntries>>, <<nextIndex, matchIndex, elections>>, <<log, commitIndex>>, <<stageEntries, stageMatchSeq>>>>, vh, hb, hl, hm, htl, hc, hv, hacc, hz, hk>>) => [](SMS)
BY FinalSMS DEF USpec, UVars, vars, serverVars, candidateVars, leaderVars, logVars, stageVars

THEOREM SMSSeparateTimesX ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW x, NEW e1, NEW e2
  PROVE  (UInit /\ [][UNext]_<<<<messages, allLogs, <<currentTerm, state, votedFor>>, <<votesResponded, votesGranted, voterLog, voterStageEntries>>, <<nextIndex, matchIndex, elections>>, <<log, commitIndex>>, <<stageEntries, stageMatchSeq>>>>, vh, hb, hl, hm, htl, hc, hv, hacc, hz, hk>>) => ((<>Com(i, x, e1) /\ <>Com(j, x, e2)) => e1 = e2)
BY SMSSeparateTimes DEF USpec, UVars, vars, serverVars, candidateVars, leaderVars, logVars, stageVars

=============================================================================
