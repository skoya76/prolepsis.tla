------------------------------ MODULE ProlepsisHL ------------------------------
(***************************************************************************)
(* History variable hl = {<<term, log>> of a Leader at every step}: the    *)
(* logs F_u(tau) of main.tex's Log Matching proof, as a set that is a      *)
(* chain for Pre.                                                          *)
(***************************************************************************)
EXTENDS ProlepsisCanon

VARIABLE hl

RInit == QInit /\ hl = {}
RNext == QNext /\ hl' = hl \cup {<<currentTerm'[i], log'[i]>> : i \in {k \in Server : state'[k] = Leader}}
RSpec == RInit /\ [][RNext]_<<vars, vh, hb, hl>>

THEOREM RImpliesQ == RSpec => QSpec
<1>1. RInit => QInit  BY DEF RInit
<1>2. [RNext]_<<vars, vh, hb, hl>> => [QNext]_<<vars, vh, hb>>  BY DEF RNext
<1> QED BY <1>1, <1>2, PTL DEF RSpec, QSpec

L1 == \A a \in hl : a[1] \in Nat /\ Typed(a[2])
L2 == \A i \in Server : state[i] = Leader =>
        /\ <<currentTerm[i], log[i]>> \in hl
        /\ \A a \in hl : a[1] = currentTerm[i] => Pre(a[2], log[i])
L3 == \A a, b \in hl : a[1] = b[1] => Pre(a[2], b[2]) \/ Pre(b[2], a[2])
L5 == \A a \in hl : \E e \in elections : e.eterm = a[1] /\ Pre(e.elog, a[2])
HLB == L1 /\ L2 /\ L3 /\ L5

THEOREM HLInit == RInit => HLB
<1> SUFFICES ASSUME RInit PROVE HLB  OBVIOUS
<1>1. hl = {} /\ state = [i \in Server |-> Follower]
  BY DEF RInit, QInit, PInit, Init, InitServerVars
<1> QED BY <1>1, StateAssm DEF HLB, L1, L2, L3, L5

LEMMA ElecMono ==
  ASSUME TypeOK, IT, PNext
  PROVE  elections \subseteq elections'
<1>1. elections' = elections \/ \E i \in Server : BecomeLeader(i)  BY StartCase
<1>2. CASE elections' = elections  BY <1>2
<1>3. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>3
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF StartLeadership
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF StartLeadership
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1> QED BY <1>1, <1>2, <1>3

THEOREM HLStep ==
  ASSUME B7, HLB, RNext
  PROVE  HLB'
<1>P. PNext  BY DEF RNext, QNext
<1>0. TypeOK' /\ Inv'  BY <1>P, StepInv DEF B7
<1>0a. IT'  BY <1>P, ITStep DEF B7
<1>0b. LInv'  BY <1>P, LStepInv DEF B7
<1>0c. StepL  BY <1>P, LeaderAppendOnlyStep DEF B7
<1>0d. \A a : a \in hl' <=> (a \in hl \/ \E k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>)
  BY DEF RNext
<1>0e. \A i \in Server : state'[i] = Leader => \E e \in elections' : e.eleader = i /\ e.eterm = currentTerm'[i] /\ Pre(e.elog, log'[i])
  BY <1>0b DEF LInv, LInv1
<1>0f. \A i \in Server : Typed(log[i]) /\ Typed(log'[i])  BY <1>0a DEF IT, ITb, I1, B7
<1>0g. \A e1, e2 \in elections' : e1.eterm = e2.eterm => e1 = e2  BY <1>0b DEF LInv, LInv3
<1>0h. elections \subseteq elections'  BY <1>P, ElecMono DEF B7
<1>0i. \A k \in Server : currentTerm'[k] \in Nat  BY <1>0 DEF TypeOK
\* two Leaders of the same term in the new state are the same server
<1>0j. \A i, k \in Server : state'[i] = Leader /\ state'[k] = Leader /\ currentTerm'[i] = currentTerm'[k] => i = k
  <2> SUFFICES ASSUME NEW i \in Server, NEW k \in Server, state'[i] = Leader, state'[k] = Leader,
                      currentTerm'[i] = currentTerm'[k]
               PROVE  i = k  OBVIOUS
  <2>1. PICK e1 \in elections' : e1.eleader = i /\ e1.eterm = currentTerm'[i]  BY <1>0e
  <2>2. PICK e2 \in elections' : e2.eleader = k /\ e2.eterm = currentTerm'[k]  BY <1>0e
  <2> QED BY <2>1, <2>2, <1>0g
\* a Leader i of the new state: either it continued, or it just won an election (and no old record of its term exists)
<1>0k. \A i \in Server : state'[i] = Leader => state[i] = Leader \/ (\A e \in elections : e.eterm # currentTerm'[i])
  <2> SUFFICES ASSUME NEW i \in Server, state'[i] = Leader, state[i] # Leader, NEW e \in elections, e.eterm = currentTerm'[i]
               PROVE  FALSE  OBVIOUS
  <2>1. state[i] \in {Candidate, Proleptor} /\ currentTerm'[i] = currentTerm[i]
    BY <1>0c, StateAssm DEF StepL
  <2>2. PICK e2 \in elections' : e2.eleader = i /\ e2.eterm = currentTerm'[i]  BY <1>0e
  <2>3. e = e2  BY <1>0h, <1>0g, <2>2
  <2>4. e.eleader = i  BY <2>2, <2>3
  <2>5. e.eterm < currentTerm[i] /\ state[i] \notin {Candidate, Proleptor}  BY <2>1, <2>4 DEF B7, LInv, LInv2
  <2> QED BY <2>1, <2>5, StateAssm
<1>1. L1'
  <2> SUFFICES ASSUME NEW a \in hl' PROVE a[1] \in Nat /\ Typed(a[2])  BY DEF L1
  <2>1. CASE a \in hl  BY <2>1 DEF HLB, L1
  <2>2. CASE a \notin hl
    <3>1. PICK k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3> QED BY <3>1, <1>0f, <1>0i
  <2> QED BY <2>1, <2>2
<1>2. L5'
  <2> SUFFICES ASSUME NEW a \in hl' PROVE \E e \in elections' : e.eterm = a[1] /\ Pre(e.elog, a[2])  BY DEF L5
  <2>1. CASE a \in hl
    <3>1. PICK e \in elections : e.eterm = a[1] /\ Pre(e.elog, a[2])  BY <2>1 DEF HLB, L5
    <3> QED BY <3>1, <1>0h
  <2>2. CASE a \notin hl
    <3>1. PICK k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3> QED BY <3>1, <1>0e
  <2> QED BY <2>1, <2>2
<1>3. L2'
  <2> SUFFICES ASSUME NEW i \in Server, state'[i] = Leader
               PROVE  /\ <<currentTerm'[i], log'[i]>> \in hl'
                      /\ \A a \in hl' : a[1] = currentTerm'[i] => Pre(a[2], log'[i])
    BY DEF L2
  <2>1. <<currentTerm'[i], log'[i]>> \in hl'  BY <1>0d
  <2>2. \A a \in hl' : a[1] = currentTerm'[i] => Pre(a[2], log'[i])
    <3> SUFFICES ASSUME NEW a \in hl', a[1] = currentTerm'[i] PROVE Pre(a[2], log'[i])  OBVIOUS
    <3>1. CASE a \notin hl
      <4>1. PICK k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>  BY <3>1, <1>0d
      <4>2. k = i  BY <4>1, <1>0j
      <4> QED BY <4>1, <4>2, <1>0f, PreRefl
    <3>2. CASE a \in hl
      <4>1. a[1] \in Nat /\ Typed(a[2])  BY <3>2 DEF HLB, L1
      <4>2. state[i] = Leader
        <5> SUFFICES ASSUME state[i] # Leader PROVE FALSE  OBVIOUS
        <5>1. \A e \in elections : e.eterm # currentTerm'[i]  BY <1>0k
        <5>2. PICK e \in elections : e.eterm = a[1]  BY <3>2 DEF HLB, L5
        <5> QED BY <5>1, <5>2
      <4>3. currentTerm'[i] = currentTerm[i] /\ Pre(log[i], log'[i])
        BY <4>2, <1>0c, StateAssm DEF StepL
      <4>4. Pre(a[2], log[i])  BY <4>2, <4>3, <3>2 DEF HLB, L2
      <4> QED BY <4>1, <4>4, <4>3, <1>0f, PreTrans
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1>4. L3'
  <2> SUFFICES ASSUME NEW a \in hl', NEW b \in hl', a[1] = b[1]
               PROVE  Pre(a[2], b[2]) \/ Pre(b[2], a[2])
    BY DEF L3
  <2>1. CASE a \in hl /\ b \in hl  BY <2>1 DEF HLB, L3
  <2>2. CASE a \notin hl /\ b \notin hl
    <3>1. PICK k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3>2. PICK k2 \in Server : state'[k2] = Leader /\ b = <<currentTerm'[k2], log'[k2]>>  BY <2>2, <1>0d
    <3>3. k = k2  BY <3>1, <3>2, <1>0j
    <3> QED BY <3>1, <3>2, <3>3, <1>0f, PreRefl
  <2>3. CASE a \notin hl /\ b \in hl
    <3>1. PICK k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>  BY <2>3, <1>0d
    <3>2. state[k] = Leader
      <4> SUFFICES ASSUME state[k] # Leader PROVE FALSE  OBVIOUS
      <4>1. \A e \in elections : e.eterm # currentTerm'[k]  BY <3>1, <1>0k
      <4>2. PICK e \in elections : e.eterm = b[1]  BY <2>3 DEF HLB, L5
      <4> QED BY <4>1, <4>2, <3>1
    <3>3. currentTerm'[k] = currentTerm[k] /\ Pre(log[k], log'[k])  BY <3>2, <3>1, <1>0c, StateAssm DEF StepL
    <3>4. Pre(b[2], log[k])  BY <3>2, <3>3, <3>1, <2>3 DEF HLB, L2
    <3>5. b[1] \in Nat /\ Typed(b[2])  BY <2>3 DEF HLB, L1
    <3> QED BY <3>1, <3>3, <3>4, <3>5, <1>0f, PreTrans
  <2>4. CASE a \in hl /\ b \notin hl
    <3>1. PICK k \in Server : state'[k] = Leader /\ b = <<currentTerm'[k], log'[k]>>  BY <2>4, <1>0d
    <3>2. state[k] = Leader
      <4> SUFFICES ASSUME state[k] # Leader PROVE FALSE  OBVIOUS
      <4>1. \A e \in elections : e.eterm # currentTerm'[k]  BY <3>1, <1>0k
      <4>2. PICK e \in elections : e.eterm = a[1]  BY <2>4 DEF HLB, L5
      <4> QED BY <4>1, <4>2, <3>1, <2>4
    <3>3. currentTerm'[k] = currentTerm[k] /\ Pre(log[k], log'[k])  BY <3>2, <3>1, <1>0c, StateAssm DEF StepL
    <3>4. Pre(a[2], log[k])  BY <3>2, <3>3, <3>1, <2>4 DEF HLB, L2
    <3>5. a[1] \in Nat /\ Typed(a[2])  BY <2>4 DEF HLB, L1
    <3> QED BY <3>1, <3>3, <3>4, <3>5, <1>0f, PreTrans
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF HLB

THEOREM FactHL == RSpec => [](B7 /\ HB /\ CB /\ HLB)
<1>1. RSpec => [](B7 /\ HB /\ CB)  BY RImpliesQ, FactCanonC
<1>2. RInit => HLB  BY HLInit
<1>3. B7 /\ HLB /\ [RNext]_<<vars, vh, hb, hl>> => HLB'
  <2> SUFFICES ASSUME B7, HLB, [RNext]_<<vars, vh, hb, hl>> PROVE HLB'  OBVIOUS
  <2>1. CASE RNext  BY <2>1, HLStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl>>
    <3>1. UNCHANGED <<state, currentTerm, log, elections, hl>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars
    <3> QED BY <3>1 DEF HLB, L1, L2, L3, L5
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF RSpec

=============================================================================
