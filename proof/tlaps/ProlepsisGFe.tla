------------------------------ MODULE ProlepsisGFe ------------------------------
EXTENDS ProlepsisGF

THEOREM GFeStep ==
  ASSUME R16, GFE, UNext
  PROVE  GFE'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT /\ HCB /\ HB  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>1. hc \subseteq hc' /\ hb \subseteq hb'  BY <1>T DEF TNext, SNext, RNext, QNext, NewCand, NewProl
<1>2. elections \subseteq elections'  BY <1>P, <1>0, ElecMono
<1> SUFFICES ASSUME NEW e \in elections' PROVE (\E a \in hc' : a[1] = e.eleader /\ a[2] = e.eterm) \/ (\E b \in hb' : b[1] = e.eleader /\ b[2] = e.eterm)
  BY DEF GFE
<1>3. CASE e \in elections  BY <1>3, <1>1 DEF GFE
<1>4. CASE e \notin elections
  <2>1. elections' = elections \/ \E i \in Server : BecomeLeader(i)  BY <1>P, <1>0, StartCase
  <2>2. PICK i \in Server : BecomeLeader(i)  BY <1>4, <2>1
  <2>3. state[i] \in {Candidate, Proleptor} /\ (\E xlog : StartLeadership(i, xlog))
    BY <2>2 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
  <2>4. PICK xlog : StartLeadership(i, xlog)  BY <2>3
  <2>5. elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
    BY <2>4 DEF StartLeadership
  <2>6. e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]  BY <2>5, <1>4
  <2>7. CASE state[i] = Candidate
    <3>1. <<i, currentTerm[i], log[i]>> \in hc  BY <2>7, <1>0 DEF HCB, HC1
    <3> QED BY <3>1, <2>6, <1>1
  <2>8. CASE state[i] = Proleptor
    <3>1. <<i, currentTerm[i], log[i]>> \in hb  BY <2>8, <1>0 DEF HB, H2
    <3> QED BY <3>1, <2>6, <1>1
  <2> QED BY <2>3, <2>7, <2>8
<1> QED BY <1>3, <1>4

THEOREM FactGFe == USpec => [](R16 /\ GFE)
<1>1. USpec => [](R16)  BY FactHK DEF R16
<1>2. UInit => GFE  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars, GFE
<1>3. R16 /\ GFE /\ [UNext]_UVars => GFE'
  <2> SUFFICES ASSUME R16, GFE, [UNext]_UVars PROVE GFE'  OBVIOUS
  <2>1. CASE UNext  BY <2>1, GFeStep
  <2>2. CASE UNCHANGED UVars
    <3>1. UNCHANGED <<elections, hc, hb>>  BY <2>2 DEF UVars, vars, leaderVars
    <3> QED BY <3>1 DEF GFE
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF USpec, UVars

=============================================================================
