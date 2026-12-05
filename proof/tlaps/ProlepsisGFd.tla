------------------------------ MODULE ProlepsisGFd ------------------------------
(* Fact 7 for all logs ever: every log of AL has non-decreasing terms. *)
EXTENDS ProlepsisGF

THEOREM GFdStep ==
  ASSUME R16, GFD, UNext
  PROVE  GFD'
<1>P. PNext  BY DEF UNext, TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB /\ MB  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, MB
<1>1. MB'  BY <1>P, <1>0, MStep
<1>2. allLogs' = allLogs \cup {log[i] : i \in Server}  BY <1>P DEF PNext, Next
<1> SUFFICES ASSUME NEW l \in AL' PROVE Mono(l)  BY DEF GFD
<1>3. CASE l \in {log'[i] : i \in Server}  BY <1>3, <1>1 DEF MB, M1
<1>4. CASE l \in allLogs'
  <2>1. l \in allLogs \/ l \in {log[i] : i \in Server}  BY <1>4, <1>2
  <2>2. CASE l \in allLogs  BY <2>2 DEF GFD, AL
  <2>3. CASE l \in {log[i] : i \in Server}  BY <2>3, <1>0 DEF MB, M1
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>3, <1>4 DEF AL

THEOREM FactGFd == USpec => [](R16 /\ GFD)
<1>1. USpec => [](R16)  BY FactHK DEF R16
<1>2. UInit => GFD
  <2> SUFFICES ASSUME UInit PROVE GFD  OBVIOUS
  <2>1. allLogs = {} /\ log = [i \in Server |-> << >>]
    BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars, InitLogVars
  <2> QED BY <2>1 DEF GFD, AL, Mono
<1>3. R16 /\ GFD /\ [UNext]_UVars => GFD'
  <2> SUFFICES ASSUME R16, GFD, [UNext]_UVars PROVE GFD'  OBVIOUS
  <2>1. CASE UNext  BY <2>1, GFdStep
  <2>2. CASE UNCHANGED UVars
    <3>1. UNCHANGED <<allLogs, log>>  BY <2>2 DEF UVars, vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF GFD, AL
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF USpec, UVars

=============================================================================
