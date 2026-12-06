------------------------------ MODULE SLBridge ------------------------------
(***************************************************************************)
(* 橋渡し: 履歴変数つきの新仕様 NUSpec が、写像を通して旧仕様の履歴変数つき  *)
(* 仕様 O!USpec の振る舞いになること、したがって旧チェーンの最終定理 (State *)
(* Machine Safety) が新仕様で成り立つこと。                                  *)
(***************************************************************************)
EXTENDS SLSim5

\* 履歴変数の初期条件と更新式 (旧チェーンの RInit..UInit, RNext..UNext の履歴の部分そのまま)
HInit == /\ vh = {} /\ hb = {} /\ hl = {}
         /\ hm = DOMAIN MB /\ htl = {<<k, currentTerm[k], log[k]>> : k \in Server}
         /\ hc = {} /\ hv = {} /\ hacc = {} /\ hz = {}
         /\ hk = {<<k, currentTerm[k], log[k], htl, elections>> : k \in Server}

HNext == /\ vh' = vh \cup {<<j, currentTerm'[j], votedFor'[j]>> : j \in {k \in Server : votedFor'[k] # Nil}}
         /\ hb' = hb \cup {<<k, currentTerm'[k], log'[k]>> : k \in O!NewProl}
         /\ hl' = hl \cup {<<currentTerm'[i], log'[i]>> : i \in {k \in Server : state'[k] = Leader}}
         /\ hm' = hm \cup DOMAIN MB'
         /\ htl' = htl \cup {<<k, currentTerm'[k], log'[k]>> : k \in Server}
         /\ hc' = hc \cup {<<k, currentTerm'[k], log'[k]>> : k \in O!NewCand}
         /\ hv' = hv \cup {<<r, log[r.msource]>> : r \in O!NewGrants}
         /\ hacc' = hacc \cup {<<a[1], a[2], log[a[1]]>> : a \in O!NewAcc}
         /\ hz' = hz \cup {<<c, currentTerm[c], VSE[c]>> : c \in O!NewZ}
         /\ hk' = hk \cup {<<k, currentTerm'[k], log'[k], htl', elections'>> : k \in Server}

NUInit == Init /\ HInit
NUNext == Next /\ HNext
NUVars == <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz, hk>>
NUSpec == NUInit /\ [][NUNext]_NUVars

LEMMA NUImpliesP == NUSpec => PSpec
<1>1. NUInit => PInit  BY DEF NUInit, HInit, PInit
<1>2. [NUNext]_NUVars => [PNext]_<<vars, vh>>  BY DEF NUNext, HNext, PNext, NUVars
<1> QED BY <1>1, <1>2, PTL DEF NUSpec, PSpec

LEMMA InitSim ==
  ASSUME Init
  PROVE  O!Init
<1>1. stageLog = [i \in Server |-> [u \in Nat |-> EmptyStage]]
      /\ voterStageLog = [i \in Server |-> [j \in Server |-> [u \in Nat |-> EmptyStage]]]
      /\ messages = [m \in {} |-> 0]
  BY DEF Init, InitStageVars, InitCandidateVars, Term
<1>2. SE = [i \in Server |-> {}]  BY <1>1, ViewEmpty DEF SE
<1>3. VSE = [i \in Server |-> [j \in Server |-> {}]]  BY <1>1, ViewEmpty DEF VSE
<1>4. MB = [m \in {} |-> 0]  BY <1>1 DEF MB, MapBag
<1> QED BY <1>2, <1>3, <1>4 DEF O!Init, Init, O!InitHistoryVars, InitHistoryVars, O!InitServerVars, InitServerVars, O!InitCandidateVars, InitCandidateVars, O!InitLeaderVars, InitLeaderVars, O!InitLogVars, InitLogVars, O!InitStageVars, InitStageVars

LEMMA StepSim ==
  ASSUME TypeOK, ITN, EX, NUNext
  PROVE  O!Next /\ HNext
BY SimNext DEF NUNext

LEMMA UnchSim ==
  ASSUME UNCHANGED NUVars
  PROVE  UNCHANGED O!UVars
<1>1. UNCHANGED <<messages, stageLog, voterStageLog>>  BY DEF NUVars, vars, stageVars, candidateVars
<1>2. SE' = SE /\ VSE' = VSE /\ MB' = MB  BY <1>1, SEUnch, VSEUnch, MBUnch
<1> QED BY <1>2 DEF NUVars, O!UVars, O!vars, vars, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

THEOREM NUInv == NUSpec => [](TypeOK /\ Inv /\ ITNa /\ EX)
BY NUImpliesP, EXThm, PTL

THEOREM NURefines == NUSpec => (O!UInit /\ [][O!UNext]_O!UVars)
<1>1. NUSpec => [](TypeOK /\ Inv /\ ITNa /\ EX)  BY NUInv
<1>2. NUInit => O!UInit  BY InitSim DEF NUInit, HInit, O!UInit, O!TInit, O!SInit, O!RInit, O!QInit, O!PInit
<1>3. TypeOK /\ Inv /\ ITNa /\ EX /\ [NUNext]_NUVars => [O!UNext]_O!UVars
  <2> SUFFICES ASSUME TypeOK, Inv, ITNa, EX, [NUNext]_NUVars PROVE [O!UNext]_O!UVars  OBVIOUS
  <2>1. CASE NUNext
    <3>1. O!Next /\ HNext  BY <2>1, StepSim DEF ITNa
    <3> QED BY <3>1 DEF HNext, O!UNext, O!TNext, O!SNext, O!RNext, O!QNext, O!PNext
  <2>2. CASE UNCHANGED NUVars  BY <2>2, UnchSim
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF NUSpec, NUInit

Com(i, x, e) == x \in Nat /\ x >= 1 /\ x <= commitIndex[i] /\ x <= Len(log[i]) /\ log[i][x] = e

LEMMA ComEq == ASSUME NEW i, NEW x, NEW e PROVE O!Com(i, x, e) = Com(i, x, e)
BY DEF O!Com, Com

\* 旧チェーンの ASSUME (ServerAssm, NilAssm, MsgTypeAssm, StateAssm, MsgDistinct) を、新チェーンの同じ仮定から示す。
\* (O!IsFiniteSet は INSTANCE で別の記号になるが、定義は同じ。)
LEMMA OAssms == O!ServerAssm /\ O!NilAssm /\ O!MsgTypeAssm /\ O!StateAssm /\ O!MsgDistinct
<1>1. \A S : O!IsFiniteSet(S) <=> IsFiniteSet(S)  BY DEF O!IsFiniteSet, IsFiniteSet
<1>2. O!ServerAssm  BY <1>1, ServerAssm DEF O!ServerAssm
<1> QED BY <1>2, NilAssm, MsgTypeAssm, StateAssm, MsgDistinct DEF O!NilAssm, O!MsgTypeAssm, O!StateAssm, O!MsgDistinct

LEMMA NURefinesX == NUSpec => (O!UInit /\ [][O!UNext]_<<<<MB, allLogs, <<currentTerm, state, votedFor>>, <<votesResponded, votesGranted, voterLog, VSE>>, <<nextIndex, matchIndex, elections>>, <<log, commitIndex>>, <<SE, stageMatchSeq>>>>, vh, hb, hl, hm, htl, hc, hv, hacc, hz, hk>>)
<1>1. NUSpec => (O!UInit /\ [][O!UNext]_O!UVars)  BY NURefines
<1> QED BY <1>1 DEF O!UVars, O!vars, O!serverVars, O!candidateVars, O!leaderVars, O!logVars, O!stageVars

THEOREM FinalSMSNew == NUSpec => [](O!SMS)
<1>1. (O!UInit /\ [][O!UNext]_<<<<MB, allLogs, <<currentTerm, state, votedFor>>, <<votesResponded, votesGranted, voterLog, VSE>>, <<nextIndex, matchIndex, elections>>, <<log, commitIndex>>, <<SE, stageMatchSeq>>>>, vh, hb, hl, hm, htl, hc, hv, hacc, hz, hk>>) => [](O!SMS)  BY O!FinalSMSx, OAssms, OAssms
<1> QED BY <1>1, NURefinesX, PTL

THEOREM SMSSeparateTimesNew ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW x, NEW e1, NEW e2
  PROVE  NUSpec => ((<>Com(i, x, e1) /\ <>Com(j, x, e2)) => e1 = e2)
<1>1. (O!UInit /\ [][O!UNext]_<<<<MB, allLogs, <<currentTerm, state, votedFor>>, <<votesResponded, votesGranted, voterLog, VSE>>, <<nextIndex, matchIndex, elections>>, <<log, commitIndex>>, <<SE, stageMatchSeq>>>>, vh, hb, hl, hm, htl, hc, hv, hacc, hz, hk>>) => ((<>O!Com(i, x, e1) /\ <>O!Com(j, x, e2)) => e1 = e2)
  BY O!SMSSeparateTimesX, OAssms
<1>2. \A a, b, c : O!Com(a, b, c) = Com(a, b, c)  BY ComEq
<1> QED BY <1>1, NURefinesX, PTL DEF O!Com, Com
=============================================================================
