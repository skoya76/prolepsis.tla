------------------------------ MODULE ProlepsisL10 ------------------------------
(***************************************************************************)
(* Lemma 8 (Leader Completeness) as a state-level theorem under R17.      *)
(***************************************************************************)
EXTENDS ProlepsisL9

LEMMA ICPos ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, IC(x, t)
  PROVE  x >= 1
<1>1. CASE ICa(x, t)
  <2>1. PICK lg : Has(lg, x, t)  BY <1>1 DEF ICa
  <2> QED BY <2>1 DEF Has
<1>2. CASE ICb(x, t)
  <2>0. PICK e \in elections : \E se \in stageEntries[e.eleader] : se.term = t /\ x = se.baseIndex + se.seq  BY <1>2 DEF ICb
  <2>0a. PICK se \in stageEntries[e.eleader] : se.term = t /\ x = se.baseIndex + se.seq  BY <2>0
  <2>1. se.term = t /\ x = se.baseIndex + se.seq  BY <2>0a
  <2>2. e.eleader \in Server  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
  <2>3. StgOK(se)  BY <2>1, <2>2 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I3
  <2> QED BY <2>1, <2>3 DEF StgOK
<1> QED BY <1>1, <1>2 DEF IC

LEMMA ElecStep ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, t < v, IC(x, t), IHyp(x, t, v),
         NEW e \in elections, e.eterm = v
  PROVE  Has(e.elog, x, t)
<1>0. GFE /\ H5 /\ R10  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, GF
<1>1. CASE \E a \in hc : a[1] = e.eleader /\ a[2] = e.eterm  BY <1>1, CandElog
<1>2. CASE \E b \in hb : b[1] = e.eleader /\ b[2] = e.eterm
  <2>1. PICK b \in hb : b[1] = e.eleader /\ b[2] = v  BY <1>2
  <2>2. Has(b[3], x, t)  BY <2>1, ProlHasL
  <2>3. e.elog = Sx(b)  BY <2>1, <1>0 DEF H5, Sx
  <2>4. Typed(b[3]) /\ Typed(Sx(b))  BY <1>0, <2>1, SxBase DEF R10, R9, B7, HB, H1
  <2>5. Pre(b[3], Sx(b))
    <3>1. Len(b[3]) \in Nat /\ Len(Sx(b)) \in Nat /\ Len(Sx(b)) = Len(b[3]) + MaxStageEntrySeq(stageEntries[b[1]], b[2])
      /\ MaxStageEntrySeq(stageEntries[b[1]], b[2]) \in Nat  BY <1>0, <2>1, SxBase
    <3>2. \A n \in 1..Len(b[3]) : Sx(b)[n] = b[3][n]  BY <1>0, <2>1, SxBase
    <3> QED BY <3>1, <3>2 DEF Pre
  <2> QED BY <2>2, <2>3, <2>4, <2>5, HasPre
<1> QED BY <1>0, <1>1, <1>2 DEF GFE

PL(x, t, n) == \A v \in Nat : (v <= n /\ t < v) => \A e \in elections : e.eterm = v => Has(e.elog, x, t)

LEMMA PLStep ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, x >= 1, IC(x, t), NEW n \in Nat, PL(x, t, n)
  PROVE  PL(x, t, n + 1)
<1> SUFFICES ASSUME NEW v \in Nat, v <= n + 1, t < v, NEW e \in elections, e.eterm = v PROVE Has(e.elog, x, t)  BY DEF PL
<1>1. IHyp(x, t, v)
  <2> SUFFICES ASSUME NEW e2 \in elections, t < e2.eterm, e2.eterm < v PROVE Has(e2.elog, x, t)  BY DEF IHyp
  <2>1. e2.eterm \in Nat  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
  <2> QED BY <2>1, SMT DEF PL
<1> QED BY <1>1, ElecStep

THEOREM L8Static ==
  ASSUME R17
  PROVE  L8
<1> SUFFICES ASSUME NEW x \in Nat, NEW t \in Nat, IC(x, t), NEW e \in elections, e.eterm > t PROVE Has(e.elog, x, t)  BY DEF L8
<1>0. x >= 1  BY ICPos
<1>1. PL(x, t, 0)  BY DEF PL
<1>2. \A n \in Nat : PL(x, t, n) => PL(x, t, n + 1)  BY <1>0, PLStep
<1>3. \A n \in Nat : PL(x, t, n)  BY <1>1, <1>2, NatInduction
<1>4. e.eterm \in Nat  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
<1> QED BY <1>3, <1>4 DEF PL

=============================================================================
