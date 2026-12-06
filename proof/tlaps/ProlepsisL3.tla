------------------------------ MODULE ProlepsisL3 ------------------------------
(***************************************************************************)
(* Lemma 8, step 6: Claim G (comparison of log ends for entries committed  *)
(* by n-1 stage acknowledgements).                                         *)
(***************************************************************************)
EXTENDS ProlepsisL2

\* Claim F for the term w: a log of AL whose last entry has term w contains <x,t>
CF(x, t, w) == \A l \in AL : (Len(l) >= 1 /\ l[Len(l)].term = w) => Has(l, x, t)

LEMMA ClaimG ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, t < v,
         NEW e \in elections, e.eterm = t, Has(e.elog, x, t),
         NEW b \in hb, b[1] = e.eleader, b[2] = t,
         NEW se \in stageEntries[e.eleader], se.term = t, x = se.baseIndex + se.seq,
         \A w \in Nat : (t < w /\ w < v) => CF(x, t, w),
         NEW l \in AL, Typed(l), \A k \in 1..Len(l) : l[k].term < v,
         LastLog(l) \succeq LastLogIfCanonicalized(se)
  PROVE  Has(l, x, t)
<1>0. R10 /\ LB /\ L5 /\ LInv3 /\ H1 /\ H3 /\ H5 /\ GFA1 /\ GFC2 /\ KB /\ L1
  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, HLB, GF, LInv, JB
<1>1a. Typed(e.elog)  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
<1>1b. Len(l) \in Nat  BY TypedLen
<1>1c. Len(e.elog) \in Nat  BY <1>1a, TypedLen
<1>1. Len(l) \in Nat  BY <1>1b
<1>1d. e.eleader \in Server  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
<1>1e. \A kk \in Server : \A en \in stageEntries[kk] : StgOK(en)  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I3
<1>1f. \A kk \in Server : \A en \in stageEntries[kk] : en.baseTerm < en.term  BY <1>0 DEF KB, K1
<1>2. t >= 1
  <2>1. se.baseTerm < se.term /\ se.baseTerm \in Nat  BY <1>1d, <1>1e, <1>1f DEF StgOK
  <2> QED BY <2>1, SMT
<1>3. LastLogIfCanonicalized(se) = [term |-> t, index |-> x]  BY DEF LastLogIfCanonicalized
<1>3a. LastTerm(l) \in Nat
  <2>1. CASE Len(l) = 0  BY <2>1 DEF LastTerm
  <2>2. CASE Len(l) # 0
    <3>1. Len(l) \in 1..Len(l)  BY <1>1, <2>2, SMT
    <3>2. Ent(l[Len(l)])  BY <3>1 DEF Typed
    <3> QED BY <3>2, <2>2 DEF LastTerm, Ent
  <2> QED BY <2>1, <2>2
<1>4. \/ LastTerm(l) > t
      \/ LastTerm(l) = t /\ Len(l) >= 1 /\ ~l[Len(l)].canonicalized
      \/ LastTerm(l) = t /\ Len(l) >= 1 /\ l[Len(l)].canonicalized /\ Len(l) >= x
  <2>1. LastLog(l).term = LastTerm(l) /\ LastLog(l).index = Len(l)
  BY DEF LastLog
  <2>2. LastLog(l).term > t \/ (LastLog(l).term = t /\ LastLog(l).index >= x)
    BY <1>3 DEF \succeq
  <2>3. CASE LastTerm(l) > t  BY <2>3
  <2>4. CASE LastTerm(l) = t
    <3>1. Len(l) >= 1
      <4> SUFFICES ASSUME Len(l) = 0 PROVE FALSE  BY <1>1, SMT
      <4>1. LastTerm(l) = 0  BY DEF LastTerm
      <4> QED BY <4>1, <2>4, <1>2, SMT
    <3>2. CASE ~l[Len(l)].canonicalized  BY <3>1, <2>4, <3>2
    <3>3. CASE l[Len(l)].canonicalized
      <4>1. LastLog(l).term = t  BY <2>1, <2>4
      <4>2. Len(l) >= x  BY <2>2, <2>1, <2>4, <4>1, <1>1, SMT
      <4> QED BY <3>1, <3>3, <2>4, <4>2
    <3> QED BY <3>2, <3>3
  <2>5. ~(LastTerm(l) < t)  BY <2>1, <2>2, <1>3a, SMT
  <2> QED BY <2>3, <2>4, <2>5, <1>3a, SMT
<1>5. CASE LastTerm(l) > t
  <2>1. Len(l) >= 1  BY <1>5, <1>1, <1>2, SMT DEF LastTerm
  <2>2. l[Len(l)].term = LastTerm(l) /\ l[Len(l)].term < v  BY <2>1, <1>1 DEF LastTerm
  <2>3. LastTerm(l) \in Nat  BY <2>2, <2>1, <1>1 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I1, Typed, Ent
  <2>4. CF(x, t, LastTerm(l))  BY <2>2, <2>3, <1>5, SMT
  <2> QED BY <2>1, <2>2, <2>4 DEF CF
<1>6. CASE LastTerm(l) = t /\ Len(l) >= 1 /\ ~l[Len(l)].canonicalized
  <2>0. Len(l) \in Nat /\ Len(e.elog) \in Nat  BY <1>1b, <1>1c
  <2>1. l[Len(l)].term = t  BY <1>6 DEF LastTerm
  <2>2. PICK f \in hl : f[1] = l[Len(l)].term /\ PreP(l, Len(l), f[2])
    BY <1>6, <1>0, <2>0 DEF LB, LA, LAone, LApos
  <2>3. PICK e2 \in elections : e2.eterm = f[1] /\ Pre(e2.elog, f[2])  BY <2>2, <1>0 DEF L5
  <2>4. e2 = e  BY <2>3, <2>1, <2>2, <1>0 DEF LInv3
  <2>5. Typed(f[2])  BY <2>2, <1>0 DEF L1
  <2>6. Len(f[2]) \in Nat  BY <2>5, TypedLen
  <2>7. Len(l) > Len(e.elog)
    <3> SUFFICES ASSUME Len(l) <= Len(e.elog) PROVE FALSE  BY <2>0, SMT
    <3>1. Len(l) \in 1..Len(e.elog)  BY <2>0, <1>6, SMT
    <3>2. e.elog[Len(l)] = f[2][Len(l)]  BY <3>1, <2>3, <2>4 DEF Pre
    <3>3. f[2][Len(l)] = l[Len(l)]  BY <2>2, <3>1, <2>0, <2>6 DEF PreP
    <3>4. ~e.elog[Len(l)].canonicalized  BY <3>2, <3>3, <1>6
    <3>5. e.elog[Len(l)].term < e.eterm  BY <3>1, <3>4, <1>0 DEF GFA1
    <3> QED BY <3>2, <3>3, <2>1, <3>5, SMT
  <2>8. Pre(e.elog, l)
    <3>1. \A k \in 1..Len(e.elog) : e.elog[k] = l[k]
      <4> SUFFICES ASSUME NEW k \in 1..Len(e.elog) PROVE e.elog[k] = l[k]  OBVIOUS
      <4>1. e.elog[k] = f[2][k]  BY <2>3, <2>4 DEF Pre
      <4>2. k <= Len(l)  BY <2>7, <2>0, SMT
      <4>3. f[2][k] = l[k]  BY <2>2, <4>2, <2>0, <2>6 DEF PreP
      <4> QED BY <4>1, <4>3
    <3> QED BY <3>1, <2>7, <2>0 DEF Pre
  <2>9. Typed(l)  OBVIOUS
  <2> QED BY <2>8, <2>9, <1>1a, HasPre
<1>7. CASE LastTerm(l) = t /\ Len(l) >= 1 /\ l[Len(l)].canonicalized /\ Len(l) >= x
  <2>0. Len(l) \in Nat  BY <1>1
  <2>1. l[Len(l)].term = t  BY <1>7 DEF LastTerm
  <2>2. PICK b2 \in hb : b2[2] = l[Len(l)].term /\ PreP(l, Len(l), Sx(b2))
    BY <1>7, <1>0, <2>0 DEF LB, LBb, LBone, LBpos
  <2>3. b2 = b
    <3>1. b2[1] = ProleptorOf(b2[2]) /\ b[1] = ProleptorOf(b[2])  BY <1>0 DEF H1
    <3> QED BY <3>1, <2>1, <2>2, <1>0 DEF H3
  <2>4. e.elog = Sx(b)  BY <1>0, <2>3 DEF H5, Sx
  <2>5. PreP(e.elog, x, l)
    <3>1. PreP(l, Len(l), e.elog)  BY <2>2, <2>3, <2>4
    <3>2. x <= Len(l)  BY <1>7
    <3>3. Len(l) <= Len(e.elog) /\ \A k \in 1..Len(l) : l[k] = e.elog[k]  BY <3>1 DEF PreP
    <3>4. \A k \in 1..x : e.elog[k] = l[k]
      <4> SUFFICES ASSUME NEW k \in 1..x PROVE e.elog[k] = l[k]  OBVIOUS
      <4>1. k \in 1..Len(l)  BY <3>2, <2>0, SMT
      <4> QED BY <4>1, <3>3
    <3>5. x <= Len(l)  BY <3>2
    <3> QED BY <3>4, <3>5 DEF PreP
  <2> QED BY <2>5, HasPreP
<1> QED BY <1>4, <1>5, <1>6, <1>7

=============================================================================
