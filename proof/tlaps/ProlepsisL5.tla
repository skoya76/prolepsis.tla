------------------------------ MODULE ProlepsisL5 ------------------------------
(***************************************************************************)
(* Lemma 8, step 8: Claim F (a log whose last term is w, t < w < v, has    *)
(* the committed entry).                                                   *)
(***************************************************************************)
EXTENDS ProlepsisL4

LEMMA SxBase ==
  ASSUME R10, NEW b \in hb
  PROVE  /\ Typed(Sx(b)) /\ Len(Sx(b)) \in Nat /\ Len(b[3]) \in Nat /\ MaxStageEntrySeq(stageEntries[b[1]], b[2]) \in Nat
         /\ Len(Sx(b)) = Len(b[3]) + MaxStageEntrySeq(stageEntries[b[1]], b[2])
         /\ \A n \in 1..Len(b[3]) : Sx(b)[n] = b[3][n]
<1>1. b[1] \in Server /\ b[2] \in Nat /\ Typed(b[3])  BY DEF R10, R9, B7, HB, H1
<1>2. StgSet(stageEntries[b[1]]) /\ BoundOK(stageEntries[b[1]])
  <2>1. PICK B \in Nat : \A kk \in Server : \A e \in stageEntries[kk] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF R10, R9, B7, IT, ITb, I4
  <2> QED BY <2>1, <1>1 DEF R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
<1>3. Typed(CanonicalLogEntries(stageEntries[b[1]], b[2])) /\ Len(CanonicalLogEntries(stageEntries[b[1]], b[2])) = MaxStageEntrySeq(stageEntries[b[1]], b[2])
  BY <1>1, <1>2, CLETyped
<1>4. Typed(Sx(b)) /\ Len(Sx(b)) = Len(b[3]) + MaxStageEntrySeq(stageEntries[b[1]], b[2])  BY SxTyped
<1>5. Typed(b[3] \o CanonicalLogEntries(stageEntries[b[1]], b[2])) /\ \A n \in 1..Len(b[3]) : (b[3] \o CanonicalLogEntries(stageEntries[b[1]], b[2]))[n] = b[3][n]
  BY <1>1, <1>3, TypedConcat
<1>6. Len(b[3]) \in Nat /\ MaxStageEntrySeq(stageEntries[b[1]], b[2]) \in Nat /\ Len(Sx(b)) \in Nat  BY <1>1, <1>2, <1>4, TypedLen, MaxSeqProps
<1> QED BY <1>4, <1>5, <1>6 DEF Sx

LEMMA ClaimF ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, NEW w \in Nat, x >= 1, t < w, w < v, IHyp(x, t, v), IC(x, t),
         \A w2 \in Nat : (t < w2 /\ w2 < w) => CF(x, t, w2),
         NEW l \in AL, Len(l) >= 1, l[Len(l)].term = w
  PROVE  Has(l, x, t)
<1>0. R10 /\ LB /\ L5 /\ LInv3 /\ H1 /\ H3 /\ H5 /\ GFA1 /\ L1 /\ HLB /\ X1
  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, HLB, GF, LInv, JB
<1>1. Typed(l)  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I1, AL
<1>1a. Len(l) \in Nat  BY <1>1, TypedLen
<1>2. CASE ~l[Len(l)].canonicalized
  <2>1. PICK f \in hl : f[1] = l[Len(l)].term /\ PreP(l, Len(l), f[2])  BY <1>2, <1>0, <1>1a DEF LB, LA, LAone, LApos
  <2>2. PICK e2 \in elections : e2.eterm = f[1] /\ Pre(e2.elog, f[2])  BY <2>1, <1>0 DEF L5
  <2>3. e2.eterm = w /\ t < e2.eterm /\ e2.eterm < v  BY <2>1, <2>2
  <2>4. Has(e2.elog, x, t)  BY <2>2, <2>3 DEF IHyp
  <2>5. Typed(f[2]) /\ Typed(e2.elog)  BY <2>1, <2>2, <1>0 DEF L1, R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
  <2>6. Len(f[2]) \in Nat /\ Len(e2.elog) \in Nat  BY <2>5, TypedLen
  <2>7. Len(l) > Len(e2.elog)
    <3> SUFFICES ASSUME Len(l) <= Len(e2.elog) PROVE FALSE  BY <1>1a, <2>6, SMT
    <3>1. Len(l) \in 1..Len(e2.elog)  BY <1>1a, <2>6, SMT
    <3>2. e2.elog[Len(l)] = f[2][Len(l)]  BY <3>1, <2>2 DEF Pre
    <3>3. f[2][Len(l)] = l[Len(l)]  BY <2>1, <3>1, <1>1a, <2>6 DEF PreP
    <3>4. ~e2.elog[Len(l)].canonicalized /\ e2.elog[Len(l)].term = w  BY <3>2, <3>3, <1>2
    <3>5. e2.elog[Len(l)].term < e2.eterm  BY <3>1, <3>4, <1>0 DEF GFA1
    <3> QED BY <3>4, <3>5, <2>3, SMT
  <2>8. Pre(e2.elog, l)
    <3> SUFFICES ASSUME NEW k \in 1..Len(e2.elog) PROVE e2.elog[k] = l[k]  BY <2>7, <1>1a, <2>6 DEF Pre
    <3>1. e2.elog[k] = f[2][k]  BY <2>2 DEF Pre
    <3>2. k <= Len(l)  BY <2>7, <1>1a, <2>6, SMT
    <3>3. f[2][k] = l[k]  BY <2>1, <3>2, <1>1a, <2>6 DEF PreP
    <3> QED BY <3>1, <3>3
  <2> QED BY <2>4, <2>5, <2>8, <1>1, HasPre
<1>3. CASE l[Len(l)].canonicalized
  <2>1. PICK b \in hb : b[2] = l[Len(l)].term /\ PreP(l, Len(l), Sx(b))  BY <1>3, <1>0, <1>1a DEF LB, LBb, LBone, LBpos
  <2>2. b[2] = w /\ b[1] = ProleptorOf(w) /\ Typed(b[3])  BY <2>1, <1>0 DEF H1
  <2>3b. Typed(Sx(b)) /\ Len(Sx(b)) \in Nat /\ Len(b[3]) \in Nat /\ MaxStageEntrySeq(stageEntries[b[1]], b[2]) \in Nat
         /\ Len(Sx(b)) = Len(b[3]) + MaxStageEntrySeq(stageEntries[b[1]], b[2])
         /\ \A n \in 1..Len(b[3]) : Sx(b)[n] = b[3][n]
    BY <1>0, SxBase
  <2>3. Typed(Sx(b)) /\ Len(Sx(b)) = Len(b[3]) + MaxStageEntrySeq(stageEntries[b[1]], b[2])  BY <2>3b
  <2>3a. Len(b[3]) \in Nat /\ Len(Sx(b)) \in Nat /\ MaxStageEntrySeq(stageEntries[b[1]], b[2]) \in Nat  BY <2>3b
  <2>4. Len(l) \in 1..Len(Sx(b)) /\ Sx(b)[Len(l)] = l[Len(l)]  BY <2>1, <1>1a DEF PreP
  <2>5. Len(l) > Len(b[3])
    <3> SUFFICES ASSUME Len(l) <= Len(b[3]) PROVE FALSE  BY <1>1a, <2>3a, SMT
    <3>1. Len(l) \in 1..Len(b[3])  BY <1>1a, <2>3a, SMT
    <3>2. Sx(b)[Len(l)] = b[3][Len(l)]  BY <3>1, <2>3b
    <3>3. b[3][Len(l)].term < b[2]  BY <3>1, <1>0 DEF H1
    <3> QED BY <3>2, <3>3, <2>4, <2>1, <2>2, SMT
  <2>6. Has(b[3], x, t)
    <3>1. \/ /\ ProleptorOf(w) \in Server
             /\ \E s \in stageEntries[ProleptorOf(w)] : s.term = w /\ {k \in Server : s \in stageEntries[k]} \in Quorum
          \/ \E e \in elections : e.eterm = w /\ \E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm
      BY <1>3, <1>0, <1>1a, <2>1 DEF LB, LB2, LB2one, LB2pos
    <3>2. CASE /\ ProleptorOf(w) \in Server
               /\ \E s \in stageEntries[ProleptorOf(w)] : s.term = w /\ {k \in Server : s \in stageEntries[k]} \in Quorum
      <4>1. PICK s \in stageEntries[ProleptorOf(w)] : s.term = w /\ {k \in Server : s \in stageEntries[k]} \in Quorum  BY <3>2
      <4> QED BY <4>1, <3>2, <2>2, ClaimE
    <3>3. CASE \E e \in elections : e.eterm = w /\ \E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm
      <4>1. PICK e \in elections : e.eterm = w /\ \E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm  BY <3>3
      <4>2. PICK a \in hb : a[1] = e.eleader /\ a[2] = e.eterm  BY <4>1
      <4>3. a = b
        <5>1. a[1] = ProleptorOf(a[2]) /\ b[1] = ProleptorOf(b[2])  BY <1>0 DEF H1
        <5> QED BY <5>1, <4>1, <4>2, <2>2, <1>0 DEF H3
      <4>4. e.elog = Sx(b)  BY <4>2, <4>3, <1>0 DEF H5, Sx
      <4>5. Has(e.elog, x, t)  BY <4>1 DEF IHyp
      <4>6. x <= Len(Sx(b)) /\ Sx(b)[x].term = t  BY <4>4, <4>5 DEF Has
      <4>7. x <= Len(b[3])
        <5> SUFFICES ASSUME x > Len(b[3]) PROVE FALSE  BY <2>3a, SMT
        <5>1. x - Len(b[3]) \in 1..MaxStageEntrySeq(stageEntries[b[1]], b[2])  BY <4>6, <2>3, <2>3a, SMT
        <5>2. Sx(b)[Len(b[3]) + (x - Len(b[3]))].term = b[2]  BY <5>1, <1>0, SxPos DEF R17, R16, R15, R14, R13, R12, R11, R10
        <5> QED BY <5>2, <4>6, <2>2, <2>3a, SMT
      <4>8. Sx(b)[x] = b[3][x]  BY <4>7, <2>3b, <2>3a
      <4> QED BY <4>7, <4>8, <4>6, <2>3a DEF Has
    <3> QED BY <3>1, <3>2, <3>3
  <2>7. x <= Len(b[3]) /\ b[3][x].term = t  BY <2>6 DEF Has
  <2>8. \A k \in 1..Len(b[3]) : l[k] = b[3][k]
    <3> SUFFICES ASSUME NEW k \in 1..Len(b[3]) PROVE l[k] = b[3][k]  OBVIOUS
    <3>1. k \in 1..Len(l)  BY <2>5, <1>1a, <2>3a, SMT
    <3>2. l[k] = Sx(b)[k]  BY <3>1, <2>1 DEF PreP
    <3>3. Sx(b)[k] = b[3][k]  BY <2>3b
    <3> QED BY <3>2, <3>3
  <2>9. x <= Len(l) /\ l[x] = b[3][x]  BY <2>7, <2>8, <2>5, <1>1a, <2>3a, SMT
  <2> QED BY <2>9, <2>7 DEF Has
<1> QED BY <1>2, <1>3

=============================================================================
