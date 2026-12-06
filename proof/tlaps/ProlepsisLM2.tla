------------------------------ MODULE ProlepsisLM2 ------------------------------
(***************************************************************************)
(* Log Matching invariants (a), (b), (b2) of main.tex Lemma 4 and their    *)
(* consequence, the Log Matching corollary.                                *)
(***************************************************************************)
EXTENDS ProlepsisLM1

PreP(l, x, f) == x <= Len(f) /\ \A k \in 1..x : l[k] = f[k]
Sx(a) == a[3] \o CanonicalLogEntries(stageEntries[a[1]], a[2])

LApos(l, x) == ~l[x].canonicalized =>
         \E a \in hl : a[1] = l[x].term /\ PreP(l, x, a[2])
LBpos(l, x) == l[x].canonicalized =>
         \E a \in hb : a[2] = l[x].term /\ PreP(l, x, Sx(a))
LB2pos(l, x) == l[x].canonicalized =>
         \/ /\ ProleptorOf(l[x].term) \in Server
            /\ \E s \in stageEntries[ProleptorOf(l[x].term)] :
                 s.term = l[x].term /\ {k \in Server : s \in stageEntries[k]} \in Quorum
         \/ \E e \in elections : e.eterm = l[x].term /\
              \E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm
LAone(l) == \A x \in 1..Len(l) : LApos(l, x)
LBone(l) == \A x \in 1..Len(l) : LBpos(l, x)
LB2one(l) == \A x \in 1..Len(l) : LB2pos(l, x)
LA == \A l \in AL : LAone(l)
LBb == \A l \in AL : LBone(l)
LB2 == \A l \in AL : LB2one(l)
LB == LA /\ LBb /\ LB2

R10 == R9 /\ X1

LEMMA SxTyped ==
  ASSUME R10, NEW a \in hb
  PROVE  Typed(Sx(a)) /\ Len(Sx(a)) = Len(a[3]) + MaxStageEntrySeq(stageEntries[a[1]], a[2])
<1>1. a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3])  BY DEF R10, R9, B7, HB, H1
<1>2. StgSet(stageEntries[a[1]]) /\ BoundOK(stageEntries[a[1]])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF R10, R9, B7, IT, ITb, I4
  <2> QED BY <2>1, <1>1 DEF R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
<1>3. Typed(CanonicalLogEntries(stageEntries[a[1]], a[2]))
      /\ Len(CanonicalLogEntries(stageEntries[a[1]], a[2])) = MaxStageEntrySeq(stageEntries[a[1]], a[2])
  BY <1>1, <1>2, CLETyped
<1> QED BY <1>1, <1>3, TypedConcat DEF Sx

\* a prefix of length x of two logs that are both prefixes of f
LEMMA PrefixAgree ==
  ASSUME NEW l1, NEW l2, NEW f, NEW x, PreP(l1, x, f), PreP(l2, x, f)
  PROVE  \A k \in 1..x : l1[k] = l2[k]
BY DEF PreP

LEMMA PrePTrans ==
  ASSUME NEW l, NEW x \in Nat, NEW f, NEW g, Typed(f), Typed(g), PreP(l, x, f), Pre(f, g)
  PROVE  PreP(l, x, g)
<1>1. Len(f) \in Nat /\ Len(g) \in Nat  BY TypedLen
<1>2. x <= Len(g)  BY <1>1 DEF PreP, Pre
<1>3. \A k \in 1..x : l[k] = g[k]
  <2> SUFFICES ASSUME NEW k \in 1..x PROVE l[k] = g[k]  OBVIOUS
  <2>1. k \in 1..Len(f)  BY <1>1 DEF PreP
  <2> QED BY <2>1 DEF PreP, Pre
<1> QED BY <1>2, <1>3 DEF PreP

\* elections of a term in which a canonicalized entry exists are won by the term's proleptor,
\* and a base-log record exists for them
LEMMA ElecOfCanonTerm ==
  ASSUME R10, LB2, NEW l \in AL, NEW x \in 1..Len(l), l[x].canonicalized,
         NEW e \in elections, e.eterm = l[x].term
  PROVE  \E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm
<1>1. CASE /\ ProleptorOf(l[x].term) \in Server
            /\ \E s \in stageEntries[ProleptorOf(l[x].term)] :
                 s.term = l[x].term /\ {k \in Server : s \in stageEntries[k]} \in Quorum
  <2>1. PICK s \in stageEntries[ProleptorOf(l[x].term)] :
            s.term = l[x].term /\ {k \in Server : s \in stageEntries[k]} \in Quorum  BY <1>1
  <2>2. ProleptorOf(l[x].term) \in Server  BY <1>1
  <2>3. e.eleader = ProleptorOf(s.term)
    BY <2>1, <2>2, FactCThm DEF R10, R9, B7
  <2>4. PICK a \in hb : a[1] = ProleptorOf(s.term) /\ a[2] = s.term  BY <2>1, <2>2 DEF R10, X1, X1f
  <2> QED BY <2>1, <2>3, <2>4
<1>2. CASE \E e2 \in elections : e2.eterm = l[x].term /\ \E a \in hb : a[1] = e2.eleader /\ a[2] = e2.eterm
  <2>1. PICK e2 \in elections : e2.eterm = l[x].term /\ \E a \in hb : a[1] = e2.eleader /\ a[2] = e2.eterm  BY <1>2
  <2>2. e = e2  BY <2>1 DEF R10, R9, B7, LInv, LInv3
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2 DEF LB2, LB2one, LB2pos

THEOREM LMCor ==
  ASSUME R10, LB, NEW l1 \in AL, NEW l2 \in AL, NEW x \in Nat,
         x >= 1, x <= Len(l1), x <= Len(l2), l1[x].term = l2[x].term
  PROVE  \A k \in 1..x : l1[k] = l2[k]
<1> DEFINE u == l1[x].term
<1>1. CASE ~l1[x].canonicalized /\ ~l2[x].canonicalized
  <2>1. PICK a1 \in hl : a1[1] = u /\ PreP(l1, x, a1[2])  BY <1>1 DEF LB, LA, LAone, LApos
  <2>2. PICK a2 \in hl : a2[1] = l2[x].term /\ PreP(l2, x, a2[2])  BY <1>1 DEF LB, LA, LAone, LApos
  <2>3. a1[1] = a2[1]  BY <2>1, <2>2
  <2>4. Typed(a1[2]) /\ Typed(a2[2])  BY DEF R10, R9, HLB, L1
  <2>5. Pre(a1[2], a2[2]) \/ Pre(a2[2], a1[2])  BY <2>3 DEF R10, R9, HLB, L3
  <2>6. CASE Pre(a1[2], a2[2])
    <3>1. PreP(l1, x, a2[2])  BY <2>1, <2>4, <2>6, PrePTrans
    <3> QED BY <3>1, <2>2, PrefixAgree
  <2>7. CASE Pre(a2[2], a1[2])
    <3>1. PreP(l2, x, a1[2])  BY <2>2, <2>4, <2>7, PrePTrans
    <3> QED BY <3>1, <2>1, PrefixAgree
  <2> QED BY <2>5, <2>6, <2>7
<1>2. CASE l1[x].canonicalized /\ l2[x].canonicalized
  <2>1. PICK a1 \in hb : a1[2] = u /\ PreP(l1, x, Sx(a1))  BY <1>2 DEF LB, LBb, LBone, LBpos
  <2>2. PICK a2 \in hb : a2[2] = l2[x].term /\ PreP(l2, x, Sx(a2))  BY <1>2 DEF LB, LBb, LBone, LBpos
  <2>3. a1[1] = a2[1]  BY <2>1, <2>2 DEF R10, R9, B7, HB, H1
  <2>4. a1 = a2  BY <2>1, <2>2, <2>3 DEF R10, R9, B7, HB, H3
  <2> QED BY <2>1, <2>2, <2>4, PrefixAgree
<1>3. CASE ~l1[x].canonicalized /\ l2[x].canonicalized
  <2>1. PICK a1 \in hl : a1[1] = u /\ PreP(l1, x, a1[2])  BY <1>3 DEF LB, LA, LAone, LApos
  <2>2. PICK a2 \in hb : a2[2] = l2[x].term /\ PreP(l2, x, Sx(a2))  BY <1>3 DEF LB, LBb, LBone, LBpos
  <2>3. PICK e0 \in elections : e0.eterm = a1[1] /\ Pre(e0.elog, a1[2])  BY <2>1 DEF R10, R9, HLB, L5
  <2>4. PICK a3 \in hb : a3[1] = e0.eleader /\ a3[2] = e0.eterm
    BY <1>3, <2>1, <2>3, ElecOfCanonTerm DEF LB, LB2, LB2one, LB2pos
  <2>5. e0.elog = Sx(a3)  BY <2>3, <2>4 DEF R10, R9, B7, HB, H5, Sx
  <2>6. a2[1] = ProleptorOf(a2[2]) /\ a3[1] = ProleptorOf(a3[2])  BY <2>2, <2>4 DEF R10, R9, B7, HB, H1
  <2>7. a2 = a3  BY <2>1, <2>2, <2>3, <2>4, <2>6 DEF R10, R9, B7, HB, H3
  <2>8. Typed(Sx(a2)) /\ Typed(a1[2])  BY <2>2, SxTyped DEF R10, R9, HLB, L1
  <2>9. PreP(l2, x, a1[2])  BY <2>2, <2>3, <2>5, <2>7, <2>8, PrePTrans
  <2> QED BY <2>9, <2>1, PrefixAgree
<1>4. CASE l1[x].canonicalized /\ ~l2[x].canonicalized
  <2>1. PICK a1 \in hl : a1[1] = l2[x].term /\ PreP(l2, x, a1[2])  BY <1>4 DEF LB, LA, LAone, LApos
  <2>2. PICK a2 \in hb : a2[2] = u /\ PreP(l1, x, Sx(a2))  BY <1>4 DEF LB, LBb, LBone, LBpos
  <2>3. PICK e0 \in elections : e0.eterm = a1[1] /\ Pre(e0.elog, a1[2])  BY <2>1 DEF R10, R9, HLB, L5
  <2>4. PICK a3 \in hb : a3[1] = e0.eleader /\ a3[2] = e0.eterm
    BY <1>4, <2>1, <2>3, ElecOfCanonTerm DEF LB, LB2, LB2one, LB2pos
  <2>5. e0.elog = Sx(a3)  BY <2>3, <2>4 DEF R10, R9, B7, HB, H5, Sx
  <2>6. a2[1] = ProleptorOf(a2[2]) /\ a3[1] = ProleptorOf(a3[2])  BY <2>2, <2>4 DEF R10, R9, B7, HB, H1
  <2>7. a2 = a3  BY <2>1, <2>2, <2>3, <2>4, <2>6 DEF R10, R9, B7, HB, H3
  <2>8. Typed(Sx(a2)) /\ Typed(a1[2])  BY <2>2, SxTyped DEF R10, R9, HLB, L1
  <2>9. PreP(l1, x, a1[2])  BY <2>2, <2>3, <2>5, <2>7, <2>8, PrePTrans
  <2> QED BY <2>9, <2>1, PrefixAgree
<1> QED BY <1>1, <1>2, <1>3, <1>4

=============================================================================
