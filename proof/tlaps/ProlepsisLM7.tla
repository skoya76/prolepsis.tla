------------------------------ MODULE ProlepsisLM7 ------------------------------
(***************************************************************************)
(* Lemma 4 (Log Matching): temporal form, and part (c).                    *)
(***************************************************************************)
EXTENDS ProlepsisLM6

THEOREM LBInit == RInit => LB
<1> SUFFICES ASSUME RInit PROVE LB  OBVIOUS
<1>1. log = [i \in Server |-> << >>] /\ allLogs = {}
  BY DEF RInit, QInit, PInit, Init, InitHistoryVars, InitLogVars
<1>2. \A l \in AL : Len(l) = 0
  BY <1>1 DEF AL
<1> QED BY <1>2 DEF LB, LA, LBb, LB2, LAone, LBone, LB2one

\* Lemma 4 (a), (b) and the rest of the invariants, for all reachable states of RSpec.
THEOREM FactLB == RSpec => [](R10 /\ LB)
<1>1. RSpec => [](R10)  BY FactX1 DEF R10
<1>2. RInit => LB  BY LBInit
<1>3. R10 /\ LB /\ [RNext]_<<vars, vh, hb, hl>> => LB'
  <2> SUFFICES ASSUME R10, LB, [RNext]_<<vars, vh, hb, hl>> PROVE LB'  OBVIOUS
  <2>1. CASE RNext  BY <2>1, LBStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl>>
    <3>1. UNCHANGED <<allLogs, log, hb, hl, elections, stageEntries>>
      BY <2>2 DEF vars, logVars, leaderVars, stageVars
    <3> QED BY <3>1 DEF LB, LA, LBb, LB2, LAone, LBone, LB2one, LApos, LBpos, LB2pos, AL, Sx
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF RSpec

LEMMA PrefixesComparable ==
  ASSUME NEW l1, NEW l2, NEW f, Typed(l1), Typed(l2), Typed(f), Pre(l1, f), Pre(l2, f)
  PROVE  Pre(l1, l2) \/ Pre(l2, l1)
<1>1. Len(l1) \in Nat /\ Len(l2) \in Nat  BY TypedLen
<1>2. CASE Len(l1) <= Len(l2)
  <2>1. \A k \in 1..Len(l1) : l1[k] = l2[k]
    <3> SUFFICES ASSUME NEW k \in 1..Len(l1) PROVE l1[k] = l2[k]  OBVIOUS
    <3>1. k \in 1..Len(l2)  BY <1>1, <1>2, SMT
    <3> QED BY <3>1 DEF Pre
  <2> QED BY <2>1, <1>2 DEF Pre
<1>3. CASE Len(l2) <= Len(l1)
  <2>1. \A k \in 1..Len(l2) : l2[k] = l1[k]
    <3> SUFFICES ASSUME NEW k \in 1..Len(l2) PROVE l2[k] = l1[k]  OBVIOUS
    <3>1. k \in 1..Len(l1)  BY <1>1, <1>3, SMT
    <3> QED BY <3>1 DEF Pre
  <2> QED BY <2>1, <1>3 DEF Pre
<1> QED BY <1>1, <1>2, <1>3

\* Lemma 4 (c): logs whose last entries have the same term are prefix-comparable.
THEOREM LMc ==
  ASSUME R10, LB, NEW l1 \in AL, NEW l2 \in AL, Len(l1) >= 1, Len(l2) >= 1,
         l1[Len(l1)].term = l2[Len(l2)].term
  PROVE  Pre(l1, l2) \/ Pre(l2, l1)
<1>0. Typed(l1) /\ Typed(l2) /\ Len(l1) \in Nat /\ Len(l2) \in Nat
  BY TypedLen DEF R10, R9, B7, IT, ITb, I1, AL
<1> DEFINE x1 == Len(l1)
<1> DEFINE x2 == Len(l2)
<1>1. x1 \in 1..Len(l1) /\ x2 \in 1..Len(l2)  BY <1>0
<1>3. PICK a1 : (~l1[x1].canonicalized /\ a1 \in hl /\ a1[1] = l1[x1].term /\ PreP(l1, x1, a1[2]))
                 \/ (l1[x1].canonicalized /\ a1 \in hb /\ a1[2] = l1[x1].term /\ PreP(l1, x1, Sx(a1)))
  BY <1>1 DEF LB, LA, LBb, LAone, LBone, LApos, LBpos
<1>4. PICK a2 : (~l2[x2].canonicalized /\ a2 \in hl /\ a2[1] = l2[x2].term /\ PreP(l2, x2, a2[2]))
                 \/ (l2[x2].canonicalized /\ a2 \in hb /\ a2[2] = l2[x2].term /\ PreP(l2, x2, Sx(a2)))
  BY <1>1 DEF LB, LA, LBb, LAone, LBone, LApos, LBpos
<1>5. \A f : Typed(f) /\ PreP(l1, x1, f) => Pre(l1, f)  BY <1>0 DEF PreP, Pre
<1>6. \A f : Typed(f) /\ PreP(l2, x2, f) => Pre(l2, f)  BY <1>0 DEF PreP, Pre
<1>7. CASE ~l1[x1].canonicalized /\ ~l2[x2].canonicalized
  <2>1. a1 \in hl /\ a2 \in hl /\ a1[1] = a2[1] /\ PreP(l1, x1, a1[2]) /\ PreP(l2, x2, a2[2])  BY <1>3, <1>4, <1>7
  <2>2. Typed(a1[2]) /\ Typed(a2[2])  BY <2>1 DEF R10, R9, HLB, L1
  <2>3. Pre(a1[2], a2[2]) \/ Pre(a2[2], a1[2])  BY <2>1 DEF R10, R9, HLB, L3
  <2>4. CASE Pre(a1[2], a2[2])
    <3>1. PreP(l1, x1, a2[2])  BY <2>1, <2>2, <2>4, <1>0, PrePTrans
    <3>2. Pre(l1, a2[2]) /\ Pre(l2, a2[2])  BY <3>1, <2>1, <2>2, <1>5, <1>6
    <3> QED BY <3>2, <2>2, <1>0, PrefixesComparable
  <2>5. CASE Pre(a2[2], a1[2])
    <3>1. PreP(l2, x2, a1[2])  BY <2>1, <2>2, <2>5, <1>0, PrePTrans
    <3>2. Pre(l1, a1[2]) /\ Pre(l2, a1[2])  BY <3>1, <2>1, <2>2, <1>5, <1>6
    <3> QED BY <3>2, <2>2, <1>0, PrefixesComparable
  <2> QED BY <2>3, <2>4, <2>5
<1>8. CASE l1[x1].canonicalized /\ l2[x2].canonicalized
  <2>1. a1 \in hb /\ a2 \in hb /\ a1[2] = a2[2] /\ PreP(l1, x1, Sx(a1)) /\ PreP(l2, x2, Sx(a2))  BY <1>3, <1>4, <1>8
  <2>2. a1[1] = ProleptorOf(a1[2]) /\ a2[1] = ProleptorOf(a2[2])  BY <2>1 DEF R10, R9, B7, HB, H1
  <2>3. a1 = a2  BY <2>1, <2>2 DEF R10, R9, B7, HB, H3
  <2>4. Typed(Sx(a1))  BY <2>1, SxTyped DEF R10
  <2>5. Pre(l1, Sx(a1)) /\ Pre(l2, Sx(a1))  BY <2>1, <2>3, <2>4, <1>5, <1>6
  <2> QED BY <2>5, <2>4, <1>0, PrefixesComparable
<1>9. CASE ~l1[x1].canonicalized /\ l2[x2].canonicalized
  <2>1. a1 \in hl /\ a1[1] = l1[x1].term /\ PreP(l1, x1, a1[2]) /\ a2 \in hb /\ a2[2] = l2[x2].term /\ PreP(l2, x2, Sx(a2))
    BY <1>3, <1>4, <1>9
  <2>2. x1 \in 1..Len(l1)  BY <1>1
  <2>3. PICK e0 \in elections : e0.eterm = a1[1] /\ Pre(e0.elog, a1[2])  BY <2>1 DEF R10, R9, HLB, L5
  <2>4. PICK a3 \in hb : a3[1] = e0.eleader /\ a3[2] = e0.eterm
    BY <1>9, <2>1, <2>3, <1>1, ElecOfCanonTerm DEF LB, LB2, LB2one, LB2pos
  <2>5. e0.elog = Sx(a3)  BY <2>3, <2>4 DEF R10, R9, B7, HB, H5, Sx
  <2>6. a2[1] = ProleptorOf(a2[2]) /\ a3[1] = ProleptorOf(a3[2])  BY <2>1, <2>4 DEF R10, R9, B7, HB, H1
  <2>7. a2 = a3  BY <2>1, <2>3, <2>4, <2>6 DEF R10, R9, B7, HB, H3
  <2>8. Typed(Sx(a2)) /\ Typed(a1[2])  BY <2>1, SxTyped DEF R10, R9, HLB, L1
  <2>9. PreP(l2, x2, a1[2])  BY <2>1, <2>3, <2>5, <2>7, <2>8, <1>0, PrePTrans
  <2>10. Pre(l1, a1[2]) /\ Pre(l2, a1[2])  BY <2>1, <2>8, <2>9, <1>5, <1>6
  <2> QED BY <2>10, <2>8, <1>0, PrefixesComparable
<1>10. CASE l1[x1].canonicalized /\ ~l2[x2].canonicalized
  <2>1. a2 \in hl /\ a2[1] = l2[x2].term /\ PreP(l2, x2, a2[2]) /\ a1 \in hb /\ a1[2] = l1[x1].term /\ PreP(l1, x1, Sx(a1))
    BY <1>3, <1>4, <1>10
  <2>3. PICK e0 \in elections : e0.eterm = a2[1] /\ Pre(e0.elog, a2[2])  BY <2>1 DEF R10, R9, HLB, L5
  <2>4. PICK a3 \in hb : a3[1] = e0.eleader /\ a3[2] = e0.eterm
    BY <1>10, <2>1, <2>3, <1>1, ElecOfCanonTerm DEF LB, LB2, LB2one, LB2pos
  <2>5. e0.elog = Sx(a3)  BY <2>3, <2>4 DEF R10, R9, B7, HB, H5, Sx
  <2>6. a1[1] = ProleptorOf(a1[2]) /\ a3[1] = ProleptorOf(a3[2])  BY <2>1, <2>4 DEF R10, R9, B7, HB, H1
  <2>7. a1 = a3  BY <2>1, <2>3, <2>4, <2>6 DEF R10, R9, B7, HB, H3
  <2>8. Typed(Sx(a1)) /\ Typed(a2[2])  BY <2>1, SxTyped DEF R10, R9, HLB, L1
  <2>9. PreP(l1, x1, a2[2])  BY <2>1, <2>3, <2>5, <2>7, <2>8, <1>0, PrePTrans
  <2>10. Pre(l1, a2[2]) /\ Pre(l2, a2[2])  BY <2>1, <2>8, <2>9, <1>5, <1>6
  <2> QED BY <2>10, <2>8, <1>0, PrefixesComparable
<1> QED BY <1>7, <1>8, <1>9, <1>10

=============================================================================
