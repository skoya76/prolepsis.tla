------------------------------ MODULE ProlepsisL4 ------------------------------
(***************************************************************************)
(* Lemma 8, step 7: Claim E (the base log of a stage-quorum term contains  *)
(* the committed entry).                                                   *)
(***************************************************************************)
EXTENDS ProlepsisL3

\* the log recorded when a server accepted a stage entry is the base log of its term
LEMMA AccBase ==
  ASSUME R17, NEW s, NEW c \in hacc, Typed(c[3]), c[3] \in AL,
         Len(c[3]) = s.baseIndex, LastTerm(c[3]) = s.baseTerm,
         NEW b \in hb, b[1] = ProleptorOf(s.term), b[2] = s.term,
         s.baseIndex = Len(b[3]), s.baseTerm = LastTerm(b[3])
  PROVE  Len(c[3]) = Len(b[3]) /\ \A k \in 1..Len(c[3]) : c[3][k] = b[3][k]
<1>0. R10 /\ LB  BY DEF R17, R16, R15, R14, R13, R12, R11, R10
<1>1. Typed(b[3]) /\ b[3] \in AL  BY <1>0 DEF R10, R9, B7, HB, H1, X1, X1a
<1>2. Len(b[3]) \in Nat /\ Len(c[3]) \in Nat  BY <1>1, TypedLen
<1>3. CASE Len(c[3]) = 0  BY <1>3, <1>2
<1>4. CASE Len(c[3]) # 0
  <2>1. Len(c[3]) \in 1..Len(c[3])  BY <1>4, <1>2, SMT
  <2>2. c[3][Len(c[3])].term = b[3][Len(b[3])].term  BY <1>4, <1>2 DEF LastTerm
  <2>3. \A k \in 1..Len(c[3]) : c[3][k] = b[3][k]
    BY <1>0, <1>1, <2>1, <2>2, <1>2, LMCor DEF Has
  <2> QED BY <2>3, <1>2
<1> QED BY <1>3, <1>4

LEMMA EJ1 ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, NEW w \in Nat, x >= 1, t < w, w < v, IHyp(x, t, v),
         NEW j \in Server, HasSnap(x, t, j), NEW s \in stageEntries[j], s.term = w,
         NEW b \in hb, b[2] = w, b[1] = ProleptorOf(w)
  PROVE  Has(b[3], x, t)
<1>0. HKB /\ GF /\ X1  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, GF
<1>1. CASE j = ProleptorOf(w)
  <2>1. PICK h \in hk : h[1] = b[1] /\ h[2] = b[2] /\ h[3] = b[3]  BY <1>0 DEF HKB, HKb
  <2> QED BY <2>1, <1>1, DRetain
<1>2. CASE j # ProleptorOf(w)
  <2>1. PICK c \in hacc, h \in hk : c[1] = j /\ c[2] = s /\ h[1] = j /\ h[2] = s.term /\ h[3] = c[3]
          /\ Typed(c[3]) /\ c[3] \in AL /\ Len(c[3]) = s.baseIndex /\ LastTerm(c[3]) = s.baseTerm
    BY <1>2, <1>0 DEF GF, GFB2
  <2>2. Has(c[3], x, t)  BY <2>1, DRetain
  <2>3. s.baseIndex = Len(b[3]) /\ s.baseTerm = LastTerm(b[3])  BY <1>0 DEF X1, X1g
  <2>4. Len(c[3]) = Len(b[3]) /\ \A k \in 1..Len(c[3]) : c[3][k] = b[3][k]  BY <2>1, <2>3, AccBase
  <2>5. x <= Len(c[3]) /\ c[3][x].term = t  BY <2>2 DEF Has
  <2> QED BY <2>4, <2>5 DEF Has
<1> QED BY <1>1, <1>2

LEMMA EJ2 ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW w \in Nat, x >= 1, t < w,
         \A w2 \in Nat : (t < w2 /\ w2 < w) => CF(x, t, w2),
         NEW e \in elections, e.eterm = t, Has(e.elog, x, t),
         NEW bt \in hb, bt[1] = e.eleader, bt[2] = t,
         NEW se \in stageEntries[e.eleader], se.term = t, x = se.baseIndex + se.seq,
         NEW j \in Server, se \in stageEntries[j], ProleptorOf(t) # j,
         NEW s \in stageEntries[j], s.term = w,
         NEW b \in hb, b[2] = w, b[1] = ProleptorOf(w)
  PROVE  Has(b[3], x, t)
<1>0. HKB /\ GF /\ X1 /\ H1 /\ H3 /\ R10  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, GF
<1>1. se \in PastStageEntries(j, w)  BY DEF PastStageEntries
<1>2. Typed(b[3]) /\ b[3] \in AL /\ \A k \in 1..Len(b[3]) : b[3][k].term < w  BY <1>0 DEF H1, X1, X1a
<1>3. CASE j = ProleptorOf(w)
  <2>1. ProleptorOf(s.term) = j  BY <1>3
  <2>2. PICK b2 \in hb : b2[1] = j /\ b2[2] = s.term /\ \A s2 \in PastStageEntries(j, s.term) : LastLog(b2[3]) \succeq LastLogIfCanonicalized(s2)
    BY <1>0, <2>1 DEF GF, GFB3
  <2>3. b2 = b  BY <2>2, <1>3, <1>0 DEF H3
  <2>4. LastLog(b[3]) \succeq LastLogIfCanonicalized(se)  BY <2>2, <2>3, <1>1
  <2> QED BY <2>4, <1>2, ClaimG
<1>4. CASE j # ProleptorOf(w)
  <2>1. PICK c \in hacc, h \in hk : c[1] = j /\ c[2] = s /\ h[1] = j /\ h[2] = s.term /\ h[3] = c[3]
          /\ Typed(c[3]) /\ c[3] \in AL /\ Len(c[3]) = s.baseIndex /\ LastTerm(c[3]) = s.baseTerm
          /\ \A s2 \in PastStageEntries(j, s.term) : LastLog(c[3]) \succeq LastLogIfCanonicalized(s2)
    BY <1>4, <1>0 DEF GF, GFB2
  <2>2. s.baseIndex = Len(b[3]) /\ s.baseTerm = LastTerm(b[3])  BY <1>0 DEF X1, X1g
  <2>3. Len(c[3]) = Len(b[3]) /\ \A k \in 1..Len(c[3]) : c[3][k] = b[3][k]  BY <2>1, <2>2, AccBase
  <2>4. \A k \in 1..Len(c[3]) : c[3][k].term < w  BY <2>3, <1>2
  <2>5. LastLog(c[3]) \succeq LastLogIfCanonicalized(se)  BY <2>1, <1>1
  <2>6. Has(c[3], x, t)  BY <2>1, <2>4, <2>5, ClaimG
  <2>7. x <= Len(c[3]) /\ c[3][x].term = t  BY <2>6 DEF Has
  <2> QED BY <2>3, <2>7 DEF Has
<1> QED BY <1>3, <1>4

LEMMA ClaimE ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, NEW w \in Nat, x >= 1, t < w, w < v, IHyp(x, t, v), IC(x, t),
         \A w2 \in Nat : (t < w2 /\ w2 < w) => CF(x, t, w2),
         NEW b \in hb, b[2] = w, b[1] = ProleptorOf(w), ProleptorOf(w) \in Server,
         NEW s \in stageEntries[ProleptorOf(w)], s.term = w,
         {k \in Server : s \in stageEntries[k]} \in Quorum
  PROVE  Has(b[3], x, t)
<1> DEFINE T == {k \in Server : s \in stageEntries[k]}
<1>1. \/ \E A \in Quorum : \A j \in A : HasSnap(x, t, j)
      \/ \E p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E e \in elections : /\ e.eterm = t /\ e.eleader = p /\ Has(e.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
  BY ICFacts
<1>2. CASE \E A \in Quorum : \A j \in A : HasSnap(x, t, j)
  <2>1. PICK A \in Quorum : \A j \in A : HasSnap(x, t, j)  BY <1>2
  <2>2. A \cap T # {}  BY <2>1, QuorumIntersect
  <2>3. PICK j \in A \cap T : TRUE  BY <2>2
  <2>4. j \in Server /\ s \in stageEntries[j] /\ HasSnap(x, t, j)  BY <2>1, <2>3
  <2> QED BY <2>4, EJ1
<1>3. CASE \E p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E e \in elections : /\ e.eterm = t /\ e.eleader = p /\ Has(e.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
  <2>1. PICK p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E e \in elections : /\ e.eterm = t /\ e.eleader = p /\ Has(e.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
    BY <1>3
  <2>2. PICK se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E e \in elections : /\ e.eterm = t /\ e.eleader = p /\ Has(e.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
    BY <2>1
  <2>3. PICK B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E e \in elections : /\ e.eterm = t /\ e.eleader = p /\ Has(e.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
    BY <2>2
  <2>4. PICK e \in elections : e.eterm = t /\ e.eleader = p /\ Has(e.elog, x, t) /\ \E bb \in hb : bb[1] = p /\ bb[2] = t  BY <2>3
  <2>5. PICK bt \in hb : bt[1] = p /\ bt[2] = t  BY <2>4
  <2>6. (B \cup {p}) \in Quorum  BY <2>3, SuperQuorumIsQuorum
  <2>7. (B \cup {p}) \cap T # {}  BY <2>6, QuorumIntersect
  <2>8. PICK j \in (B \cup {p}) \cap T : TRUE  BY <2>7
  <2>9. j \in Server /\ s \in stageEntries[j]  BY <2>8
  <2>10. CASE j = p  BY <2>10, <2>9, <2>3, EJ1
  <2>11. CASE j # p
    <3>1. j \in B  BY <2>8, <2>11
    <3>2. se \in stageEntries[j] /\ ProleptorOf(t) # j  BY <3>1, <2>11, <2>3
    <3> QED BY <3>2, <2>9, <2>4, <2>5, <2>3, <2>2, EJ2
  <2> QED BY <2>10, <2>11
<1> QED BY <1>1, <1>2, <1>3

=============================================================================
