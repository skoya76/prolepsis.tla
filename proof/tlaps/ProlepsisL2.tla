------------------------------ MODULE ProlepsisL2 ------------------------------
(***************************************************************************)
(* Lemma 8, step 5: retention along a hk record (Claim D, prophecy-free)   *)
(* and the shape of an immediately committed entry's evidence.             *)
(***************************************************************************)
EXTENDS ProlepsisL1

\* server j had, in term t, a log with the entry <x,t>
HasSnap(x, t, j) == \E a \in htl : a[1] = j /\ a[2] = t /\ Has(a[3], x, t)

\* (Min): every election between t and v contains the entry
IHyp(x, t, v) == \A e \in elections : (t < e.eterm /\ e.eterm < v) => Has(e.elog, x, t)

LEMMA DRetain ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, IHyp(x, t, v),
         NEW j \in Server, HasSnap(x, t, j), NEW h \in hk, h[1] = j, t < h[2],
         h[2] < v \/ (h[2] = v /\ \A e \in h[5] : e.eterm # v)
  PROVE  Has(h[3], x, t)
<1>0. R10 /\ LB /\ HKB /\ GFC3 /\ X1  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, GF
<1>1. PICK a \in htl : a[1] = j /\ a[2] = t /\ Has(a[3], x, t)  BY DEF HasSnap
<1>2. a \in h[4]  BY <1>1, <1>0 DEF HKB, HK3
<1>3. x \in 1..Len(a[3])  BY <1>1 DEF Has
<1>4. KeepAt(a[3], x, h[3], h[2], h[5])  BY <1>1, <1>2, <1>3, <1>0 DEF HKB, HK2
<1>5. a[3] \in AL  BY <1>1, <1>0 DEF GFC3
<1>6. CASE PreP(a[3], x, h[3])  BY <1>6, <1>1, HasPreP
<1>7. CASE \E e \in h[5] : a[3][x].term < e.eterm /\ e.eterm <= h[2] /\ ~PreP(a[3], x, e.elog)
  <2>1. PICK e \in h[5] : a[3][x].term < e.eterm /\ e.eterm <= h[2] /\ ~PreP(a[3], x, e.elog)  BY <1>7
  <2>2. e \in elections  BY <2>1, <1>0 DEF HKB, HK1
  <2>3. a[3][x].term = t  BY <1>1 DEF Has
  <2>4. e.eterm \in Nat /\ h[2] \in Nat  BY <2>2, <1>0 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7, HKB, HK1
  <2>5. e.eterm < v
    <3>1. CASE h[2] < v  BY <3>1, <2>1, <2>4, SMT
    <3>2. CASE h[2] = v /\ \A e2 \in h[5] : e2.eterm # v  BY <3>2, <2>1, <2>4, SMT
    <3> QED BY <3>1, <3>2
  <2>6. Has(e.elog, x, t)  BY <2>2, <2>3, <2>5, <2>1, SMT DEF IHyp
  <2>7. e.elog \in AL  BY <2>2, <1>0 DEF X1, X1c
  <2>8. \A k \in 1..x : a[3][k] = e.elog[k]  BY <1>1, <1>5, <2>6, <2>7, <1>0, HasAgree
  <2>9. PreP(a[3], x, e.elog)
    <3>1. x <= Len(e.elog)  BY <2>6 DEF Has
    <3> QED BY <3>1, <2>8 DEF PreP
  <2> QED BY <2>1, <2>9
<1> QED BY <1>4, <1>6, <1>7 DEF KeepAt

\* the evidence of an immediately committed entry: a leader snapshot, plus either a quorum of such
\* snapshots, or the proleptor's snapshot and a superquorum minus it of servers holding the stage entry
LEMMA ICFacts ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, x >= 1, IC(x, t)
  PROVE  \/ \E A \in Quorum : \A j \in A : HasSnap(x, t, j)
         \/ \E p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
               /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
               /\ (B \cup {p}) \in SuperQuorum
               /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
               /\ \E e \in elections : /\ e.eterm = t /\ e.eleader = p /\ Has(e.elog, x, t)
                                        /\ \E b \in hb : b[1] = p /\ b[2] = t
<1>0. PICK e \in elections : e.eterm = t /\ \E lg : /\ Typed(lg) /\ lg \in AL /\ <<t, lg>> \in hl /\ Has(lg, x, t) /\ <<e.eleader, t, lg>> \in htl
  BY WitLeader
<1>0a. PICK lg : Typed(lg) /\ lg \in AL /\ <<t, lg>> \in hl /\ Has(lg, x, t) /\ <<e.eleader, t, lg>> \in htl  BY <1>0
<1>1. e.eleader \in Server  BY <1>0 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
<1>2. HasSnap(x, t, e.eleader)  BY <1>0, <1>0a DEF HasSnap
<1>3. CASE ICa(x, t)
  <2>1. PICK e1 \in elections, sub \in SUBSET Server :
          e1.eterm = t /\ (sub \cup {e1.eleader}) \in Quorum /\ \A j \in sub : \E r \in hm :
              r.mtype = AppendEntriesResponse /\ r.msuccess /\ r.msource = j /\ r.mdest = e1.eleader /\ r.mterm = t /\ r.mmatchIndex >= x
    BY <1>3 DEF ICa
  <2>2. e1 = e  BY <2>1, <1>0 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, LInv, LInv3
  <2>3. PICK lg2 : <<t, lg2>> \in hl /\ Has(lg2, x, t)  BY <1>3 DEF ICa
  <2>4. \A j \in sub : HasSnap(x, t, j)
    <3> SUFFICES ASSUME NEW j \in sub PROVE HasSnap(x, t, j)  OBVIOUS
    <3>1. PICK r \in hm : r.mtype = AppendEntriesResponse /\ r.msuccess /\ r.msource = j /\ r.mdest = e1.eleader /\ r.mterm = t /\ r.mmatchIndex >= x  BY <2>1
    <3>2. PICK a \in htl : a[1] = r.msource /\ a[2] = t /\ Has(a[3], x, t) /\ a[3] \in AL  BY <3>1, <2>3, WitAckA
    <3> QED BY <3>1, <3>2 DEF HasSnap
  <2>5. \A j \in sub \cup {e.eleader} : HasSnap(x, t, j)  BY <2>4, <1>2
  <2> QED BY <2>1, <2>2, <2>5
<1>4. CASE ICb(x, t)
  <2>1. PICK e1 \in elections : e1.eterm = t /\ (\E b \in hb : b[1] = e1.eleader /\ b[2] = t)
          /\ \E se \in stageEntries[e1.eleader] : se.term = t /\ x = se.baseIndex + se.seq
              /\ \E R \in SUBSET Server : (R \cup {e1.eleader}) \in SuperQuorum /\ \A j \in R \ {e1.eleader} : \E r \in hm :
                   r.mtype = AppendStageEntriesResponse /\ r.msource = j /\ r.mdest = e1.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
    BY <1>4 DEF ICb
  <2>2. e1 = e  BY <2>1, <1>0 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, LInv, LInv3
  <2>3. PICK se \in stageEntries[e1.eleader] : se.term = t /\ x = se.baseIndex + se.seq
          /\ \E R \in SUBSET Server : (R \cup {e1.eleader}) \in SuperQuorum /\ \A j \in R \ {e1.eleader} : \E r \in hm :
                   r.mtype = AppendStageEntriesResponse /\ r.msource = j /\ r.mdest = e1.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
    BY <2>1
  <2>4. PICK R \in SUBSET Server : (R \cup {e1.eleader}) \in SuperQuorum /\ \A j \in R \ {e1.eleader} : \E r \in hm :
                   r.mtype = AppendStageEntriesResponse /\ r.msource = j /\ r.mdest = e1.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
    BY <2>3
  <2>5. ProleptorOf(t) = e.eleader
    <3>1. PICK b \in hb : b[1] = e1.eleader /\ b[2] = t  BY <2>1
    <3> QED BY <3>1, <2>2 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, H1
  <2>6. \A j \in R : j # e.eleader => se \in stageEntries[j] /\ ProleptorOf(t) # j
    <3> SUFFICES ASSUME NEW j \in R, j # e.eleader PROVE se \in stageEntries[j] /\ ProleptorOf(t) # j  OBVIOUS
    <3>1. PICK r \in hm : r.mtype = AppendStageEntriesResponse /\ r.msource = j /\ r.mdest = e1.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
      BY <2>4, <2>2
    <3>2. e1.eleader \in Server  BY <1>1, <2>2
    <3> QED BY <3>1, <3>2, <2>3, WitAckB
  <2>7. PICK b \in hb : b[1] = e1.eleader /\ b[2] = t  BY <2>1
  <2>8. Has(e.elog, x, t)  BY <2>2, <2>3, <2>7, <2>1, ICbElog
  <2>9. \E B \in SUBSET Server :
           /\ HasSnap(x, t, e.eleader) /\ ProleptorOf(t) = e.eleader /\ se.term = t /\ x = se.baseIndex + se.seq
           /\ (B \cup {e.eleader}) \in SuperQuorum
           /\ \A j \in B : j # e.eleader => se \in stageEntries[j] /\ ProleptorOf(t) # j
           /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = e.eleader /\ Has(ee.elog, x, t)
                                    /\ \E bb \in hb : bb[1] = e.eleader /\ bb[2] = t
    <3> WITNESS R \in SUBSET Server
    <3> QED BY <1>2, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <1>0
  <2>3a. se \in stageEntries[e.eleader]  BY <2>2, <2>3
  <2>10. \E se2 \in stageEntries[e.eleader] : \E B \in SUBSET Server :
           /\ HasSnap(x, t, e.eleader) /\ ProleptorOf(t) = e.eleader /\ se2.term = t /\ x = se2.baseIndex + se2.seq
           /\ (B \cup {e.eleader}) \in SuperQuorum
           /\ \A j \in B : j # e.eleader => se2 \in stageEntries[j] /\ ProleptorOf(t) # j
           /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = e.eleader /\ Has(ee.elog, x, t)
                                    /\ \E bb \in hb : bb[1] = e.eleader /\ bb[2] = t
    <3>1. PICK B \in SUBSET Server : TRUE  BY <2>9
    <3> USE <2>3a, <2>9
    <3> WITNESS se \in stageEntries[e.eleader]
    <3> QED OBVIOUS
  <2> QED BY <1>1, <2>10
<1> QED BY <1>3, <1>4 DEF IC

=============================================================================
