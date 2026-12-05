------------------------------ MODULE ProlepsisL7 ------------------------------
(***************************************************************************)
(* Lemma 8, step 10: the voter argument (Case 1 of main.tex).              *)
(***************************************************************************)
EXTENDS ProlepsisL6

LEMMA VoterHas ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, t < v, IC(x, t), IHyp(x, t, v),
         NEW L \in AL, Typed(L), \A k \in 1..Len(L) : L[k].term < v,
         NEW j \in Server, HasSnap(x, t, j), NEW rec \in hv, rec[1].msource = j, rec[1].mterm = v,
         LogOkLast(L, rec[2])
  PROVE  Has(L, x, t)
<1>0. HKB /\ GF /\ R10 /\ LB /\ RQB  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, GF
<1>1. Typed(rec[2]) /\ <<rec[1].msource, rec[1].mterm, rec[2]>> \in htl  BY <1>0 DEF RQB, HVB
<1>2. rec[2] \in AL  BY <1>1, <1>0 DEF GF, GFC3
<1>3. PICK h \in hk : h[1] = rec[1].msource /\ h[2] = rec[1].mterm /\ h[3] = rec[2] /\ \A e \in h[5] : e.eterm # rec[1].mterm
  BY <1>0 DEF HKB, HKv
<1>4. Has(rec[2], x, t)  BY <1>3, DRetain
<1>5. \A w \in Nat : (t < w /\ w < v) => CF(x, t, w)  BY CFAll
<1>6. Len(L) \in Nat /\ Len(rec[2]) \in Nat  BY <1>1, TypedLen
<1>7. x <= Len(rec[2]) /\ rec[2][x].term = t  BY <1>4 DEF Has
<1>8. Mono(rec[2])  BY <1>2, <1>0 DEF GF, GFD
<1>8a. LastTerm(rec[2]) \in Nat
  <2>1. CASE Len(rec[2]) = 0  BY <2>1 DEF LastTerm
  <2>2. CASE Len(rec[2]) # 0
    <3>1. Len(rec[2]) \in 1..Len(rec[2])  BY <1>6, <2>2, SMT
    <3>2. Ent(rec[2][Len(rec[2])])  BY <3>1, <1>1 DEF Typed
    <3> QED BY <3>2, <2>2 DEF LastTerm, Ent
  <2> QED BY <2>1, <2>2
<1>9. t <= LastTerm(rec[2])
  <2>1. Len(rec[2]) \in 1..Len(rec[2])  BY <1>6, <1>7, SMT
  <2>2. rec[2][x].term <= rec[2][Len(rec[2])].term  BY <1>7, <1>8, <1>6 DEF Mono
  <2> QED BY <2>2, <1>7, <1>6 DEF LastTerm
<1>10. CASE LastTerm(L) > LastTerm(rec[2])
  <2>1. Len(L) >= 1
    <3> SUFFICES ASSUME Len(L) = 0 PROVE FALSE  BY <1>6, SMT
    <3>1. LastTerm(L) = 0  BY DEF LastTerm
    <3> QED BY <3>1, <1>10, <1>8a, SMT
  <2>2. L[Len(L)].term = LastTerm(L) /\ L[Len(L)].term < v  BY <2>1, <1>6 DEF LastTerm
  <2>3. LastTerm(L) \in Nat  BY <2>2, <2>1, <1>6 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I1, Typed, Ent
  <2>4. t < LastTerm(L)  BY <1>9, <1>10, <2>3, <1>8a, SMT
  <2>5. CF(x, t, LastTerm(L))  BY <2>2, <2>3, <2>4, <1>5, SMT
  <2> QED BY <2>1, <2>2, <2>5 DEF CF
<1>11. CASE LastTerm(L) = LastTerm(rec[2]) /\ Len(L) >= Len(rec[2])
  <2>1. Len(rec[2]) >= 1  BY <1>7, <1>6, SMT
  <2>2. Len(L) >= 1  BY <1>11, <2>1, <1>6, SMT
  <2>3. L[Len(L)].term = rec[2][Len(rec[2])].term  BY <1>11, <2>1, <2>2 DEF LastTerm
  <2>4. Pre(rec[2], L) \/ Pre(L, rec[2])  BY <2>2, <2>1, <2>3, <1>2, <1>0, LMc DEF R10
  <2>5. Pre(rec[2], L)
    <3>1. CASE Pre(rec[2], L)  BY <3>1
    <3>2. CASE Pre(L, rec[2])
      <4>1. Len(L) = Len(rec[2])  BY <3>2, <1>11, <1>6, SMT DEF Pre
      <4>2. \A k \in 1..Len(rec[2]) : rec[2][k] = L[k]  BY <3>2, <4>1 DEF Pre
      <4> QED BY <4>1, <4>2, <1>6 DEF Pre
    <3> QED BY <2>4, <3>1, <3>2
  <2> QED BY <2>5, <1>4, <1>1, HasPre
<1> QED BY <1>10, <1>11 DEF LogOkLast

\* the grants counted for an election
LEMMA CountedGrant ==
  ASSUME R17, NEW e \in elections, NEW j \in e.evotes
  PROVE  \E rec \in hv : /\ rec[1].msource = j /\ rec[1].mdest = e.eleader /\ rec[1].mterm = e.eterm
                         /\ ((\E a \in hc : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestVoteResponse)
                         /\ ((\E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestLeadershipResponse)
BY DEF R17, R16, R15, R14, R13, RQB, HV7

LEMMA ProlHasL ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, t < v, IC(x, t), IHyp(x, t, v),
         NEW e \in elections, e.eterm = v, NEW b \in hb, b[1] = e.eleader, b[2] = v
  PROVE  Has(b[3], x, t)
<1>0. HKB /\ GF /\ R10 /\ LB /\ RQB /\ H1 /\ H3  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, GF
<1>1. Typed(b[3]) /\ b[3] \in AL /\ \A k \in 1..Len(b[3]) : b[3][k].term < v  BY <1>0 DEF H1, R10, X1, X1a
<1>2. e.evotes \in Quorum /\ e.evotes \subseteq Server  BY <1>0 DEF GF, GFA2, Quorum
<1>3. \A j \in e.evotes : \E rec \in hv : /\ rec[1].msource = j /\ rec[1].mterm = v /\ LogOkLast(b[3], rec[2])
                                         /\ IsLastLogReadyForNewStage(LastLog(b[3]), PastStageEntries(j, v))
  <2> SUFFICES ASSUME NEW j \in e.evotes
               PROVE  \E rec \in hv : /\ rec[1].msource = j /\ rec[1].mterm = v /\ LogOkLast(b[3], rec[2])
                                      /\ IsLastLogReadyForNewStage(LastLog(b[3]), PastStageEntries(j, v))
    OBVIOUS
  <2>1. PICK rec \in hv : rec[1].msource = j /\ rec[1].mdest = e.eleader /\ rec[1].mterm = e.eterm
                          /\ rec[1].mtype = RequestLeadershipResponse
    BY CountedGrant
  <2>2. PICK a \in hb : a[1] = rec[1].mdest /\ a[2] = rec[1].mterm /\ ProleptorOf(a[2]) = a[1] /\ LogOkLast(a[3], rec[2])
                         /\ IsLastLogReadyForNewStage(LastLog(a[3]), PastStageEntries(rec[1].msource, rec[1].mterm))
    BY <2>1, <1>0 DEF RQB, HVB
  <2>3. a = b  BY <2>1, <2>2, <1>0 DEF H3
  <2> QED BY <2>1, <2>2, <2>3
<1>4. CASE \E A \in Quorum : \A j \in A : HasSnap(x, t, j)
  <2>1. PICK A \in Quorum : \A j \in A : HasSnap(x, t, j)  BY <1>4
  <2>2. A \cap e.evotes # {}  BY <2>1, <1>2, QuorumIntersect
  <2>3. PICK j \in A \cap e.evotes : TRUE  BY <2>2
  <2>4. j \in Server /\ HasSnap(x, t, j)  BY <2>1, <2>3, <1>2
  <2>5. PICK rec \in hv : rec[1].msource = j /\ rec[1].mterm = v /\ LogOkLast(b[3], rec[2])  BY <2>3, <1>3
  <2> QED BY <2>4, <2>5, <1>1, VoterHas
<1>5. CASE \E p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                      /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
  <2>1. PICK p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                      /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
    BY <1>5
  <2>2. PICK se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                      /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
    BY <2>1
  <2>3. PICK B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                      /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
    BY <2>2
  <2>4. CASE p \in e.evotes
    <3>1. PICK rec \in hv : rec[1].msource = p /\ rec[1].mterm = v /\ LogOkLast(b[3], rec[2])  BY <2>4, <1>3
    <3> QED BY <3>1, <2>3, <1>1, VoterHas
  <2>5. CASE p \notin e.evotes
    <3>1. (e.evotes \cap ((B \cup {p}) \ {p})) \cup {p} \in Quorum  BY <2>5, <2>3, <1>2, Case2
    <3>2. e.evotes \cap ((B \cup {p}) \ {p}) # {}
      <4> SUFFICES ASSUME e.evotes \cap ((B \cup {p}) \ {p}) = {} PROVE FALSE  OBVIOUS
      <4>1. {p} \in Quorum  BY <3>1
      <4>2. {p} \cap e.evotes # {}  BY <4>1, <1>2, QuorumIntersect
      <4> QED BY <4>2, <2>5
    <3>3. PICK j \in e.evotes \cap ((B \cup {p}) \ {p}) : TRUE  BY <3>2
    <3>4. j \in B /\ j # p /\ j \in Server  BY <3>3, <1>2
    <3>5. se \in stageEntries[j] /\ ProleptorOf(t) # j  BY <3>4, <2>3
    <3>6. PICK rec \in hv : /\ rec[1].msource = j /\ rec[1].mterm = v /\ LogOkLast(b[3], rec[2])
                            /\ IsLastLogReadyForNewStage(LastLog(b[3]), PastStageEntries(j, v))
      BY <3>3, <1>3
    <3>7. se \in PastStageEntries(j, v)  BY <3>5, <2>3 DEF PastStageEntries
    <3>8. LastLog(b[3]) \succeq LastLogIfCanonicalized(se)  BY <3>6, <3>7 DEF IsLastLogReadyForNewStage
    <3>9. PICK ee \in elections : ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t) /\ \E bb \in hb : bb[1] = p /\ bb[2] = t  BY <2>3
    <3>10. PICK bt \in hb : bt[1] = p /\ bt[2] = t  BY <3>9
    <3>11. \A w \in Nat : (t < w /\ w < v) => CF(x, t, w)  BY CFAll
    <3> QED BY <3>8, <3>9, <3>10, <3>11, <2>3, <2>2, <1>1, ClaimG
  <2> QED BY <2>4, <2>5
<1> QED BY <1>4, <1>5, ICFacts

=============================================================================
