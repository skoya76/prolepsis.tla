------------------------------ MODULE ProlepsisL9 ------------------------------
(***************************************************************************)
(* Lemma 8, step 12: Lemma 8 for candidate elections.                      *)
(***************************************************************************)
EXTENDS ProlepsisL8

LEMMA LastLogEndRec ==
  ASSUME NEW l, Typed(l)
  PROVE  LastLog(l) \in EndRec
<1>1. Len(l) \in Nat  BY TypedLen
<1>2. CASE Len(l) = 0  BY <1>2, <1>1 DEF LastLog, LastTerm, EndRec
<1>3. CASE Len(l) # 0
  <2>1. Len(l) \in 1..Len(l)  BY <1>1, <1>3, SMT
  <2>2. Ent(l[Len(l)])  BY <2>1 DEF Typed
  <2> QED BY <2>2, <1>1, <1>3 DEF LastLog, LastTerm, EndRec, Ent
<1> QED BY <1>2, <1>3

\* an entry of Z is held by a quorum of servers
LEMMA ZHolders ==
  ASSUME R17, NEW VS, HVS(VS), NEW s \in ZOfVS(VS)
  PROVE  /\ ProleptorOf(s.term) \in Server /\ s \in stageEntries[ProleptorOf(s.term)]
         /\ {k \in Server : s \in stageEntries[k]} \in Quorum
<1>0. KB  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>1. ({j \in Server : s \in VS[j]} \cup {ProleptorOf(s.term)}) \in Quorum  BY DEF ZOfVS
<1>2. PICK j0 \in Server : s \in VS[j0]  BY DEF ZOfVS
<1>3. s \in stageEntries[j0]  BY <1>2 DEF HVS
<1>4. ProleptorOf(s.term) \in Server /\ s \in stageEntries[ProleptorOf(s.term)]  BY <1>3, <1>0 DEF KB, K2
<1>5. ({j \in Server : s \in VS[j]} \cup {ProleptorOf(s.term)}) \subseteq {k \in Server : s \in stageEntries[k]}
  BY <1>4 DEF HVS
<1>6. {k \in Server : s \in stageEntries[k]} \subseteq Server  OBVIOUS
<1> QED BY <1>1, <1>4, <1>5, <1>6, QuorumSuperset

LEMMA CandPhaseI ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, t < v, IC(x, t), IHyp(x, t, v),
         NEW e \in elections, e.eterm = v, NEW a \in hc, a[1] = e.eleader, a[2] = v,
         NEW j \in e.evotes, HasSnap(x, t, j)
  PROVE  Has(a[3], x, t)
<1>0. HCB /\ RQB /\ R10  BY DEF R17, R16, R15, R14, R13, R12, R11, R10
<1>1. Typed(a[3]) /\ a[3] \in AL /\ \A k \in 1..Len(a[3]) : a[3][k].term < v  BY <1>0 DEF HCB, HC2
<1>2. j \in Server  BY DEF R17, GF, GFA2, Quorum
<1>3. PICK rec \in hv : /\ rec[1].msource = j /\ rec[1].mdest = e.eleader /\ rec[1].mterm = e.eterm
                        /\ rec[1].mtype = RequestVoteResponse
  BY CountedGrant
<1>4. PICK a2 \in hc : a2[1] = rec[1].mdest /\ a2[2] = rec[1].mterm /\ LogOkLast(a2[3], rec[2])  BY <1>3, <1>0 DEF RQB, HVB
<1>5. a2 = a  BY <1>3, <1>4, <1>0 DEF HCB, HC3
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, VoterHas

LEMMA CandElog ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, t < v, IC(x, t), IHyp(x, t, v),
         NEW e \in elections, e.eterm = v, NEW a \in hc, a[1] = e.eleader, a[2] = v
  PROVE  Has(e.elog, x, t)
<1>0. HCB /\ RQB /\ R10 /\ LB /\ GF /\ KB /\ B7 /\ HB  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>1. PICK a0 \in hc, z \in hz : a0[1] = e.eleader /\ a0[2] = e.eterm /\ z[1] = e.eleader /\ z[2] = e.eterm
          /\ IsLogReadyForLeadership(a0[3], ZOfVS(z[3])) /\ e.elog = Canonicalize(a0[3], ZOfVS(z[3]))
  BY <1>0 DEF GF, GFA3
<1>2. a0 = a  BY <1>1, <1>0 DEF HCB, HC3
<1>3. Typed(a[3]) /\ a[3] \in AL /\ \A k \in 1..Len(a[3]) : a[3][k].term < v  BY <1>0 DEF HCB, HC2
<1>4. HVS(z[3]) /\ z[2] = v /\ \A j \in Server : \A s \in z[3][j] : s.term < v
  BY <1>0, <1>1 DEF GF, GFA5, HVS
<1>4a. HVS(z[3])  BY <1>4
<1> DEFINE L == a[3]
<1> DEFINE Z == ZOfVS(z[3])
<1>5. e.elog \in AL /\ Typed(e.elog)  BY <1>0 DEF R10, X1, X1c, R17, R16, R15, R14, R13, R12, R11, R9, B7, IT, ITb, I7
<1>6. e.evotes \in Quorum /\ e.evotes \subseteq Server  BY <1>0 DEF GF, GFA2, Quorum
<1>7. \A w \in Nat : (t < w /\ w < v) => CF(x, t, w)  BY CFAll
\* phase: either Has(L), or an entry se of term t held by Z with ICb data
<1>8. \/ Has(L, x, t)
      \/ /\ \E se \in Z : se.term = t /\ x = se.baseIndex + se.seq
         /\ \E ee \in elections : /\ ee.eterm = t /\ Has(ee.elog, x, t)
                                  /\ \E bt \in hb : bt[1] = ee.eleader /\ bt[2] = t
                                  /\ \E se2 \in stageEntries[ee.eleader] : se2.term = t /\ x = se2.baseIndex + se2.seq
  <2>1. CASE \E A \in Quorum : \A j \in A : HasSnap(x, t, j)
    <3>1. PICK A \in Quorum : \A j \in A : HasSnap(x, t, j)  BY <2>1
    <3>2. A \cap e.evotes # {}  BY <3>1, <1>6, QuorumIntersect
    <3>3. PICK j \in A \cap e.evotes : TRUE  BY <3>2
    <3> QED BY <3>1, <3>3, CandPhaseI
  <2>2. CASE \E p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
    <3>1. PICK p \in Server : \E se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
      BY <2>2
    <3>2. PICK se \in stageEntries[p] : \E B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
      BY <3>1
    <3>3. PICK B \in SUBSET Server :
            /\ HasSnap(x, t, p) /\ ProleptorOf(t) = p /\ se.term = t /\ x = se.baseIndex + se.seq
            /\ (B \cup {p}) \in SuperQuorum
            /\ \A j \in B : j # p => se \in stageEntries[j] /\ ProleptorOf(t) # j
            /\ \E ee \in elections : /\ ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t)
                                     /\ \E bb \in hb : bb[1] = p /\ bb[2] = t
      BY <3>2
    <3>4. PICK ee \in elections : ee.eterm = t /\ ee.eleader = p /\ Has(ee.elog, x, t) /\ \E bb \in hb : bb[1] = p /\ bb[2] = t  BY <3>3
    <3>5. PICK bt \in hb : bt[1] = p /\ bt[2] = t  BY <3>4
    <3>6. CASE p \in e.evotes  BY <3>6, <3>3, <1>0, CandPhaseI
    <3>7. CASE p \notin e.evotes
      <4>1. (e.evotes \cap ((B \cup {p}) \ {p})) \cup {p} \in Quorum  BY <3>7, <3>3, <1>6, Case2
      <4>2. PICK jj \in e.evotes \cap ((B \cup {p}) \ {p}) : TRUE
        <5> SUFFICES ASSUME e.evotes \cap ((B \cup {p}) \ {p}) = {} PROVE FALSE  OBVIOUS
        <5>1. {p} \in Quorum  BY <4>1
        <5>2. {p} \cap e.evotes # {}  BY <5>1, <1>6, QuorumIntersect
        <5> QED BY <5>2, <3>7
      <4>3. se \in stageEntries[p]  OBVIOUS
      <4>4. \A j \in e.evotes \cap ((B \cup {p}) \ {p}) : se \in z[3][j]
        <5> SUFFICES ASSUME NEW j \in e.evotes \cap ((B \cup {p}) \ {p}) PROVE se \in z[3][j]  OBVIOUS
        <5>1. j \in B /\ j # p /\ j \in Server  BY <1>6
        <5>2. se \in stageEntries[j] /\ ProleptorOf(t) # j  BY <5>1, <3>3
        <5>3. se \in PastStageEntries(j, v)  BY <5>2, <3>3 DEF PastStageEntries
        <5>4. PastStageEntries(j, e.eterm) \subseteq z[3][j]
          BY <5>1, <1>1, <1>0, <1>3 DEF GF, GFA4
        <5> QED BY <5>3, <5>4
      <4>5. ({j \in Server : se \in z[3][j]} \cup {ProleptorOf(se.term)}) \in Quorum
        <5>1. (e.evotes \cap ((B \cup {p}) \ {p})) \cup {p} \subseteq ({j \in Server : se \in z[3][j]} \cup {ProleptorOf(se.term)})
          BY <4>4, <1>6, <3>3
        <5>2. ({j \in Server : se \in z[3][j]} \cup {ProleptorOf(se.term)}) \subseteq Server  BY <3>3
        <5> QED BY <4>1, <5>1, <5>2, QuorumSuperset
      <4>6. se \in Z  BY <4>4, <4>2, <4>5, <1>6 DEF ZOfVS
      <4> QED BY <4>6, <3>3, <3>4, <3>5, <3>2
    <3> QED BY <3>6, <3>7
  <2> QED BY <2>1, <2>2, ICFacts
<1>9. e.elog = Canonicalize(L, Z)  BY <1>1, <1>2
<1>12. \A s \in Z : \E k \in Server : s \in stageEntries[k]
  <2> SUFFICES ASSUME NEW s \in Z PROVE \E k \in Server : s \in stageEntries[k]  OBVIOUS
  <2>1. PICK j \in Server : s \in z[3][j]  BY DEF ZOfVS
  <2> QED BY <2>1, <1>4 DEF HVS
<1>13. \A k \in Server : \A en \in stageEntries[k] : StgOK(en)  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I3
<1>10. CASE ~IsLogBehindStages(L, Z)
  <2>1. e.elog = L  BY <1>9, <1>10 DEF Canonicalize
  <2>2. Has(L, x, t)
    <3>1. CASE Has(L, x, t)  BY <3>1
    <3>2. CASE ~Has(L, x, t)
      <4>1. PICK se \in Z : se.term = t /\ x = se.baseIndex + se.seq  BY <1>8, <3>2
      <4>2. PICK ee \in elections : ee.eterm = t /\ Has(ee.elog, x, t) /\ (\E bt \in hb : bt[1] = ee.eleader /\ bt[2] = t)
                                    /\ \E se2 \in stageEntries[ee.eleader] : se2.term = t /\ x = se2.baseIndex + se2.seq
        BY <1>8, <3>2
      <4>3. PICK bt \in hb : bt[1] = ee.eleader /\ bt[2] = t  BY <4>2
      <4>4. PICK se2 \in stageEntries[ee.eleader] : se2.term = t /\ x = se2.baseIndex + se2.seq  BY <4>2
      <4>4a. ee.eleader \in Server  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
      <4>5. StgSet(Z) /\ BoundOK(Z) /\ Z # {}  BY <1>4, <4>1, ZBoundV DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7
      <4>6. LastLog(L) \succeq LastLogIfCanonicalized(LatestStageEntry(Z))  BY <1>10, <4>5 DEF IsLogBehindStages
      <4>7. LatestStageEntry(Z) \in Z /\ (\A e2 \in Z : e2.term <= LatestStageEntry(Z).term)
            /\ (\A e2 \in Z : e2.term = LatestStageEntry(Z).term => e2.seq <= LatestStageEntry(Z).seq)
        BY <4>5, LatestProps
      <4>8. PICK k1 \in Server : se \in stageEntries[k1]  BY <4>1, <1>12
      <4>9. PICK k2 \in Server : LatestStageEntry(Z) \in stageEntries[k2]  BY <4>7, <1>12
      <4>10. se = se2
        <5>1. se.baseIndex = se2.baseIndex  BY <4>8, <4>4, <4>4a, <4>1, <1>0, StageSameBase
        <5>2. se.seq \in Nat /\ se2.seq \in Nat /\ se.baseIndex \in Nat
          BY <4>8, <4>4, <4>4a, <1>13 DEF StgOK
        <5>3. se.seq = se2.seq  BY <5>1, <5>2, <4>1, <4>4, SMT
        <5> QED BY <5>3, <4>1, <4>4, <4>4a, <4>8, <1>0, StageUnique
      <4>11. LastLogIfCanonicalized(LatestStageEntry(Z)) \succeq LastLogIfCanonicalized(se)
        <5>1. LatestStageEntry(Z).term \in Nat /\ LatestStageEntry(Z).baseIndex \in Nat /\ LatestStageEntry(Z).seq \in Nat
              /\ se.term \in Nat /\ se.baseIndex \in Nat /\ se.seq \in Nat
          BY <4>8, <4>9, <1>13 DEF StgOK
        <5>2. LatestStageEntry(Z).term > se.term \/ (LatestStageEntry(Z).term = se.term /\ LatestStageEntry(Z).baseIndex = se.baseIndex /\ LatestStageEntry(Z).seq >= se.seq)
          <6>1. se.term <= LatestStageEntry(Z).term  BY <4>7, <4>1
          <6>2. CASE se.term = LatestStageEntry(Z).term
            <7>1. LatestStageEntry(Z).baseIndex = se.baseIndex  BY <6>2, <4>8, <4>9, <1>0, StageSameBase
            <7>2. se.seq <= LatestStageEntry(Z).seq  BY <6>2, <4>7, <4>1
            <7> QED BY <6>2, <7>1, <7>2
          <6> QED BY <6>1, <6>2, <5>1, SMT
        <5> QED BY <5>1, <5>2, LastLogIfCanonicalizedMono
      <4>12. LastLog(L) \succeq LastLogIfCanonicalized(se)
        <5>1. LastLog(L) \in EndRec /\ LastLogIfCanonicalized(LatestStageEntry(Z)) \in EndRec /\ LastLogIfCanonicalized(se) \in EndRec
          <6>1. LastLog(L) \in EndRec  BY <1>3, LastLogEndRec
          <6>2. LatestStageEntry(Z).term \in Nat /\ LatestStageEntry(Z).baseIndex \in Nat /\ LatestStageEntry(Z).seq \in Nat
                /\ se.term \in Nat /\ se.baseIndex \in Nat /\ se.seq \in Nat
            BY <4>8, <4>9, <1>13 DEF StgOK
          <6> QED BY <6>1, <6>2, LastLogIfCanonicalizedType
        <5> QED BY <5>1, <4>6, <4>11, SucceqTrans
      <4>13. \A k \in 1..Len(L) : L[k].term < v  BY <1>3
      <4> QED BY <4>12, <4>2, <4>3, <4>4, <4>10, <1>7, <1>3, ClaimG
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1>11. CASE IsLogBehindStages(L, Z)
  <2>1. L \in AL /\ Typed(L)  BY <1>3
  <2>2. IsLogReadyForLeadership(L, Z)  BY <1>1, <1>2
  <2>3a. /\ LatestStageEntry(Z) \in Z /\ MaxStageEntrySeq(Z, LatestStageEntry(Z).term) = LatestStageEntry(Z).seq
        /\ LatestStageEntry(Z).seq >= 1
        /\ (\A e2 \in Z : e2.term <= LatestStageEntry(Z).term)
        /\ (\A e2 \in Z : e2.term = LatestStageEntry(Z).term => e2.seq <= LatestStageEntry(Z).seq)
        /\ LatestStageEntry(Z).baseIndex <= Len(L)
        /\ Typed(Canonicalize(L, Z)) /\ Len(Canonicalize(L, Z)) = LatestStageEntry(Z).baseIndex + LatestStageEntry(Z).seq
        /\ (\A n \in 1..LatestStageEntry(Z).seq : Canonicalize(L, Z)[LatestStageEntry(Z).baseIndex + n].term = LatestStageEntry(Z).term
                                                 /\ Canonicalize(L, Z)[LatestStageEntry(Z).baseIndex + n].canonicalized)
        /\ \E bb \in hb : /\ bb[1] = ProleptorOf(LatestStageEntry(Z).term) /\ bb[2] = LatestStageEntry(Z).term
                           /\ Len(bb[3]) = LatestStageEntry(Z).baseIndex
                           /\ (\A n \in 1..LatestStageEntry(Z).baseIndex : Canonicalize(L, Z)[n] = bb[3][n])
    BY <2>1, <2>2, <1>4a, <1>11, CandBehind
  <2>3. /\ LatestStageEntry(Z) \in Z /\ MaxStageEntrySeq(Z, LatestStageEntry(Z).term) = LatestStageEntry(Z).seq
        /\ LatestStageEntry(Z).seq >= 1
        /\ (\A e2 \in Z : e2.term <= LatestStageEntry(Z).term)
        /\ (\A e2 \in Z : e2.term = LatestStageEntry(Z).term => e2.seq <= LatestStageEntry(Z).seq)
        /\ LatestStageEntry(Z).baseIndex <= Len(L)
        /\ Typed(e.elog) /\ Len(e.elog) = LatestStageEntry(Z).baseIndex + LatestStageEntry(Z).seq
        /\ (\A n \in 1..LatestStageEntry(Z).seq : e.elog[LatestStageEntry(Z).baseIndex + n].term = LatestStageEntry(Z).term
                                                 /\ e.elog[LatestStageEntry(Z).baseIndex + n].canonicalized)
        /\ \E bb \in hb : /\ bb[1] = ProleptorOf(LatestStageEntry(Z).term) /\ bb[2] = LatestStageEntry(Z).term
                           /\ Len(bb[3]) = LatestStageEntry(Z).baseIndex
                           /\ (\A n \in 1..LatestStageEntry(Z).baseIndex : e.elog[n] = bb[3][n])
    BY <2>3a, <1>9
  <2>4. PICK lat : lat = LatestStageEntry(Z)  OBVIOUS
  <2>5. lat \in Z /\ lat.seq >= 1 /\ (\A e2 \in Z : e2.term <= lat.term) /\ (\A e2 \in Z : e2.term = lat.term => e2.seq <= lat.seq)
        /\ Typed(e.elog) /\ Len(e.elog) = lat.baseIndex + lat.seq
        /\ (\A n \in 1..lat.seq : e.elog[lat.baseIndex + n].term = lat.term /\ e.elog[lat.baseIndex + n].canonicalized)
    BY <2>3, <2>4
  <2>6. PICK bb \in hb : bb[1] = ProleptorOf(lat.term) /\ bb[2] = lat.term /\ Len(bb[3]) = lat.baseIndex
                          /\ \A n \in 1..lat.baseIndex : e.elog[n] = bb[3][n]
    BY <2>3, <2>4
  <2>7. lat.term < v /\ lat.term \in Nat /\ lat.baseIndex \in Nat /\ lat.seq \in Nat
    <3>1. PICK j \in Server : lat \in z[3][j]  BY <2>5 DEF ZOfVS
    <3>2. lat.term < z[2]  BY <3>1, <1>0, <1>1 DEF GF, GFA5
    <3>3. StgOK(lat)  BY <3>1, <1>4, <1>13 DEF HVS
    <3> QED BY <3>2, <3>3, <1>4 DEF StgOK
  <2>8. Typed(bb[3]) /\ Len(bb[3]) \in Nat  BY <2>6, <1>0, TypedLen DEF HB, H1
  <2>9. Len(e.elog) \in Nat  BY <2>5, TypedLen
  <2>E. t < lat.term => Has(e.elog, x, t)
    <3> SUFFICES ASSUME t < lat.term PROVE Has(e.elog, x, t)  OBVIOUS
    <3>1. ProleptorOf(lat.term) \in Server /\ lat \in stageEntries[ProleptorOf(lat.term)]
          /\ {k \in Server : lat \in stageEntries[k]} \in Quorum
      BY <2>5, <1>4, ZHolders
    <3>2. \A w2 \in Nat : (t < w2 /\ w2 < lat.term) => CF(x, t, w2)  BY <1>7, <2>7
    <3>3. Has(bb[3], x, t)  BY <3>1, <3>2, <2>6, <2>7, ClaimE
    <3>4. x <= Len(bb[3]) /\ bb[3][x].term = t  BY <3>3 DEF Has
    <3>5. x \in 1..Len(bb[3]) /\ e.elog[x] = bb[3][x] /\ x <= Len(e.elog)  BY <3>4, <2>6, <2>5, <2>7, <2>8, <2>9, SMT
    <3> QED BY <3>4, <3>5 DEF Has
  <2>10. CASE Has(L, x, t)
    <3>1. IsLogBehindStages(L, Z)  BY <1>11
    <3>2. ~(LastLog(L) \succeq LastLogIfCanonicalized(lat))  BY <3>1, <2>4 DEF IsLogBehindStages
    <3>3. Len(L) \in Nat /\ Mono(L)  BY <1>3, TypedLen, <1>0 DEF GF, GFD
    <3>4. t <= LastTerm(L)
      <4>1. x <= Len(L) /\ L[x].term = t  BY <2>10 DEF Has
      <4>2. L[x].term <= L[Len(L)].term  BY <4>1, <3>3 DEF Mono
      <4> QED BY <4>2, <4>1, <3>3 DEF LastTerm
    <3>5. LastTerm(L) \in Nat
      <4>1. CASE Len(L) = 0  BY <4>1 DEF LastTerm
      <4>2. CASE Len(L) # 0
        <5>1. Len(L) \in 1..Len(L)  BY <3>3, <4>2, SMT
        <5>2. Ent(L[Len(L)])  BY <5>1, <1>3 DEF Typed
        <5> QED BY <5>2, <4>2 DEF LastTerm, Ent
      <4> QED BY <4>1, <4>2
    <3>6. LastTerm(L) <= lat.term
      <4> SUFFICES ASSUME LastTerm(L) > lat.term PROVE FALSE  BY <3>5, <2>7, SMT
      <4>1. LastLog(L).term = LastTerm(L) /\ LastLogIfCanonicalized(lat).term = lat.term  BY DEF LastLog, LastLogIfCanonicalized
      <4> QED BY <3>2, <4>1 DEF \succeq
    <3>7. CASE LastTerm(L) < lat.term  BY <3>7, <3>4, <3>5, <2>7, <2>E, SMT
    <3>8. CASE LastTerm(L) = lat.term
      <4>1. Len(L) >= 1
        <5> SUFFICES ASSUME Len(L) = 0 PROVE FALSE  BY <3>3, SMT
        <5>1. LastTerm(L) = 0  BY DEF LastTerm
        <5>2. lat.term >= 1
          <6>1. lat.baseTerm < lat.term /\ lat.baseTerm \in Nat  BY <2>5, <1>12, <1>13, <1>0 DEF KB, K1, StgOK
          <6> QED BY <6>1, <2>7, SMT
        <5> QED BY <5>1, <5>2, <3>8, SMT
      <4>2. L[Len(L)].term = lat.term  BY <3>8, <4>1 DEF LastTerm
      <4>3. Len(L) < lat.baseIndex + lat.seq
        <5> SUFFICES ASSUME ~(Len(L) < lat.baseIndex + lat.seq) PROVE FALSE  OBVIOUS
        <5>1. LastLog(L).term = lat.term /\ LastLog(L).index = Len(L)
          BY <3>8, <4>1 DEF LastLog, LastTerm
        <5>2. LastLogIfCanonicalized(lat) = [term |-> lat.term, index |-> lat.baseIndex + lat.seq]
          BY DEF LastLogIfCanonicalized
        <5>3. lat.baseIndex + lat.seq \in Nat  BY <2>7, <2>5, SMT
        <5>4. LastLog(L) \succeq LastLogIfCanonicalized(lat)
          BY <5>1, <5>2, <5>3, <3>3 DEF \succeq
        <5> QED BY <5>4, <3>2
      <4>4. e.elog[lat.baseIndex + lat.seq].term = lat.term  BY <2>5, <2>7
      <4>5. Len(e.elog) >= 1 /\ e.elog[Len(e.elog)].term = L[Len(L)].term  BY <2>5, <2>7, <4>2, <4>4, <2>9
      <4>6. Pre(L, e.elog) \/ Pre(e.elog, L)  BY <4>1, <4>5, <1>5, <1>3, <1>0, LMc DEF R10
      <4>7. Pre(L, e.elog)
        <5> SUFFICES ASSUME Pre(e.elog, L) PROVE FALSE  BY <4>6
        <5>1. Len(e.elog) <= Len(L)  BY DEF Pre
        <5> QED BY <5>1, <4>3, <2>5, <2>9, <3>3, SMT
      <4> QED BY <4>7, <2>10, <1>3, <2>5, HasPre
    <3> QED BY <3>6, <3>7, <3>8, <3>4, <3>5, <2>7, SMT
  <2>11. CASE ~Has(L, x, t)
    <3>1. PICK se \in Z : se.term = t /\ x = se.baseIndex + se.seq  BY <1>8, <2>11
    <3>2. t <= lat.term  BY <3>1, <2>5
    <3>3. CASE t < lat.term  BY <3>3, <2>E
    <3>4. CASE t = lat.term
      <4>1. PICK k1 \in Server : se \in stageEntries[k1]  BY <3>1, <1>12
      <4>2. PICK k2 \in Server : lat \in stageEntries[k2]  BY <2>5, <1>12
      <4>3. se.baseIndex = lat.baseIndex  BY <4>1, <4>2, <3>1, <3>4, <1>0, StageSameBase
      <4>4. se.seq <= lat.seq /\ se.seq >= 1 /\ se.seq \in Nat
        <5>1. se.seq <= lat.seq  BY <3>1, <3>4, <2>5
        <5>2. StgOK(se)  BY <4>1, <1>13
        <5> QED BY <5>1, <5>2 DEF StgOK
      <4>5. x = lat.baseIndex + se.seq  BY <3>1, <4>3
      <4>6. e.elog[x].term = lat.term /\ x <= Len(e.elog) /\ x >= 1
        <5>1. se.seq \in 1..lat.seq  BY <4>4, <2>7, SMT
        <5> QED BY <5>1, <4>5, <2>5, <2>7, <2>9, <4>4, SMT
      <4> QED BY <4>6, <3>4 DEF Has
    <3> QED BY <3>2, <3>3, <3>4, <2>7, SMT
  <2> QED BY <1>8, <2>10, <2>11
<1> QED BY <1>10, <1>11
=============================================================================
