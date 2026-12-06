------------------------------ MODULE ProlepsisLM5 ------------------------------
(***************************************************************************)
(* Log Matching, step proof part 2: the logs created by the two kinds of   *)
(* election (proleption, candidate election).                              *)
(***************************************************************************)
EXTENDS ProlepsisLM4

LEMMA NewProlLog ==
  ASSUME R10, LB, RNext, NEW i \in Server, state[i] = Proleptor, BecomeLeaderFromProleptor(i),
         NEW l2, l2 = log'[i]
  PROVE  \A x \in 1..Len(l2) : GoodPos(l2, x)'
<1>P. PNext  BY DEF RNext, QNext
<1>PP. \A l \in AL : \A x \in 1..Len(l) : GoodPos(l, x)'  BY Persist
<1>0. PICK ll : ll = log[i]  OBVIOUS
<1>0a. PICK uu : uu = currentTerm[i]  OBVIOUS
<1>1. PICK xlog : xlog = ll \o CanonicalLogEntries(stageEntries[i], uu) /\ StartLeadership(i, xlog)
  BY <1>0, <1>0a DEF BecomeLeaderFromProleptor
<1>2. l2 = xlog /\ stageEntries' = stageEntries
      /\ elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                       evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
  BY <1>1 DEF StartLeadership, stageVars, R10, R9, B7, IT, ITb, I0
<1>3. <<i, uu, ll>> \in hb  BY <1>0, <1>0a DEF R10, R9, B7, HB, H2
<1>4. hb \subseteq hb'  BY DEF RNext, QNext
<1>5. Typed(ll) /\ uu \in Nat  BY <1>0, <1>0a DEF R10, R9, B7, IT, ITb, I1, TypeOK
<1>6. StgSet(stageEntries[i]) /\ BoundOK(stageEntries[i])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF R10, R9, B7, IT, ITb, I4
  <2> QED BY <2>1 DEF R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
<1> DEFINE C == CanonicalLogEntries(stageEntries[i], uu)
<1>7. Typed(C) /\ Len(C) = MaxStageEntrySeq(stageEntries[i], uu)
      /\ (\A n \in 1..Len(C) : C[n].term = uu /\ C[n].canonicalized = TRUE)
  BY <1>5, <1>6, CLETyped, CLEEntry
<1>8. Typed(xlog) /\ Len(xlog) = Len(ll) + Len(C) /\ (\A k \in 1..Len(ll) : xlog[k] = ll[k])
      /\ (\A n \in 1..Len(C) : xlog[Len(ll) + n] = C[n])
  BY <1>1, <1>5, <1>7, TypedConcat
<1>9. Len(ll) \in Nat /\ Len(C) \in Nat  BY <1>5, <1>7, TypedLen
<1>10. ll \in AL  BY <1>0 DEF AL
<1>11. [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]] \in elections'
  BY <1>2
<1> SUFFICES ASSUME NEW x \in 1..Len(l2) PROVE GoodPos(l2, x)'  OBVIOUS
<1>12. CASE x <= Len(ll)
  <2>1. x \in 1..Len(ll)  BY <1>12, <1>8, <1>2, <1>9, SMT
  <2>2. GoodPos(ll, x)'  BY <1>10, <2>1, <1>PP
  <2>3. \A k \in 1..x : l2[k] = ll[k]
    <3> SUFFICES ASSUME NEW k \in 1..x PROVE l2[k] = ll[k]  OBVIOUS
    <3>1. k \in 1..Len(ll)  BY <1>12, <1>9, SMT
    <3> QED BY <3>1, <1>2, <1>8
  <2> QED BY <2>1, <2>2, <2>3, <1>2, InhPos
<1>13. CASE ~(x <= Len(ll))
  <2>1. x - Len(ll) \in 1..Len(C)  BY <1>13, <1>8, <1>2, <1>9, SMT
  <2>2. l2[x] = C[x - Len(ll)]  BY <2>1, <1>8, <1>2, <1>9
  <2>3. l2[x].term = uu /\ l2[x].canonicalized  BY <2>1, <2>2, <1>7
  <2>4. LBpos(l2, x)'
    <3> SUFFICES ASSUME l2[x].canonicalized
                 PROVE  \E a \in hb' : a[2] = l2[x].term /\ PreP(l2, x, Sx(a)')
      BY DEF LBpos
    <3>1. Sx(<<i, uu, ll>>)' = l2  BY <1>1, <1>2, <1>0, <1>0a DEF Sx
    <3>2. PreP(l2, x, l2)  BY <1>8, <1>2, <1>9 DEF PreP
    <3> QED BY <1>3, <1>4, <2>3, <3>1, <3>2
  <2>5. LB2pos(l2, x)'
    <3> SUFFICES ASSUME l2[x].canonicalized
                 PROVE  \E e \in elections' : e.eterm = l2[x].term /\ \E a \in hb' : a[1] = e.eleader /\ a[2] = e.eterm
      BY DEF LB2pos
    <3>1. PICK e \in elections' : e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                       evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]  BY <1>11
    <3> QED BY <3>1, <1>3, <1>4, <2>3, <1>0a
  <2> QED BY <2>3, <2>4, <2>5 DEF GoodPos, LApos
<1> QED BY <1>12, <1>13


LEMMA ChooseUnique ==
  ASSUME NEW S, NEW k, NEW x, x \in S, x.seq = k, \A y \in S : y.seq = k => y = x
  PROVE  (CHOOSE y \in S : y.seq = k) = x
<1>1. (CHOOSE y \in S : y.seq = k) \in S /\ (CHOOSE y \in S : y.seq = k).seq = k  OBVIOUS
<1> QED BY <1>1

LEMMA NewCandLog ==
  ASSUME R10, LB, RNext, NEW i \in Server, BecomeLeaderFromCandidate(i), NEW l2, l2 = log'[i]
  PROVE  \A x \in 1..Len(l2) : GoodPos(l2, x)'
<1>P. PNext  BY DEF RNext, QNext
<1>PP. \A l \in AL : \A x \in 1..Len(l) : GoodPos(l, x)'  BY Persist
<1>0. PICK ll : ll = log[i]  OBVIOUS
<1>0b. PICK ZZ : ZZ = CanonicalizableStageEntries(i)  OBVIOUS
<1>1. PICK xlog : xlog = Canonicalize(ll, ZZ) /\ IsLogReadyForLeadership(ll, ZZ) /\ StartLeadership(i, xlog)
  BY <1>0, <1>0b DEF BecomeLeaderFromCandidate
<1>2. l2 = xlog /\ stageEntries' = stageEntries
  BY <1>1 DEF StartLeadership, stageVars, R10, R9, B7, IT, ITb, I0
<1>3. ll \in AL /\ Typed(ll) /\ Len(ll) \in Nat  BY <1>0, TypedLen DEF AL, R10, R9, B7, IT, ITb, I1
<1>4. CASE ~IsLogBehindStages(ll, ZZ)
  <2>1. l2 = ll  BY <1>4, <1>1, <1>2 DEF Canonicalize
  <2> SUFFICES ASSUME NEW x \in 1..Len(l2) PROVE GoodPos(l2, x)'  OBVIOUS
  <2>2. GoodPos(ll, x)'  BY <1>3, <2>1, <1>PP
  <2> QED BY <2>1, <2>2, InhPos
<1>5. CASE IsLogBehindStages(ll, ZZ)
  <2>1. StgSet(ZZ) /\ BoundOK(ZZ)
    <3>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
      BY DEF R10, R9, B7, IT, ITb, I4
    <3>2. \A e \in ZZ : \E j \in Server : \E k \in Server : e \in voterStageEntries[i][j] /\ e \in stageEntries[k]
      BY <1>0b, VoterIsStage DEF CanonicalizableStageEntries, R10, R9, B7, IT, ITb, I0
    <3> QED BY <3>1, <3>2 DEF R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
  <2>2. ZZ # {}  BY <1>5 DEF IsLogBehindStages
  <2> DEFINE lat == LatestStageEntry(ZZ)
  <2>3. lat \in ZZ /\ MaxStageEntrySeq(ZZ, lat.term) = lat.seq  BY <2>1, <2>2, LatestProps
  <2>4. StgOK(lat)  BY <2>3, <2>1 DEF StgSet
  <2>5. lat.baseIndex \in Nat /\ lat.term \in Nat /\ lat.seq \in Nat /\ lat.seq >= 1  BY <2>4 DEF StgOK
  <2>6. lat.baseIndex <= Len(ll)
    <3>1. lat.baseIndex = 0 \/ (lat.baseIndex > 0 /\ lat.baseIndex <= Len(ll))
      BY <1>5, <1>1 DEF IsLogReadyForLeadership
    <3> QED BY <3>1, <1>3
  <2>7. xlog = SubSeq(ll, 1, lat.baseIndex) \o CanonicalLogEntries(ZZ, lat.term)  BY <1>5, <1>1 DEF Canonicalize
  <2>8. Typed(SubSeq(ll, 1, lat.baseIndex)) /\ Len(SubSeq(ll, 1, lat.baseIndex)) = lat.baseIndex
        /\ (\A n \in 1..lat.baseIndex : SubSeq(ll, 1, lat.baseIndex)[n] = ll[n])
    <3>1. Typed(SubSeq(ll, 1, lat.baseIndex))
          /\ Len(SubSeq(ll, 1, lat.baseIndex)) = IF 1 <= lat.baseIndex THEN lat.baseIndex - 1 + 1 ELSE 0
      BY <2>5, <2>6, <1>3, TypedSubSeq
    <3>2. \A n \in 1..lat.baseIndex : SubSeq(ll, 1, lat.baseIndex)[n] = ll[n]  BY <2>5, <2>6, <1>3, TypedSubSeq
    <3> QED BY <3>1, <3>2, <2>5, SMT
  <2>9. Typed(CanonicalLogEntries(ZZ, lat.term)) /\ Len(CanonicalLogEntries(ZZ, lat.term)) = lat.seq
    BY <2>1, <2>3, <2>5, CLETyped
  <2>10. Typed(xlog) /\ Len(xlog) = lat.baseIndex + lat.seq /\ (\A n \in 1..lat.baseIndex : xlog[n] = ll[n])
         /\ (\A n \in 1..lat.seq : xlog[lat.baseIndex + n] = CanonicalLogEntries(ZZ, lat.term)[n])
    BY <2>7, <2>8, <2>9, TypedConcat
  \* the base-log record of the term lat.term
  <2>11. PICK kk \in Server : lat \in stageEntries[kk]
    BY <2>3, <1>0b, VoterIsStage DEF CanonicalizableStageEntries, R10, R9, B7, IT, ITb, I0, I5
  <2>12. PICK a0 \in hb : a0[1] = ProleptorOf(lat.term) /\ a0[2] = lat.term  BY <2>11 DEF R10, X1, X1f
  <2>13. lat.baseIndex = Len(a0[3]) /\ lat.baseTerm = LastTerm(a0[3])  BY <2>11, <2>12 DEF R10, X1, X1g
  <2>14. PICK bb : bb = a0[3]  OBVIOUS
  <2>15. bb \in AL /\ Typed(bb)  BY <2>12, <2>14 DEF R10, X1, X1a, R9, B7, HB, H1
  <2>16. \A n \in 1..lat.baseIndex : ll[n] = bb[n]
    <3>1. CASE lat.baseIndex = 0  BY <3>1
    <3>2. CASE lat.baseIndex # 0
      <4>1. lat.baseIndex >= 1 /\ Len(bb) = lat.baseIndex  BY <3>2, <2>5, <2>13, <2>14
      <4>2. ll[lat.baseIndex].term = lat.baseTerm  BY <1>5, <1>1, <3>2 DEF IsLogReadyForLeadership
      <4>3. bb[Len(bb)].term = lat.baseTerm  BY <2>13, <2>14, <4>1 DEF LastTerm
      <4>4. lat.baseIndex <= Len(bb) /\ lat.baseIndex <= Len(ll)  BY <4>1, <2>6, <2>5, SMT
      <4> QED BY <1>3, <2>15, <4>1, <4>2, <4>3, <4>4, <2>5, LMCor DEF R10
    <3> QED BY <3>1, <3>2
  \* run entries agree
  <2>17. ProleptorOf(lat.term) \in Server /\ lat \in stageEntries[ProleptorOf(lat.term)]  BY <2>11 DEF R10, R9, B7, KB, K2
  <2>18. PICK p \in Server : p = ProleptorOf(lat.term)  BY <2>17
  <2>19. StgSet(stageEntries[p]) /\ BoundOK(stageEntries[p])
    <3>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
      BY DEF R10, R9, B7, IT, ITb, I4
    <3> QED BY <3>1 DEF R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
  <2>20. lat.term \in Nat  BY <2>5
  <2>21. \A n \in 1..lat.seq : \E e2 \in ZZ : e2.term = lat.term /\ e2.seq = n
    <3> SUFFICES ASSUME NEW n \in 1..lat.seq PROVE \E e2 \in ZZ : e2.term = lat.term /\ e2.seq = n  OBVIOUS
    <3> QED BY <2>3, <1>0b, ZClosed DEF R10, R9
  <2>22. \A n \in 1..lat.seq : \E e2 \in stageEntries[p] : e2.term = lat.term /\ e2.seq = n /\ e2 \in ZZ
    <3> SUFFICES ASSUME NEW n \in 1..lat.seq
                 PROVE  \E e2 \in stageEntries[p] : e2.term = lat.term /\ e2.seq = n /\ e2 \in ZZ
      OBVIOUS
    <3>1. PICK e2 \in ZZ : e2.term = lat.term /\ e2.seq = n  BY <2>21
    <3>2. PICK k2 \in Server : e2 \in stageEntries[k2]
      BY <3>1, <1>0b, VoterIsStage DEF CanonicalizableStageEntries, R10, R9, B7, IT, ITb, I0, I5
    <3>3. ProleptorOf(e2.term) \in Server /\ e2 \in stageEntries[ProleptorOf(e2.term)]  BY <3>2 DEF R10, R9, B7, KB, K2
    <3> QED BY <3>1, <3>3, <2>18
  <2>23. lat.seq <= MaxStageEntrySeq(stageEntries[p], lat.term)
    <3>1. PICK e2 \in stageEntries[p] : e2.term = lat.term /\ e2.seq = lat.seq /\ e2 \in ZZ  BY <2>22, <2>5
    <3>2. e2 \in StageEntriesOfTerm(stageEntries[p], lat.term)  BY <3>1 DEF StageEntriesOfTerm
    <3>3. \A e \in StageEntriesOfTerm(stageEntries[p], lat.term) : e.seq <= MaxStageEntrySeq(stageEntries[p], lat.term)
      BY <2>19, <2>20, MaxSeqProps
    <3> QED BY <3>2, <3>3, <3>1
  <2>23a. MaxStageEntrySeq(stageEntries[p], lat.term) \in Nat /\ MaxStageEntrySeq(ZZ, lat.term) \in Nat
    BY <2>19, <2>20, <2>1, MaxSeqProps
  <2>24. \A n \in 1..lat.seq : CanonicalLogEntries(ZZ, lat.term)[n]
           = CanonicalLogEntries(stageEntries[p], lat.term)[n]
    <3> SUFFICES ASSUME NEW n \in 1..lat.seq
                 PROVE  CanonicalLogEntries(ZZ, lat.term)[n] = CanonicalLogEntries(stageEntries[p], lat.term)[n]
      OBVIOUS
    <3>1. PICK e2 \in stageEntries[p] : e2.term = lat.term /\ e2.seq = n /\ e2 \in ZZ  BY <2>22
    <3>2. n \in 1..MaxStageEntrySeq(ZZ, lat.term) /\ n \in 1..MaxStageEntrySeq(stageEntries[p], lat.term)
      BY <2>3, <2>23, <2>23a, <2>5, SMT
    <3>3. CanonicalLogEntries(ZZ, lat.term)[n] = [term |-> lat.term, value |-> e2.value, canonicalized |-> TRUE]
      BY <3>1, <3>2, <1>0b, <2>18, ZRunValue DEF R10, R9
    <3>4. CanonicalLogEntries(stageEntries[p], lat.term)[n] =
            [term |-> lat.term, value |-> (CHOOSE y \in StageEntriesOfTerm(stageEntries[p], lat.term) : y.seq = n).value,
             canonicalized |-> TRUE]
      BY <2>19, <2>20, <3>2, CLEEntry
    <3>5. (CHOOSE y \in StageEntriesOfTerm(stageEntries[p], lat.term) : y.seq = n) = e2
      <4>1. e2 \in StageEntriesOfTerm(stageEntries[p], lat.term)  BY <3>1 DEF StageEntriesOfTerm
      <4>2. \A y \in StageEntriesOfTerm(stageEntries[p], lat.term) : y.seq = n => y = e2
        <5> SUFFICES ASSUME NEW y \in StageEntriesOfTerm(stageEntries[p], lat.term), y.seq = n PROVE y = e2  OBVIOUS
        <5> QED BY <3>1, <2>18, StageUnique DEF StageEntriesOfTerm, R10, R9, B7
      <4> QED BY <4>1, <4>2, <3>1, ChooseUnique
    <3> QED BY <3>3, <3>4, <3>5
  <2>25. PICK Sp : Sp = bb \o CanonicalLogEntries(stageEntries[p], lat.term)  OBVIOUS
  <2>26. Typed(CanonicalLogEntries(stageEntries[p], lat.term))
         /\ Len(CanonicalLogEntries(stageEntries[p], lat.term)) = MaxStageEntrySeq(stageEntries[p], lat.term)
    BY <2>19, <2>20, CLETyped
  <2>27. Typed(Sp) /\ Len(Sp) = Len(bb) + MaxStageEntrySeq(stageEntries[p], lat.term)
         /\ (\A k \in 1..Len(bb) : Sp[k] = bb[k])
         /\ (\A n \in 1..MaxStageEntrySeq(stageEntries[p], lat.term) :
               Sp[Len(bb) + n] = CanonicalLogEntries(stageEntries[p], lat.term)[n])
    BY <2>25, <2>26, <2>15, TypedConcat
  <2>28. Sx(a0)' = Sp  BY <2>12, <2>14, <2>18, <2>25, <1>2 DEF Sx
  <2>29. \A k \in 1..Len(xlog) : xlog[k] = Sp[k]
    <3> SUFFICES ASSUME NEW k \in 1..Len(xlog) PROVE xlog[k] = Sp[k]  OBVIOUS
    <3>0. Len(bb) = lat.baseIndex /\ Len(bb) \in Nat  BY <2>13, <2>14, <2>5
    <3>1. CASE k <= lat.baseIndex
      <4>1. k \in 1..lat.baseIndex  BY <3>1, <2>10, SMT
      <4> QED BY <4>1, <2>10, <2>16, <2>27, <3>0
    <3>2. CASE ~(k <= lat.baseIndex)
      <4>1. k - lat.baseIndex \in 1..lat.seq  BY <3>2, <2>10, <2>5, SMT
      <4>2. xlog[lat.baseIndex + (k - lat.baseIndex)] = CanonicalLogEntries(ZZ, lat.term)[k - lat.baseIndex]  BY <4>1, <2>10
      <4>3. k - lat.baseIndex \in 1..MaxStageEntrySeq(stageEntries[p], lat.term)  BY <4>1, <2>23, <2>23a, <2>5, SMT
      <4>4. Sp[Len(bb) + (k - lat.baseIndex)] = CanonicalLogEntries(stageEntries[p], lat.term)[k - lat.baseIndex]
        BY <4>3, <2>27
      <4>5. lat.baseIndex + (k - lat.baseIndex) = k /\ Len(bb) + (k - lat.baseIndex) = k  BY <3>0, <2>5, SMT
      <4> QED BY <4>1, <4>2, <4>4, <4>5, <2>24, <3>0
    <3> QED BY <3>1, <3>2
  <2>30. Len(xlog) <= Len(Sp)
    <3>1. Len(bb) = lat.baseIndex /\ Len(bb) \in Nat  BY <2>13, <2>14, <2>5
    <3> QED BY <2>10, <2>27, <2>23, <2>23a, <3>1, <2>5, SMT
  <2> SUFFICES ASSUME NEW x \in 1..Len(l2) PROVE GoodPos(l2, x)'  OBVIOUS
  <2>31. Len(l2) = lat.baseIndex + lat.seq  BY <1>2, <2>10
  <2>32. CASE x <= lat.baseIndex
    <3>1. x \in 1..Len(ll)  BY <2>32, <2>6, <2>31, <2>5, <1>3, SMT
    <3>2. GoodPos(ll, x)'  BY <1>3, <3>1, <1>PP
    <3>3. \A k \in 1..x : l2[k] = ll[k]
      <4> SUFFICES ASSUME NEW k \in 1..x PROVE l2[k] = ll[k]  OBVIOUS
      <4>1. k \in 1..lat.baseIndex  BY <2>32, <2>5, SMT
      <4> QED BY <4>1, <1>2, <2>10
    <3> QED BY <3>1, <3>2, <3>3, <1>2, InhPos
  <2>33. CASE ~(x <= lat.baseIndex)
    <3>1. x - lat.baseIndex \in 1..lat.seq  BY <2>33, <2>31, <2>5, SMT
    <3>2. l2[x] = CanonicalLogEntries(ZZ, lat.term)[x - lat.baseIndex]
      <4>1. xlog[lat.baseIndex + (x - lat.baseIndex)] = CanonicalLogEntries(ZZ, lat.term)[x - lat.baseIndex]  BY <3>1, <2>10
      <4>2. lat.baseIndex + (x - lat.baseIndex) = x  BY <2>5, SMT
      <4> QED BY <4>1, <4>2, <1>2
    <3>3. l2[x].term = lat.term /\ l2[x].canonicalized
      <4>1. x - lat.baseIndex \in 1..MaxStageEntrySeq(ZZ, lat.term)  BY <3>1, <2>3
      <4>2. CanonicalLogEntries(ZZ, lat.term)[x - lat.baseIndex] = [term |-> lat.term,
              value |-> (CHOOSE entry \in StageEntriesOfTerm(ZZ, lat.term) : entry.seq = x - lat.baseIndex).value,
              canonicalized |-> TRUE]
        BY <4>1, <2>1, <2>20, CLEEntry
      <4> QED BY <3>2, <4>2
    <3>4. LBpos(l2, x)'
      <4> SUFFICES ASSUME l2[x].canonicalized
                   PROVE  \E a \in hb' : a[2] = l2[x].term /\ PreP(l2, x, Sx(a)')
        BY DEF LBpos
      <4>1. a0 \in hb'  BY <1>P DEF RNext, QNext
      <4>2. PreP(l2, x, Sx(a0)')
        <5>0. Len(l2) = Len(xlog)  BY <1>2
        <5>0a. x <= Len(l2)  OBVIOUS
        <5>0b. Len(xlog) <= Len(Sp) /\ Len(Sp) \in Nat  BY <2>30, <2>27, <2>26, <2>15, TypedLen
        <5>0c. Len(xlog) \in Nat /\ Len(l2) \in Nat  BY <2>10, <2>5, <5>0, SMT
        <5>1. x <= Len(Sp)  BY <5>0, <5>0a, <5>0b, <5>0c, SMT
        <5>2. \A k \in 1..x : l2[k] = Sp[k]
          <6> SUFFICES ASSUME NEW k \in 1..x PROVE l2[k] = Sp[k]  OBVIOUS
          <6>1. k \in 1..Len(xlog)  BY <2>31, <1>2, <2>10, <2>5, SMT
          <6> QED BY <6>1, <2>29, <1>2
        <5> QED BY <5>1, <5>2, <2>28 DEF PreP
      <4> QED BY <4>1, <4>2, <3>3, <2>12
    <3>5. LB2pos(l2, x)'
      <4> SUFFICES ASSUME l2[x].canonicalized
                   PROVE  /\ ProleptorOf(l2[x].term) \in Server
                          /\ \E s \in stageEntries'[ProleptorOf(l2[x].term)] :
                               s.term = l2[x].term /\ {k \in Server : s \in stageEntries'[k]} \in Quorum
        BY DEF LB2pos
      <4>1. PICK e2 \in stageEntries[p] : e2.term = lat.term /\ e2.seq = x - lat.baseIndex /\ e2 \in ZZ  BY <2>22, <3>1
      <4>2. StageEntryHolders(i, e2) \in Quorum  BY <4>1, <1>0b DEF CanonicalizableStageEntries
      <4>3. StageEntryHolders(i, e2) \subseteq {k \in Server : e2 \in stageEntries'[k]}
        <5> SUFFICES ASSUME NEW k \in StageEntryHolders(i, e2) PROVE k \in Server /\ e2 \in stageEntries'[k]  OBVIOUS
        <5>1. CASE k \in Server /\ e2 \in voterStageEntries[i][k]  BY <5>1, <1>2 DEF R10, X1, X1e
        <5>2. CASE k = ProleptorOf(e2.term)  BY <5>2, <4>1, <2>18, <1>2
        <5> QED BY <5>1, <5>2 DEF StageEntryHolders
      <4>4. StageEntryHolders(i, e2) \subseteq Server
        <5> SUFFICES ASSUME NEW k \in StageEntryHolders(i, e2) PROVE k \in Server  OBVIOUS
        <5> QED BY <4>3
      <4>5. {k \in Server : e2 \in stageEntries'[k]} \in Quorum  BY <4>2, <4>3, <4>4, QuorumSuperset
      <4> QED BY <4>1, <4>5, <2>18, <1>2, <3>3
    <3> QED BY <3>3, <3>4, <3>5 DEF GoodPos, LApos
  <2> QED BY <2>32, <2>33
<1> QED BY <1>4, <1>5

=============================================================================
