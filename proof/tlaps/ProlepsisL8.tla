------------------------------ MODULE ProlepsisL8 ------------------------------
(***************************************************************************)
(* Lemma 8, step 11: the set Z = ZOfVS(VS) of a candidate election         *)
(* (closure and run values), the analogue of ZClosed / ZRunValue.          *)
(***************************************************************************)
EXTENDS ProlepsisL7

HVS(VS) == /\ DOMAIN VS = Server
           /\ \A j \in Server : \A s \in VS[j] : s \in stageEntries[j]
                 /\ \A n \in 1..s.seq : \E s2 \in VS[j] : s2.term = s.term /\ s2.seq = n

LEMMA ZClosedV ==
  ASSUME B7, KB, NEW VS, HVS(VS), NEW e \in ZOfVS(VS), NEW n \in 1..e.seq
  PROVE  \E e2 \in ZOfVS(VS) : e2.term = e.term /\ e2.seq = n
<1>1. e \in UNION {VS[j] : j \in Server} /\ ({j \in Server : e \in VS[j]} \cup {ProleptorOf(e.term)}) \in Quorum
  BY DEF ZOfVS
<1>2. PICK j0 \in Server : e \in VS[j0]  BY <1>1
<1>3. PICK e2 \in VS[j0] : e2.term = e.term /\ e2.seq = n  BY <1>2 DEF HVS
<1>4. e \in stageEntries[j0] /\ e2 \in stageEntries[j0]  BY <1>2, <1>3 DEF HVS
<1>6. ProleptorOf(e.term) \in Server  BY <1>4 DEF KB, K2
<1>8. \A j \in Server : e \in VS[j] => e2 \in VS[j]
  <2> SUFFICES ASSUME NEW j \in Server, e \in VS[j] PROVE e2 \in VS[j]  OBVIOUS
  <2>1. PICK ej \in VS[j] : ej.term = e.term /\ ej.seq = n  BY DEF HVS
  <2>2. ej \in stageEntries[j]  BY DEF HVS
  <2>3. ej = e2  BY <2>1, <2>2, <1>3, <1>4, StageUnique
  <2> QED BY <2>1, <2>3
<1>9. ({j \in Server : e \in VS[j]} \cup {ProleptorOf(e.term)}) \subseteq ({j \in Server : e2 \in VS[j]} \cup {ProleptorOf(e2.term)})
  BY <1>3, <1>8
<1>10. ({j \in Server : e2 \in VS[j]} \cup {ProleptorOf(e2.term)}) \subseteq Server  BY <1>6, <1>3
<1>11. ({j \in Server : e2 \in VS[j]} \cup {ProleptorOf(e2.term)}) \in Quorum  BY <1>1, <1>9, <1>10, QuorumSuperset
<1>12. e2 \in ZOfVS(VS)  BY <1>3, <1>11, <1>2 DEF ZOfVS
<1> QED BY <1>3, <1>12

LEMMA ZBoundV ==
  ASSUME IT, NEW VS, HVS(VS)
  PROVE  StgSet(ZOfVS(VS)) /\ BoundOK(ZOfVS(VS))
<1>1. PICK B \in Nat : \A kx \in Server : \A ex \in stageEntries[kx] : ex.term <= B /\ ex.seq <= B /\ ex.baseIndex <= B
  BY DEF IT, ITb, I4
<1>2. \A ex \in ZOfVS(VS) : \E j \in Server : ex \in VS[j] /\ ex \in stageEntries[j]  BY DEF ZOfVS, HVS
<1> QED BY <1>1, <1>2 DEF IT, ITb, I3, StgSet, BoundOK

LEMMA ZRunValueV ==
  ASSUME B7, KB, IT, NEW VS, HVS(VS), NEW u, NEW k \in Nat, NEW x, NEW kk \in Server,
         x \in stageEntries[kk], x.term = u, x.seq = k,
         k \in 1..MaxStageEntrySeq(ZOfVS(VS), u)
  PROVE  CanonicalLogEntries(ZOfVS(VS), u)[k] = [term |-> u, value |-> x.value, canonicalized |-> TRUE]
<1> DEFINE Z == ZOfVS(VS)
<1>1. CanonicalLogEntries(Z, u)[k] =
        [term |-> u, value |-> (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k).value, canonicalized |-> TRUE]
  BY DEF CanonicalLogEntries
<1>2. \E entry \in StageEntriesOfTerm(Z, u) : entry.seq = k
  <2>1. StgSet(Z) /\ BoundOK(Z)  BY ZBoundV
  <2>2. u \in Nat  BY DEF IT, ITb, I3, StgOK
  <2>3. MaxStageEntrySeq(Z, u) \in Nat /\ (\A ex \in StageEntriesOfTerm(Z, u) : ex.seq <= MaxStageEntrySeq(Z, u))
        /\ (StageEntriesOfTerm(Z, u) # {} =>
              (MaxStageEntrySeq(Z, u) >= 1 /\ (\E ex \in StageEntriesOfTerm(Z, u) : ex.seq = MaxStageEntrySeq(Z, u))))
    BY <2>1, <2>2, MaxSeqProps
  <2>4. StageEntriesOfTerm(Z, u) # {}
    <3> SUFFICES ASSUME StageEntriesOfTerm(Z, u) = {} PROVE FALSE  OBVIOUS
    <3>1. MaxStageEntrySeq(Z, u) = 0  BY MaxSeqEmpty
    <3> QED BY <3>1, <2>3
  <2>5. PICK emax \in StageEntriesOfTerm(Z, u) : emax.seq = MaxStageEntrySeq(Z, u)  BY <2>3, <2>4
  <2>6. emax \in Z /\ emax.term = u  BY <2>5 DEF StageEntriesOfTerm
  <2>7. k \in 1..emax.seq  BY <2>5
  <2>8. PICK e2 \in Z : e2.term = emax.term /\ e2.seq = k  BY <2>6, <2>7, ZClosedV
  <2> QED BY <2>8, <2>6 DEF StageEntriesOfTerm
<1>3. PICK ch \in StageEntriesOfTerm(Z, u) : ch.seq = k  BY <1>2
<1>4. ch \in Z  BY <1>3 DEF StageEntriesOfTerm
<1>5. PICK j \in Server : ch \in VS[j]  BY <1>4 DEF ZOfVS
<1>6. ch \in stageEntries[j]  BY <1>5 DEF HVS
<1>7. ch = x  BY <1>3, <1>6, StageUnique DEF StageEntriesOfTerm
<1>8. (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) \in StageEntriesOfTerm(Z, u)
      /\ (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k).seq = k
  BY <1>2
<1>9. (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) = x
  <2>1. PICK c \in StageEntriesOfTerm(Z, u) : c = (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) /\ c.seq = k  BY <1>8
  <2>2. c \in Z /\ c.term = u  BY <2>1 DEF StageEntriesOfTerm
  <2>3. PICK j2 \in Server : c \in VS[j2]  BY <2>2 DEF ZOfVS
  <2>4. c \in stageEntries[j2]  BY <2>3 DEF HVS
  <2>5. c = x  BY <2>4, <2>1, <2>2, StageUnique
  <2> QED BY <2>1, <2>5
<1> QED BY <1>1, <1>9

LEMMA CandBehind ==
  ASSUME R17, NEW L \in AL, Typed(L), NEW VS, HVS(VS),
         IsLogReadyForLeadership(L, ZOfVS(VS)), IsLogBehindStages(L, ZOfVS(VS))
  PROVE  LET Z == ZOfVS(VS)
             lat == LatestStageEntry(Z)
             xlog == Canonicalize(L, Z)
         IN /\ lat \in Z /\ MaxStageEntrySeq(Z, lat.term) = lat.seq /\ lat.seq >= 1
            /\ (\A e \in Z : e.term <= lat.term) /\ (\A e \in Z : e.term = lat.term => e.seq <= lat.seq)
            /\ lat.baseIndex <= Len(L)
            /\ Typed(xlog) /\ Len(xlog) = lat.baseIndex + lat.seq
            /\ (\A n \in 1..lat.seq : xlog[lat.baseIndex + n].term = lat.term /\ xlog[lat.baseIndex + n].canonicalized)
            /\ \E bb \in hb : /\ bb[1] = ProleptorOf(lat.term) /\ bb[2] = lat.term /\ Len(bb[3]) = lat.baseIndex
                               /\ lat.baseTerm = LastTerm(bb[3])
                               /\ (\A n \in 1..lat.baseIndex : L[n] = bb[3][n] /\ xlog[n] = bb[3][n])
<1> DEFINE Z == ZOfVS(VS)
<1>0. R10 /\ LB /\ B7 /\ KB /\ IT /\ X1 /\ HB  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>1. StgSet(Z) /\ BoundOK(Z)  BY <1>0, ZBoundV
<1>2. Z # {}  BY DEF IsLogBehindStages
<1>3. Len(L) \in Nat  BY TypedLen
<1> DEFINE lat == LatestStageEntry(Z)
<1>4. lat \in Z /\ MaxStageEntrySeq(Z, lat.term) = lat.seq /\ (\A e \in Z : e.term <= lat.term)
      /\ (\A e \in Z : e.term = lat.term => e.seq <= lat.seq)
  BY <1>1, <1>2, LatestProps
<1>5. StgOK(lat)  BY <1>4, <1>1 DEF StgSet
<1>6. lat.baseIndex \in Nat /\ lat.term \in Nat /\ lat.seq \in Nat /\ lat.seq >= 1 /\ lat.baseTerm \in Nat  BY <1>5 DEF StgOK
<1>7. lat.baseIndex <= Len(L)
  <2>1. lat.baseIndex = 0 \/ (lat.baseIndex > 0 /\ lat.baseIndex <= Len(L))  BY DEF IsLogReadyForLeadership
  <2> QED BY <2>1, <1>3, <1>6
<1>8. Canonicalize(L, Z) = SubSeq(L, 1, lat.baseIndex) \o CanonicalLogEntries(Z, lat.term)  BY DEF Canonicalize
<1>9. Typed(SubSeq(L, 1, lat.baseIndex)) /\ Len(SubSeq(L, 1, lat.baseIndex)) = lat.baseIndex
      /\ (\A n \in 1..lat.baseIndex : SubSeq(L, 1, lat.baseIndex)[n] = L[n])
  <2>1. Typed(SubSeq(L, 1, lat.baseIndex)) /\ Len(SubSeq(L, 1, lat.baseIndex)) = (IF 1 <= lat.baseIndex THEN lat.baseIndex - 1 + 1 ELSE 0)
    BY <1>6, <1>7, <1>3, TypedSubSeq
  <2>2. \A n \in 1..lat.baseIndex : SubSeq(L, 1, lat.baseIndex)[n] = L[n]  BY <1>6, <1>7, <1>3, TypedSubSeq
  <2> QED BY <2>1, <2>2, <1>6, SMT
<1>10. Typed(CanonicalLogEntries(Z, lat.term)) /\ Len(CanonicalLogEntries(Z, lat.term)) = lat.seq
       /\ \A n \in 1..lat.seq : CanonicalLogEntries(Z, lat.term)[n].term = lat.term /\ CanonicalLogEntries(Z, lat.term)[n].canonicalized
  BY <1>1, <1>4, <1>6, CLETyped
<1>11. Typed(Canonicalize(L, Z)) /\ Len(Canonicalize(L, Z)) = lat.baseIndex + lat.seq
       /\ (\A n \in 1..lat.baseIndex : Canonicalize(L, Z)[n] = L[n])
       /\ (\A n \in 1..lat.seq : Canonicalize(L, Z)[lat.baseIndex + n] = CanonicalLogEntries(Z, lat.term)[n])
  BY <1>8, <1>9, <1>10, TypedConcat
<1>12. PICK kk \in Server : lat \in stageEntries[kk]  BY <1>4 DEF ZOfVS, HVS
<1>13. PICK a0 \in hb : a0[1] = ProleptorOf(lat.term) /\ a0[2] = lat.term  BY <1>12, <1>0 DEF X1, X1f
<1>14. lat.baseIndex = Len(a0[3]) /\ lat.baseTerm = LastTerm(a0[3])  BY <1>12, <1>13, <1>0 DEF X1, X1g
<1>15. a0[3] \in AL /\ Typed(a0[3])  BY <1>13, <1>0 DEF X1, X1a, HB, H1
<1>16. \A n \in 1..lat.baseIndex : L[n] = a0[3][n]
  <2>1. CASE lat.baseIndex = 0  BY <2>1
  <2>2. CASE lat.baseIndex # 0
    <3>1. lat.baseIndex >= 1 /\ Len(a0[3]) = lat.baseIndex  BY <2>2, <1>6, <1>14
    <3>2. L[lat.baseIndex].term = lat.baseTerm  BY <2>2, <1>6 DEF IsLogReadyForLeadership, IsLogBehindStages
    <3>3. a0[3][Len(a0[3])].term = lat.baseTerm  BY <1>14, <3>1 DEF LastTerm
    <3>4. lat.baseIndex <= Len(a0[3]) /\ lat.baseIndex <= Len(L)  BY <3>1, <1>7, <1>6, SMT
    <3> QED BY <1>0, <1>15, <3>1, <3>2, <3>3, <3>4, <1>6, LMCor DEF Has
  <2> QED BY <2>1, <2>2
<1> QED BY <1>4, <1>6, <1>7, <1>10, <1>11, <1>13, <1>14, <1>16

=============================================================================
