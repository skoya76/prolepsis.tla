------------------------------ MODULE ProlepsisGFa ------------------------------
(***************************************************************************)
(* Ghost facts GFA1, GFA2, GFC1, GFC2 of ProlepsisGF.                      *)
(***************************************************************************)
EXTENDS ProlepsisGF

OrdLt(l, u) == \A k \in 1..Len(l) : ~l[k].canonicalized => l[k].term < u
GFa == GFA1 /\ GFA2 /\ GFC1 /\ GFC2 /\ GFC3

LEMMA OrdProl ==
  ASSUME TypeOK, IT, JB1, NEW i \in Server, state[i] = Proleptor,
         NEW xlog, xlog = log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i])
  PROVE  OrdLt(xlog, currentTerm[i])
<1>0. PICK ll : ll = log[i]  OBVIOUS
<1>0a. PICK uu : uu = currentTerm[i]  OBVIOUS
<1>5. Typed(ll) /\ uu \in Nat  BY <1>0, <1>0a DEF IT, ITb, I1, TypeOK
<1>6. StgSet(stageEntries[i]) /\ BoundOK(stageEntries[i])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF IT, ITb, I4
  <2> QED BY <2>1 DEF IT, ITb, I3, StgSet, BoundOK
<1> DEFINE C == CanonicalLogEntries(stageEntries[i], uu)
<1>7. Typed(C) /\ Len(C) = MaxStageEntrySeq(stageEntries[i], uu)
      /\ (\A n \in 1..Len(C) : C[n].term = uu /\ C[n].canonicalized = TRUE)
  BY <1>5, <1>6, CLETyped, CLEEntry
<1>8. Typed(xlog) /\ Len(xlog) = Len(ll) + Len(C) /\ (\A k \in 1..Len(ll) : xlog[k] = ll[k])
      /\ (\A n \in 1..Len(C) : xlog[Len(ll) + n] = C[n])
  BY <1>0, <1>0a, <1>5, <1>7, TypedConcat
<1>9. Len(ll) \in Nat /\ Len(C) \in Nat  BY <1>5, <1>7, TypedLen
<1>10. \A k \in 1..Len(ll) : ll[k].term < uu  BY <1>0, <1>0a DEF JB1
<1> SUFFICES ASSUME NEW k \in 1..Len(xlog), ~xlog[k].canonicalized PROVE xlog[k].term < currentTerm[i]
  BY DEF OrdLt
<1>11. CASE k <= Len(ll)
  <2>1. k \in 1..Len(ll)  BY <1>11, <1>8, <1>9, SMT
  <2> QED BY <2>1, <1>8, <1>10, <1>0a
<1>12. CASE ~(k <= Len(ll))
  <2>1. k - Len(ll) \in 1..Len(C)  BY <1>12, <1>8, <1>9, SMT
  <2>2. xlog[k] = C[k - Len(ll)]  BY <2>1, <1>8, <1>9, SMT
  <2> QED BY <2>1, <2>2, <1>7
<1> QED BY <1>11, <1>12

LEMMA OrdCand ==
  ASSUME TypeOK, IT, JB1, B7, CB, NEW i \in Server, state[i] = Candidate,
         NEW xlog, xlog = Canonicalize(log[i], CanonicalizableStageEntries(i)),
         IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))
  PROVE  OrdLt(xlog, currentTerm[i])
<1>0. PICK ll : ll = log[i]  OBVIOUS
<1>0b. PICK ZZ : ZZ = CanonicalizableStageEntries(i)  OBVIOUS
<1>3. Typed(ll) /\ Len(ll) \in Nat  BY <1>0, TypedLen DEF IT, ITb, I1
<1>4. \A k \in 1..Len(ll) : ll[k].term < currentTerm[i]  BY <1>0 DEF JB1
<1>5. CASE ~IsLogBehindStages(ll, ZZ)
  <2>1. xlog = ll  BY <1>5, <1>0, <1>0b DEF Canonicalize
  <2> QED BY <2>1, <1>4, <1>0 DEF OrdLt
<1>6. CASE IsLogBehindStages(ll, ZZ)
  <2>1. StgSet(ZZ) /\ BoundOK(ZZ)
    <3>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
      BY DEF IT, ITb, I4
    <3>2. \A e \in ZZ : \E j \in Server : \E k \in Server : e \in voterStageEntries[i][j] /\ e \in stageEntries[k]
      BY <1>0b, VoterIsStage DEF CanonicalizableStageEntries, IT, ITb, I0, I5
    <3> QED BY <3>1, <3>2 DEF IT, ITb, I3, StgSet, BoundOK
  <2>2. ZZ # {}  BY <1>6 DEF IsLogBehindStages
  <2> DEFINE lat == LatestStageEntry(ZZ)
  <2>3. lat \in ZZ /\ MaxStageEntrySeq(ZZ, lat.term) = lat.seq  BY <2>1, <2>2, LatestProps
  <2>4. StgOK(lat)  BY <2>3, <2>1 DEF StgSet
  <2>5. lat.baseIndex \in Nat /\ lat.term \in Nat /\ lat.seq \in Nat /\ lat.seq >= 1  BY <2>4 DEF StgOK
  <2>6. lat.baseIndex <= Len(ll)
    <3>1. lat.baseIndex = 0 \/ (lat.baseIndex > 0 /\ lat.baseIndex <= Len(ll))
      BY <1>6, <1>0, <1>0b DEF IsLogReadyForLeadership
    <3> QED BY <3>1, <1>3
  <2>7. xlog = SubSeq(ll, 1, lat.baseIndex) \o CanonicalLogEntries(ZZ, lat.term)  BY <1>6, <1>0, <1>0b DEF Canonicalize
  <2>8. Typed(SubSeq(ll, 1, lat.baseIndex)) /\ Len(SubSeq(ll, 1, lat.baseIndex)) = lat.baseIndex
        /\ (\A n \in 1..lat.baseIndex : SubSeq(ll, 1, lat.baseIndex)[n] = ll[n])
    <3>1. Typed(SubSeq(ll, 1, lat.baseIndex))
          /\ Len(SubSeq(ll, 1, lat.baseIndex)) = (IF 1 <= lat.baseIndex THEN lat.baseIndex - 1 + 1 ELSE 0)
      BY <2>5, <2>6, <1>3, TypedSubSeq
    <3>2. \A n \in 1..lat.baseIndex : SubSeq(ll, 1, lat.baseIndex)[n] = ll[n]  BY <2>5, <2>6, <1>3, TypedSubSeq
    <3> QED BY <3>1, <3>2, <2>5, SMT
  <2>9. Typed(CanonicalLogEntries(ZZ, lat.term)) /\ Len(CanonicalLogEntries(ZZ, lat.term)) = lat.seq
        /\ \A n \in 1..lat.seq : CanonicalLogEntries(ZZ, lat.term)[n].canonicalized = TRUE
    BY <2>1, <2>3, <2>5, CLETyped
  <2>10. Typed(xlog) /\ Len(xlog) = lat.baseIndex + lat.seq /\ (\A n \in 1..lat.baseIndex : xlog[n] = ll[n])
         /\ (\A n \in 1..lat.seq : xlog[lat.baseIndex + n] = CanonicalLogEntries(ZZ, lat.term)[n])
    BY <2>7, <2>8, <2>9, TypedConcat
  <2> SUFFICES ASSUME NEW k \in 1..Len(xlog), ~xlog[k].canonicalized PROVE xlog[k].term < currentTerm[i]
    BY DEF OrdLt
  <2>11. CASE k <= lat.baseIndex
    <3>1. k \in 1..lat.baseIndex /\ k \in 1..Len(ll)  BY <2>11, <2>10, <2>5, <2>6, <1>3, SMT
    <3> QED BY <3>1, <2>10, <1>4, <1>0
  <2>12. CASE ~(k <= lat.baseIndex)
    <3>1. k - lat.baseIndex \in 1..lat.seq  BY <2>12, <2>10, <2>5, SMT
    <3>2. xlog[k] = CanonicalLogEntries(ZZ, lat.term)[k - lat.baseIndex]  BY <3>1, <2>10, <2>5, SMT
    <3> QED BY <3>1, <3>2, <2>9
  <2> QED BY <2>11, <2>12
<1> QED BY <1>5, <1>6

LEMMA NewElec ==
  ASSUME R10, NEW i \in Server, BecomeLeader(i)
  PROVE  \E xlog : /\ elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                                    evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
                   /\ log'[i] = xlog /\ state'[i] = Leader /\ currentTerm' = currentTerm
                   /\ OrdLt(xlog, currentTerm[i]) /\ votesGranted[i] \in Quorum
<1>0. TypeOK /\ IT /\ JB1 /\ B7 /\ CB  BY DEF R10, R9, B7, JB
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
                    /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))
                    /\ state[i] = Candidate /\ votesGranted[i] \in Quorum /\ StartLeadership(i, xlog)
    BY <1>1 DEF BecomeLeaderFromCandidate
  <2>2. elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                      evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
        /\ log' = [log EXCEPT ![i] = xlog] /\ state' = [state EXCEPT ![i] = Leader] /\ currentTerm' = currentTerm
    BY <2>1 DEF StartLeadership
  <2>3. OrdLt(xlog, currentTerm[i])  BY <2>1, <1>0, OrdCand
  <2>4. log'[i] = xlog /\ state'[i] = Leader  BY <2>2 DEF R10, R9, B7, TypeOK, IT, ITb, I0
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : xlog = log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i])
                    /\ state[i] = Proleptor /\ votesGranted[i] \in Quorum /\ StartLeadership(i, xlog)
    BY <1>2 DEF BecomeLeaderFromProleptor
  <2>2. elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                      evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
        /\ log' = [log EXCEPT ![i] = xlog] /\ state' = [state EXCEPT ![i] = Leader] /\ currentTerm' = currentTerm
    BY <2>1 DEF StartLeadership
  <2>3. OrdLt(xlog, currentTerm[i])  BY <2>1, <1>0, OrdProl
  <2>4. log'[i] = xlog /\ state'[i] = Leader  BY <2>2 DEF R10, R9, B7, TypeOK, IT, ITb, I0
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1> QED BY <1>1, <1>2 DEF BecomeLeader

THEOREM GFaInit == UInit => GFa
<1> SUFFICES ASSUME UInit PROVE GFa  OBVIOUS
<1>1. elections = {} /\ hl = {} /\ htl = {<<k, currentTerm[k], log[k]>> : k \in Server}
  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars
<1> QED BY <1>1 DEF GFa, GFA1, GFA2, GFC1, GFC2, GFC3, AL

THEOREM GFaStep ==
  ASSUME R16, GFa, UNext
  PROVE  GFa'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT /\ LInv  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>1. R10  BY DEF R16, R15, R14, R13, R12, R11
<1>2. elections \subseteq elections'  BY <1>P, <1>0, ElecMono
<1>3. hl \subseteq hl' /\ htl \subseteq htl'  BY <1>T DEF TNext, SNext, RNext
<1>4. \A b : b \in hl' <=> (b \in hl \/ \E i \in Server : state'[i] = Leader /\ b = <<currentTerm'[i], log'[i]>>)
  BY <1>T DEF TNext, SNext, RNext
<1>5. \A a : a \in htl' <=> (a \in htl \/ \E k \in Server : a = <<k, currentTerm'[k], log'[k]>>)
  BY <1>T DEF TNext, SNext
<1>6. LInv'  BY <1>P, <1>0, LStepInv
<1>7. elections' = elections \/ \E i \in Server : BecomeLeader(i)  BY <1>P, <1>0, StartCase
<1>8. \A e \in elections' \ elections : (\E i \in Server : BecomeLeader(i)) /\
        \E i \in Server : \E xlog : /\ BecomeLeader(i)
                 /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ log'[i] = xlog /\ state'[i] = Leader /\ currentTerm' = currentTerm
                 /\ OrdLt(xlog, currentTerm[i]) /\ votesGranted[i] \in Quorum
  <2> SUFFICES ASSUME NEW e \in elections' \ elections
               PROVE  (\E i \in Server : BecomeLeader(i)) /\
        \E i \in Server : \E xlog : /\ BecomeLeader(i)
                 /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ log'[i] = xlog /\ state'[i] = Leader /\ currentTerm' = currentTerm
                 /\ OrdLt(xlog, currentTerm[i]) /\ votesGranted[i] \in Quorum
    OBVIOUS
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>7
  <2>2. PICK xlog : /\ elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                                     evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
                    /\ log'[i] = xlog /\ state'[i] = Leader /\ currentTerm' = currentTerm
                    /\ OrdLt(xlog, currentTerm[i]) /\ votesGranted[i] \in Quorum
    BY <2>1, <1>1, NewElec
  <2> QED BY <2>1, <2>2
<1>9. GFA1'
  <2> SUFFICES ASSUME NEW e \in elections', NEW k \in 1..Len(e.elog), ~e.elog[k].canonicalized
               PROVE  e.elog[k].term < e.eterm
    BY DEF GFA1
  <2>1. CASE e \in elections  BY <2>1 DEF GFa, GFA1
  <2>2. CASE e \notin elections
    <3>0. PICK i \in Server : \E xlog : e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ OrdLt(xlog, currentTerm[i])
      BY <2>2, <1>8
    <3>1. PICK xlog : e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ OrdLt(xlog, currentTerm[i])
      BY <3>0
    <3> QED BY <3>1 DEF OrdLt
  <2> QED BY <2>1, <2>2
<1>10. GFA2'
  <2> SUFFICES ASSUME NEW e \in elections' PROVE e.evotes \in Quorum  BY DEF GFA2
  <2>1. CASE e \in elections  BY <2>1 DEF GFa, GFA2
  <2>2. CASE e \notin elections
    <3>0. PICK i \in Server : \E xlog : e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ votesGranted[i] \in Quorum
      BY <2>2, <1>8
    <3>1. PICK xlog : e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ votesGranted[i] \in Quorum
      BY <3>0
    <3> QED BY <3>1
  <2> QED BY <2>1, <2>2
<1>11. GFC2'
  <2> SUFFICES ASSUME NEW e \in elections' PROVE <<e.eterm, e.elog>> \in hl'  BY DEF GFC2
  <2>1. CASE e \in elections  BY <2>1, <1>3 DEF GFa, GFC2
  <2>2. CASE e \notin elections
    <3>0. PICK i \in Server : \E xlog : e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ log'[i] = xlog /\ state'[i] = Leader /\ currentTerm' = currentTerm
      BY <2>2, <1>8
    <3>1. PICK xlog : e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                 /\ log'[i] = xlog /\ state'[i] = Leader /\ currentTerm' = currentTerm
      BY <3>0
    <3>2. <<currentTerm'[i], log'[i]>> \in hl'  BY <3>1, <1>4
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1>12. GFC1'
  <2> SUFFICES ASSUME NEW b \in hl'
               PROVE  \E e \in elections' : e.eterm = b[1] /\ <<e.eleader, b[1], b[2]>> \in htl'
    BY DEF GFC1
  <2>1. CASE b \in hl
    <3>1. PICK e \in elections : e.eterm = b[1] /\ <<e.eleader, b[1], b[2]>> \in htl  BY <2>1 DEF GFa, GFC1
    <3> QED BY <3>1, <1>2, <1>3
  <2>2. CASE b \notin hl
    <3>1. PICK i \in Server : state'[i] = Leader /\ b = <<currentTerm'[i], log'[i]>>  BY <2>2, <1>4
    <3>2. PICK e \in elections' : e.eleader = i /\ e.eterm = currentTerm'[i]  BY <3>1, <1>6 DEF LInv, LInv1
    <3>3. <<i, currentTerm'[i], log'[i]>> \in htl'  BY <1>5
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>13. GFC3'
  <2> SUFFICES ASSUME NEW a \in htl' PROVE a[3] \in AL'  BY DEF GFC3
  <2>1. allLogs' = allLogs \cup {log[i] : i \in Server}  BY <1>P DEF PNext, Next
  <2>2. CASE a \in htl
    <3>1. a[3] \in AL  BY <2>2 DEF GFa, GFC3
    <3> QED BY <3>1, <2>1 DEF AL
  <2>3. CASE a \notin htl
    <3>1. PICK k \in Server : a = <<k, currentTerm'[k], log'[k]>>  BY <2>3, <1>5
    <3> QED BY <3>1 DEF AL
  <2> QED BY <2>2, <2>3
<1> QED BY <1>9, <1>10, <1>11, <1>12, <1>13 DEF GFa

THEOREM FactGFa == USpec => [](R16 /\ GFA1 /\ GFA2 /\ GFC1 /\ GFC2 /\ GFC3)
<1>1. USpec => [](R16)  BY FactHK DEF R16
<1>2. UInit => GFa  BY GFaInit
<1>3. R16 /\ GFa /\ [UNext]_UVars => GFa'
  <2> SUFFICES ASSUME R16, GFa, [UNext]_UVars PROVE GFa'  OBVIOUS
  <2>1. CASE UNext  BY <2>1, GFaStep
  <2>2. CASE UNCHANGED UVars
    <3>1. UNCHANGED <<elections, hl, htl, allLogs, log>>
      BY <2>2 DEF UVars, vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF GFa, GFA1, GFA2, GFC1, GFC2, GFC3, AL
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF USpec, UVars, GFa

=============================================================================
