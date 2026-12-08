------------------------------ MODULE SLView ------------------------------
(***************************************************************************)
(* The refinement mapping from the stageLog version of the specification to the old specification (a set of stage entries). *)
(*   stageEntries        := SE  (the set of stage entries built from the sequences) *)
(*   voterStageEntries   := VSE                                           *)
(*   messages            := MB  (only the sequences in RequestVote responses are turned into sets) *)
(* The old chain (up to ProlepsisSep, unchanged) is used as O!. *)
(***************************************************************************)
EXTENDS SLExtra

VARIABLES hb, hl, hm, htl, hc, hv, hacc, hz, hk

RecOf(stg, u, k) == [term |-> u, seq |-> k, baseIndex |-> stg[u].baseIndex, baseTerm |-> stg[u].baseTerm,
                     value |-> stg[u].values[k]]
View(stg) == UNION {{RecOf(stg, u, k) : k \in 1..Len(stg[u].values)} : u \in Nat}

SE == [i \in Server |-> View(stageLog[i])]
VSE == [i \in Server |-> [j \in Server |-> View(voterStageLog[i][j])]]

Fm(m) == IF m.mtype = RequestVoteResponse
         THEN [mtype |-> m.mtype, mterm |-> m.mterm, mvoteGranted |-> m.mvoteGranted, mlog |-> m.mlog,
               mstageEntries |-> View(m.mstageLog), msource |-> m.msource, mdest |-> m.mdest]
         ELSE m
MapBag(B) == [x \in {Fm(m) : m \in DOMAIN B} |-> B[CHOOSE m \in DOMAIN B : Fm(m) = x]]
MB == MapBag(messages)

O == INSTANCE ProlepsisSep WITH stageEntries <- SE, voterStageEntries <- VSE, messages <- MB

LEMMA OMaxEq == ASSUME NEW S PROVE O!Max(S) = Max(S)
BY DEF O!Max, Max

LEMMA QEq == O!Quorum = Quorum /\ O!SuperQuorum = SuperQuorum
<1>0. \A S : O!Cardinality(S) = Cardinality(S)  BY DEF O!Cardinality, Cardinality
<1>1. O!Quorum = Quorum  BY <1>0 DEF O!Quorum, Quorum
<1>2. O!SuperQuorum = SuperQuorum  BY <1>0, <1>1 DEF O!SuperQuorum, SuperQuorum
<1> QED BY <1>1, <1>2

LEMMA ViewMem ==
  ASSUME NEW S, NEW e
  PROVE  e \in View(S) <=> \E u \in Nat : \E k \in 1..Len(S[u].values) : e = RecOf(S, u, k)
BY DEF View

LEMMA ViewRec ==
  ASSUME NEW S, NEW u \in Nat, NEW k \in 1..Len(S[u].values)
  PROVE  /\ RecOf(S, u, k) \in View(S)
         /\ RecOf(S, u, k).term = u /\ RecOf(S, u, k).seq = k
         /\ RecOf(S, u, k).baseIndex = S[u].baseIndex /\ RecOf(S, u, k).baseTerm = S[u].baseTerm
         /\ RecOf(S, u, k).value = S[u].values[k]
<1>1. RecOf(S, u, k) \in View(S)  BY ViewMem
<1> QED BY <1>1 DEF RecOf

LEMMA ViewFields ==
  ASSUME NEW S \in [Nat -> SetS], NEW e \in View(S)
  PROVE  /\ e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(S[e.term].values)
         /\ e.baseIndex = S[e.term].baseIndex /\ e.baseTerm = S[e.term].baseTerm
         /\ e.value = S[e.term].values[e.seq]
         /\ e = RecOf(S, e.term, e.seq)
<1>0. PICK u \in Nat : \E k \in 1..Len(S[u].values) : e = RecOf(S, u, k)  BY ViewMem
<1>1. PICK k \in 1..Len(S[u].values) : e = RecOf(S, u, k)  BY <1>0
<1>2. Len(S[u].values) \in Nat  BY SetSFacts
<1>3. e.term = u /\ e.seq = k /\ e.baseIndex = S[u].baseIndex /\ e.baseTerm = S[u].baseTerm
      /\ e.value = S[u].values[k]
  BY <1>1 DEF RecOf
<1>4. k \in Nat /\ 1 <= k /\ k <= Len(S[u].values)  BY <1>2
<1> QED BY <1>1, <1>3, <1>4

LEMMA ViewOfTerm ==
  ASSUME NEW S \in [Nat -> SetS], NEW u \in Nat
  PROVE  O!StageEntriesOfTerm(View(S), u) = {RecOf(S, u, k) : k \in 1..Len(S[u].values)}
<1>1. \A e \in O!StageEntriesOfTerm(View(S), u) : e \in {RecOf(S, u, k) : k \in 1..Len(S[u].values)}
  <2> SUFFICES ASSUME NEW e \in O!StageEntriesOfTerm(View(S), u)
               PROVE  e \in {RecOf(S, u, k) : k \in 1..Len(S[u].values)}
    OBVIOUS
  <2>1. e \in View(S) /\ e.term = u  BY DEF O!StageEntriesOfTerm
  <2>2. e = RecOf(S, u, e.seq) /\ e.seq \in 1..Len(S[u].values)
    BY <2>1, ViewFields, SetSFacts
  <2> QED BY <2>2
<1>2. \A k \in 1..Len(S[u].values) : RecOf(S, u, k) \in O!StageEntriesOfTerm(View(S), u)
  <2> SUFFICES ASSUME NEW k \in 1..Len(S[u].values) PROVE RecOf(S, u, k) \in O!StageEntriesOfTerm(View(S), u)  OBVIOUS
  <2>1. RecOf(S, u, k) \in View(S) /\ RecOf(S, u, k).term = u  BY ViewRec
  <2> QED BY <2>1 DEF O!StageEntriesOfTerm
<1> QED BY <1>1, <1>2

LEMMA ViewMaxSeq ==
  ASSUME NEW S \in [Nat -> SetS], NEW u \in Nat
  PROVE  O!MaxStageEntrySeq(View(S), u) = Len(S[u].values)
<1> DEFINE L == Len(S[u].values)
<1>1. L \in Nat  BY SetSFacts
<1> DEFINE T == {0} \cup {e.seq : e \in O!StageEntriesOfTerm(View(S), u)}
<1>2. \A x \in T : x \in 0..L
  <2> SUFFICES ASSUME NEW x \in T PROVE x \in 0..L  OBVIOUS
  <2>1. CASE x = 0  BY <2>1, <1>1
  <2>2. CASE x # 0
    <3>1. PICK e \in O!StageEntriesOfTerm(View(S), u) : x = e.seq  BY <2>2
    <3>2. e \in {RecOf(S, u, k) : k \in 1..L}  BY <3>1, ViewOfTerm
    <3>3. PICK k \in 1..L : e = RecOf(S, u, k)  BY <3>2
    <3>4. e.seq = k  BY <3>3 DEF RecOf
    <3> QED BY <3>1, <3>3, <3>4, <1>1
  <2> QED BY <2>1, <2>2
<1>3. \A x \in 0..L : x \in T
  <2> SUFFICES ASSUME NEW x \in 0..L PROVE x \in T  OBVIOUS
  <2>1. CASE x = 0  BY <2>1
  <2>2. CASE x # 0
    <3>1. x \in 1..L  BY <2>2, <1>1
    <3>2. RecOf(S, u, x) \in O!StageEntriesOfTerm(View(S), u)  BY <3>1, ViewOfTerm
    <3>3. RecOf(S, u, x).seq = x  BY DEF RecOf
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>4. T \in SUBSET Nat /\ T # {} /\ \A x \in T : x <= L  BY <1>2, <1>1
<1>5. Max(T) \in T /\ \A x \in T : x <= Max(T)  BY <1>4, <1>1, MaxProps
<1>6. L \in T  BY <1>3, <1>1
<1>7. Max(T) = L  BY <1>5, <1>6, <1>4, <1>1, SMT
<1> QED BY <1>7, OMaxEq DEF O!MaxStageEntrySeq

LEMMA ViewExtMono ==
  ASSUME NEW S1 \in [Nat -> SetS], NEW S2 \in [Nat -> SetS], \A u \in Nat : Ext(S1[u], S2[u])
  PROVE  View(S1) \subseteq View(S2)
<1> SUFFICES ASSUME NEW e \in View(S1) PROVE e \in View(S2)  OBVIOUS
<1>1. e = RecOf(S1, e.term, e.seq) /\ e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq
      /\ e.seq <= Len(S1[e.term].values)
  BY ViewFields
<1>2. Ext(S1[e.term], S2[e.term])  BY <1>1
<1>3. Len(S1[e.term].values) \in Nat /\ Len(S2[e.term].values) \in Nat  BY <1>1, SetSFacts
<1>4. Len(S1[e.term].values) <= Len(S2[e.term].values)  BY <1>2 DEF Ext
<1>5. e.seq \in 1..Len(S2[e.term].values)  BY <1>1, <1>3, <1>4, SMT
<1>6. Len(S1[e.term].values) > 0  BY <1>1, <1>3, SMT
<1>7. S1[e.term].baseIndex = S2[e.term].baseIndex /\ S1[e.term].baseTerm = S2[e.term].baseTerm
      /\ S1[e.term].values[e.seq] = S2[e.term].values[e.seq]
  BY <1>2, <1>6, <1>1, <1>3 DEF Ext
<1>8. RecOf(S1, e.term, e.seq) = RecOf(S2, e.term, e.seq)  BY <1>7 DEF RecOf
<1>9. RecOf(S2, e.term, e.seq) \in View(S2)  BY <1>1, <1>5, ViewRec
<1> QED BY <1>1, <1>8, <1>9

LEMMA ViewEmpty ==
  View([u \in Nat |-> EmptyStage]) = {}
<1> SUFFICES ASSUME NEW e \in View([u \in Nat |-> EmptyStage]) PROVE FALSE  OBVIOUS
<1>1. PICK u \in Nat : \E k \in 1..Len(([u2 \in Nat |-> EmptyStage])[u].values) : e = RecOf([u2 \in Nat |-> EmptyStage], u, k)
  BY ViewMem
<1>2. PICK k \in 1..Len(([u2 \in Nat |-> EmptyStage])[u].values) : TRUE  BY <1>1
<1> QED BY <1>2 DEF EmptyStage

LEMMA ViewInj ==
  ASSUME NEW S1 \in [Nat -> SetS], NEW S2 \in [Nat -> SetS],
         \A u \in Nat : NormS(S1[u]), \A u \in Nat : NormS(S2[u]), View(S1) = View(S2)
  PROVE  S1 = S2
<1>1. \A u \in Nat : S1[u] = S2[u]
  <2> SUFFICES ASSUME NEW u \in Nat PROVE S1[u] = S2[u]  OBVIOUS
  <2>1. Len(S1[u].values) \in Nat /\ Len(S2[u].values) \in Nat  BY SetSFacts
  <2>2. \A k \in 1..Len(S1[u].values) : k <= Len(S2[u].values) /\ S1[u].values[k] = S2[u].values[k]
                                         /\ S1[u].baseIndex = S2[u].baseIndex /\ S1[u].baseTerm = S2[u].baseTerm
    <3> SUFFICES ASSUME NEW k \in 1..Len(S1[u].values)
                 PROVE k <= Len(S2[u].values) /\ S1[u].values[k] = S2[u].values[k]
                       /\ S1[u].baseIndex = S2[u].baseIndex /\ S1[u].baseTerm = S2[u].baseTerm
      OBVIOUS
    <3> DEFINE r == RecOf(S1, u, k)
    <3>1. r \in View(S1) /\ r.term = u /\ r.seq = k  BY ViewRec
    <3>2. r \in View(S2)  BY <3>1
    <3>3. r = RecOf(S2, u, k) /\ k <= Len(S2[u].values)
      <4>1. r = RecOf(S2, r.term, r.seq) /\ r.seq <= Len(S2[r.term].values)  BY <3>2, ViewFields
      <4> QED BY <4>1, <3>1
    <3> QED BY <3>3 DEF RecOf
  <2>3. \A k \in 1..Len(S2[u].values) : k <= Len(S1[u].values)
    <3> SUFFICES ASSUME NEW k \in 1..Len(S2[u].values) PROVE k <= Len(S1[u].values)  OBVIOUS
    <3> DEFINE r == RecOf(S2, u, k)
    <3>1. r \in View(S2) /\ r.term = u /\ r.seq = k  BY ViewRec
    <3>2. r \in View(S1)  BY <3>1
    <3>3. r.seq <= Len(S1[r.term].values)  BY <3>2, ViewFields
    <3> QED BY <3>1, <3>3
  <2>4. Len(S1[u].values) = Len(S2[u].values)
    <3>1. Len(S1[u].values) <= Len(S2[u].values)
      <4>1. CASE Len(S1[u].values) = 0  BY <4>1, <2>1
      <4>2. CASE Len(S1[u].values) # 0
        <5>1. Len(S1[u].values) \in 1..Len(S1[u].values)  BY <2>1, <4>2
        <5> QED BY <5>1, <2>2
      <4> QED BY <4>1, <4>2
    <3>2. Len(S2[u].values) <= Len(S1[u].values)
      <4>1. CASE Len(S2[u].values) = 0  BY <4>1, <2>1
      <4>2. CASE Len(S2[u].values) # 0
        <5>1. Len(S2[u].values) \in 1..Len(S2[u].values)  BY <2>1, <4>2
        <5> QED BY <5>1, <2>3
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2, <2>1
  <2>5. CASE Len(S1[u].values) = 0
    <3>1. S1[u] = EmptyStage /\ S2[u] = EmptyStage  BY <2>5, <2>4 DEF NormS
    <3> QED BY <3>1
  <2>6. CASE Len(S1[u].values) > 0
    <3>0. 1 \in 1..Len(S1[u].values)  BY <2>6, <2>1
    <3>1. S1[u].values = S2[u].values
      <4>1. S1[u].values \in Seq(Value) /\ S2[u].values \in Seq(Value)  BY DEF SetS
      <4>2. \A k \in 1..Len(S1[u].values) : S1[u].values[k] = S2[u].values[k]  BY <2>2
      <4> QED BY <4>1, <4>2, <2>4, SeqEqual
    <3>2. S1[u].baseIndex = S2[u].baseIndex /\ S1[u].baseTerm = S2[u].baseTerm  BY <3>0, <2>2
    <3> QED BY <3>1, <3>2 DEF SetS
  <2> QED BY <2>1, <2>5, <2>6
<1> QED BY <1>1

SuppB(S) == \E B \in Nat : \A u \in Nat : Len(S[u].values) > 0 => u <= B

LEMMA ReadyView ==
  ASSUME NEW S \in [Nat -> SetS], NEW lastLog, lastLog.term \in Nat, lastLog.index \in Nat
  PROVE  O!IsLastLogReadyForNewStage(lastLog, View(S)) <=> IsLastLogReadyForNewStage(lastLog, S)
<1>1. ASSUME O!IsLastLogReadyForNewStage(lastLog, View(S))
      PROVE  IsLastLogReadyForNewStage(lastLog, S)
  <2> SUFFICES ASSUME NEW u \in Nat, Len(S[u].values) > 0
               PROVE  lastLog \succeq LastLogIfCanonicalized(u, S[u])
    BY DEF IsLastLogReadyForNewStage, Term
  <2>1. Len(S[u].values) \in Nat  BY SetSFacts
  <2>2. RecOf(S, u, Len(S[u].values)) \in View(S)  BY <2>1, ViewRec
  <2> QED BY <1>1, <2>2, <2>1, ViewRec DEF O!IsLastLogReadyForNewStage, O!LastLogIfCanonicalized, O!\succeq, \succeq, LastLogIfCanonicalized
<1>2. ASSUME IsLastLogReadyForNewStage(lastLog, S)
      PROVE  O!IsLastLogReadyForNewStage(lastLog, View(S))
  <2> SUFFICES ASSUME NEW e \in View(S)
               PROVE  lastLog \succeq O!LastLogIfCanonicalized(e)
    BY DEF O!IsLastLogReadyForNewStage, O!\succeq, \succeq
  <2>1. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(S[e.term].values)
        /\ e.baseIndex = S[e.term].baseIndex  BY ViewFields
  <2>2. Len(S[e.term].values) > 0 /\ Len(S[e.term].values) \in Nat /\ S[e.term].baseIndex \in Nat
    BY <2>1, SetSFacts DEF SetS
  <2>3. lastLog \succeq LastLogIfCanonicalized(e.term, S[e.term])  BY <1>2, <2>1, <2>2 DEF IsLastLogReadyForNewStage, Term
  <2> QED BY <2>1, <2>2, <2>3 DEF O!LastLogIfCanonicalized, O!\succeq, \succeq, LastLogIfCanonicalized
<1> QED BY <1>1, <1>2

LEMMA PastView ==
  ASSUME PFa, NEW i \in Server, NEW t \in Nat
  PROVE  O!PastStageEntries(i, t) = View(PastStageLog(i, t))
<1> DEFINE P == PastStageLog(i, t)
<1>1. P \in [Nat -> SetS]  BY EmptyStageS DEF PFa, PastStageLog, Term
<1>2. \A u \in Nat : P[u] = IF u < t /\ ProleptorOf(u) # i THEN stageLog[i][u] ELSE EmptyStage
  BY DEF PastStageLog, Term
<1>3. stageLog[i] \in [Nat -> SetS]  BY DEF PFa
<1>4. \A e \in O!PastStageEntries(i, t) : e \in View(P)
  <2> SUFFICES ASSUME NEW e \in O!PastStageEntries(i, t) PROVE e \in View(P)  OBVIOUS
  <2>1. e \in View(stageLog[i]) /\ e.term < t /\ ProleptorOf(e.term) # i  BY DEF O!PastStageEntries, SE
  <2>2. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(stageLog[i][e.term].values)
        /\ e = RecOf(stageLog[i], e.term, e.seq)  BY <2>1, <1>3, ViewFields
  <2>3. P[e.term] = stageLog[i][e.term]  BY <2>1, <2>2, <1>2
  <2>4. e = RecOf(P, e.term, e.seq) /\ e.seq \in 1..Len(P[e.term].values)  BY <2>2, <2>3 DEF RecOf
  <2> QED BY <2>2, <2>4, ViewMem
<1>5. \A e \in View(P) : e \in O!PastStageEntries(i, t)
  <2> SUFFICES ASSUME NEW e \in View(P) PROVE e \in O!PastStageEntries(i, t)  OBVIOUS
  <2>1. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(P[e.term].values) /\ e = RecOf(P, e.term, e.seq)
    BY <1>1, ViewFields
  <2>2. Len(P[e.term].values) > 0  BY <2>1, SetSFacts, <1>1
  <2>3. e.term < t /\ ProleptorOf(e.term) # i
    <3>1. ~(e.term < t /\ ProleptorOf(e.term) # i) => P[e.term] = EmptyStage  BY <2>1, <1>2
    <3> QED BY <3>1, <2>2 DEF EmptyStage
  <2>4. P[e.term] = stageLog[i][e.term]  BY <2>3, <2>1, <1>2
  <2>5. e = RecOf(stageLog[i], e.term, e.seq) /\ e.seq \in 1..Len(stageLog[i][e.term].values)  BY <2>1, <2>4 DEF RecOf
  <2>6. e \in View(stageLog[i])  BY <2>5, <2>1, ViewMem
  <2> QED BY <2>6, <2>3 DEF O!PastStageEntries, SE
<1> QED BY <1>4, <1>5

LEMMA ViewNonEmpty ==
  ASSUME NEW S \in [Nat -> SetS]
  PROVE  View(S) # {} <=> HasStage(S)
<1>1. ASSUME HasStage(S) PROVE View(S) # {}
  <2>1. PICK u \in Nat : Len(S[u].values) > 0  BY <1>1 DEF HasStage, Term
  <2>2. Len(S[u].values) \in Nat  BY SetSFacts
  <2>3. Len(S[u].values) \in 1..Len(S[u].values)  BY <2>1, <2>2
  <2>4. RecOf(S, u, Len(S[u].values)) \in View(S)  BY <2>3, ViewRec
  <2> QED BY <2>4
<1>2. ASSUME View(S) # {} PROVE HasStage(S)
  <2>1. PICK e \in View(S) : TRUE  BY <1>2
  <2>2. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(S[e.term].values) /\ Len(S[e.term].values) \in Nat
    BY <2>1, ViewFields, SetSFacts
  <2>3. Len(S[e.term].values) > 0  BY <2>2, SMT
  <2> QED BY <2>2, <2>3 DEF HasStage, Term
<1> QED BY <1>1, <1>2

LEMMA LatestView ==
  ASSUME NEW S \in [Nat -> SetS], SuppB(S), HasStage(S)
  PROVE  /\ LatestStageTerm(S) \in Nat /\ Len(S[LatestStageTerm(S)].values) > 0
         /\ O!LatestStageEntry(View(S)) = RecOf(S, LatestStageTerm(S), Len(S[LatestStageTerm(S)].values))
<1> DEFINE S0 == {u \in Nat : Len(S[u].values) > 0}
<1>1. PICK B \in Nat : \A u \in Nat : Len(S[u].values) > 0 => u <= B  BY DEF SuppB
<1>2. S0 \in SUBSET Nat /\ S0 # {} /\ \A x \in S0 : x <= B  BY <1>1 DEF HasStage, Term
<1>3. Max(S0) \in S0  BY <1>2, <1>1, MaxProps
<1> DEFINE lt == LatestStageTerm(S)
<1>4. lt = Max(S0)  BY DEF LatestStageTerm, Term
<1>5. lt \in Nat /\ Len(S[lt].values) > 0  BY <1>3, <1>4
<1> DEFINE L == Len(S[lt].values)
<1>6. L \in Nat  BY <1>5, SetSFacts
<1> DEFINE TT == {e.term : e \in View(S)}
<1>7. TT = S0
  <2>1. \A x \in TT : x \in S0
    <3> SUFFICES ASSUME NEW e \in View(S) PROVE e.term \in S0  OBVIOUS
    <3>1. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(S[e.term].values) /\ Len(S[e.term].values) \in Nat
      BY ViewFields, SetSFacts
    <3>2. Len(S[e.term].values) > 0  BY <3>1, SMT
    <3> QED BY <3>1, <3>2
  <2>2. \A x \in S0 : x \in TT
    <3> SUFFICES ASSUME NEW x \in S0 PROVE x \in TT  OBVIOUS
    <3>1. Len(S[x].values) \in Nat  BY SetSFacts
    <3>2. RecOf(S, x, Len(S[x].values)) \in View(S) /\ RecOf(S, x, Len(S[x].values)).term = x  BY <3>1, ViewRec
    <3> QED BY <3>2
  <2> QED BY <2>1, <2>2
<1>8. O!Max(TT) = lt  BY <1>7, <1>4, OMaxEq
<1>9. O!MaxStageEntrySeq(View(S), lt) = L  BY <1>5, ViewMaxSeq
<1>10. O!StageEntriesOfTerm(View(S), lt) = {RecOf(S, lt, k) : k \in 1..L}  BY <1>5, ViewOfTerm
<1>11. O!LatestStageEntry(View(S)) = CHOOSE entry \in {RecOf(S, lt, k) : k \in 1..L} : entry.seq = L
  BY <1>8, <1>9, <1>10 DEF O!LatestStageEntry
<1>12. RecOf(S, lt, L) \in {RecOf(S, lt, k) : k \in 1..L} /\ RecOf(S, lt, L).seq = L
  BY <1>6, <1>5 DEF RecOf
<1>13. \A x \in {RecOf(S, lt, k) : k \in 1..L} : x.seq = L => x = RecOf(S, lt, L)
  <2> SUFFICES ASSUME NEW k \in 1..L, RecOf(S, lt, k).seq = L PROVE RecOf(S, lt, k) = RecOf(S, lt, L)  OBVIOUS
  <2>1. k = L  BY DEF RecOf
  <2> QED BY <2>1
<1>14. (CHOOSE entry \in {RecOf(S, lt, k) : k \in 1..L} : entry.seq = L) = RecOf(S, lt, L)  BY <1>12, <1>13
<1> QED BY <1>5, <1>11, <1>14

LEMMA BehindView ==
  ASSUME NEW S \in [Nat -> SetS], SuppB(S), NEW xlog
  PROVE  O!IsLogBehindStages(xlog, View(S)) <=> IsLogBehindStages(xlog, S)
<1>1. CASE ~HasStage(S)  BY <1>1, ViewNonEmpty DEF O!IsLogBehindStages, IsLogBehindStages
<1>2. CASE HasStage(S)
  <2> DEFINE lt == LatestStageTerm(S)
  <2>1. lt \in Nat /\ Len(S[lt].values) > 0 /\ O!LatestStageEntry(View(S)) = RecOf(S, lt, Len(S[lt].values))
    BY <1>2, LatestView
  <2>2. O!LastLogIfCanonicalized(O!LatestStageEntry(View(S))) = LastLogIfCanonicalized(lt, S[lt])
    BY <2>1 DEF O!LastLogIfCanonicalized, LastLogIfCanonicalized, RecOf
  <2>3. View(S) # {}  BY <1>2, ViewNonEmpty
  <2> QED BY <1>2, <2>2, <2>3 DEF O!IsLogBehindStages, IsLogBehindStages, O!LastLog, LastLog, O!LastTerm, LastTerm, O!\succeq, \succeq
<1> QED BY <1>1, <1>2

LEMMA ReadyLeadView ==
  ASSUME NEW S \in [Nat -> SetS], SuppB(S), NEW xlog
  PROVE  O!IsLogReadyForLeadership(xlog, View(S)) <=> IsLogReadyForLeadership(xlog, S)
<1>1. CASE ~IsLogBehindStages(xlog, S)
  <2>1. ~O!IsLogBehindStages(xlog, View(S))  BY <1>1, BehindView
  <2> QED BY <1>1, <2>1 DEF O!IsLogReadyForLeadership, IsLogReadyForLeadership
<1>2. CASE IsLogBehindStages(xlog, S)
  <2>1. HasStage(S)  BY <1>2 DEF IsLogBehindStages
  <2> DEFINE lt == LatestStageTerm(S)
  <2>2. lt \in Nat /\ Len(S[lt].values) > 0 /\ O!LatestStageEntry(View(S)) = RecOf(S, lt, Len(S[lt].values))
    BY <2>1, LatestView
  <2>3. O!IsLogBehindStages(xlog, View(S))  BY <1>2, BehindView
  <2> QED BY <1>2, <2>2, <2>3 DEF O!IsLogReadyForLeadership, IsLogReadyForLeadership, RecOf
<1> QED BY <1>1, <1>2

LEMMA CLEView ==
  ASSUME NEW S \in [Nat -> SetS], NEW u \in Nat
  PROVE  O!CanonicalLogEntries(View(S), u) = CanonicalLogEntries(S, u)
<1> DEFINE L == Len(S[u].values)
<1>1. L \in Nat  BY SetSFacts
<1>2. O!MaxStageEntrySeq(View(S), u) = L  BY ViewMaxSeq
<1>3. \A k \in 1..L : (CHOOSE entry \in O!StageEntriesOfTerm(View(S), u) : entry.seq = k).value = S[u].values[k]
  <2> SUFFICES ASSUME NEW k \in 1..L
               PROVE  (CHOOSE entry \in O!StageEntriesOfTerm(View(S), u) : entry.seq = k).value = S[u].values[k]
    OBVIOUS
  <2>1. O!StageEntriesOfTerm(View(S), u) = {RecOf(S, u, q) : q \in 1..L}  BY ViewOfTerm
  <2>2. (CHOOSE entry \in {RecOf(S, u, q) : q \in 1..L} : entry.seq = k) = RecOf(S, u, k)
    <3>1. RecOf(S, u, k) \in {RecOf(S, u, q) : q \in 1..L} /\ RecOf(S, u, k).seq = k  BY DEF RecOf
    <3>2. \A x \in {RecOf(S, u, q) : q \in 1..L} : x.seq = k => x = RecOf(S, u, k)
      <4> SUFFICES ASSUME NEW q \in 1..L, RecOf(S, u, q).seq = k PROVE RecOf(S, u, q) = RecOf(S, u, k)  OBVIOUS
      <4>1. q = k  BY DEF RecOf
      <4> QED BY <4>1
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2 DEF RecOf
<1> QED BY <1>2, <1>3 DEF O!CanonicalLogEntries, CanonicalLogEntries

LEMMA CanonView ==
  ASSUME NEW S \in [Nat -> SetS], SuppB(S), NEW xlog
  PROVE  O!Canonicalize(xlog, View(S)) = Canonicalize(xlog, S)
<1>1. CASE ~IsLogBehindStages(xlog, S)
  <2>1. ~O!IsLogBehindStages(xlog, View(S))  BY <1>1, BehindView
  <2> QED BY <1>1, <2>1 DEF O!Canonicalize, Canonicalize
<1>2. CASE IsLogBehindStages(xlog, S)
  <2>1. HasStage(S)  BY <1>2 DEF IsLogBehindStages
  <2> DEFINE lt == LatestStageTerm(S)
  <2>2. lt \in Nat /\ Len(S[lt].values) > 0 /\ O!LatestStageEntry(View(S)) = RecOf(S, lt, Len(S[lt].values))
    BY <2>1, LatestView
  <2>3. O!IsLogBehindStages(xlog, View(S))  BY <1>2, BehindView
  <2>4. O!CanonicalLogEntries(View(S), lt) = CanonicalLogEntries(S, lt)  BY <2>2, CLEView
  <2> QED BY <1>2, <2>2, <2>3, <2>4 DEF O!Canonicalize, Canonicalize, RecOf
<1> QED BY <1>1, <1>2

LEMMA ExtAt ==
  ASSUME NEW a \in SetS, NEW b \in SetS, Ext(a, b), NEW k \in 1..Len(a.values)
  PROVE  /\ a.values[k] = b.values[k] /\ a.baseIndex = b.baseIndex /\ a.baseTerm = b.baseTerm
<1>1. Len(a.values) \in Nat  BY SetSFacts
<1>2. Len(a.values) > 0  BY <1>1, SMT
<1> QED BY <1>2 DEF Ext

\* The sequences collected by a candidate share a common prefix among those of the same term.
LEMMA VoterCons ==
  ASSUME PF, NEW i \in Server, NEW j \in Server, NEW j2 \in Server, NEW u \in Nat, NEW k \in Nat,
         1 <= k, k <= Len(voterStageLog[i][j][u].values), k <= Len(voterStageLog[i][j2][u].values)
  PROVE  RecOf(voterStageLog[i][j], u, k) = RecOf(voterStageLog[i][j2], u, k)
<1>0. PFa /\ PFi  BY DEF PF
<1>1. voterStageLog[i][j][u] \in SetS /\ voterStageLog[i][j2][u] \in SetS  BY <1>0 DEF PFa
<1>2. Len(voterStageLog[i][j][u].values) \in Nat /\ Len(voterStageLog[i][j2][u].values) \in Nat  BY <1>1, SetSFacts
<1>3. Ne(voterStageLog[i][j][u]) /\ Ne(voterStageLog[i][j2][u])  BY <1>2, SMT DEF Ne
<1>4. ProleptorOf(u) \in Server /\ Ext(voterStageLog[i][j][u], stageLog[ProleptorOf(u)][u])
      /\ Ext(voterStageLog[i][j2][u], stageLog[ProleptorOf(u)][u])
  BY <1>3, <1>0 DEF PFi
<1>5. k \in 1..Len(voterStageLog[i][j][u].values) /\ k \in 1..Len(voterStageLog[i][j2][u].values)  BY <1>2, SMT
<1>6a. stageLog[ProleptorOf(u)][u] \in SetS  BY <1>4, <1>0 DEF PFa
<1>6b. voterStageLog[i][j][u].values[k] = stageLog[ProleptorOf(u)][u].values[k]
       /\ voterStageLog[i][j][u].baseIndex = stageLog[ProleptorOf(u)][u].baseIndex
       /\ voterStageLog[i][j][u].baseTerm = stageLog[ProleptorOf(u)][u].baseTerm
  BY <1>1, <1>4, <1>5, <1>6a, ExtAt
<1>6c. voterStageLog[i][j2][u].values[k] = stageLog[ProleptorOf(u)][u].values[k]
       /\ voterStageLog[i][j2][u].baseIndex = stageLog[ProleptorOf(u)][u].baseIndex
       /\ voterStageLog[i][j2][u].baseTerm = stageLog[ProleptorOf(u)][u].baseTerm
  BY <1>1, <1>4, <1>5, <1>6a, ExtAt
<1>6. TRUE  OBVIOUS
<1> QED BY <1>6b, <1>6c DEF RecOf

LEMMA ShiftMax ==
  ASSUME NEW A \in SUBSET Nat, NEW b \in Nat, NEW N \in Nat, \A x \in A : x <= N, A # {}
  PROVE  Max({b + x : x \in A}) = b + Max(A)
<1>1. Max(A) \in A /\ \A x \in A : x <= Max(A)  BY MaxProps
<1> DEFINE C == {b + x : x \in A}
<1>2. C \in SUBSET Nat /\ C # {} /\ \A y \in C : y <= b + N  BY <1>1, SMT
<1>3. Max(C) \in C /\ \A y \in C : y <= Max(C)  BY <1>2, MaxProps, SMT
<1>4. b + Max(A) \in C  BY <1>1
<1>5. PICK x0 \in A : Max(C) = b + x0  BY <1>3
<1> QED BY <1>1, <1>3, <1>4, <1>5, SMT

LEMMA AckView ==
  ASSUME TypeOK, PF, NEW i \in Server
  PROVE  O!StageAckedIndex(i) = StageAckedIndex(i)
<1> DEFINE u == currentTerm[i]
<1> DEFINE s == stageLog[i][u]
<1>0. PFa  BY DEF PF
<1>1. s \in SetS /\ u \in Nat /\ stageLog[i] \in [Nat -> SetS]  BY <1>0 DEF PFa, TypeOK
<1> DEFINE Agree(seq) == {i} \cup {k \in Server : stageMatchSeq[i][k] >= seq}
<1> DEFINE agreeSeqs == {seq \in 1..Len(s.values) : Agree(seq) \in SuperQuorum}
<1> DEFINE agreeEntries == {entry \in O!StageEntriesOfTerm(SE[i], u) : Agree(entry.seq) \in SuperQuorum}
<1>2. SE[i] = View(stageLog[i])  BY DEF SE
<1>3. agreeEntries = {RecOf(stageLog[i], u, k) : k \in agreeSeqs}
  <2>1. O!StageEntriesOfTerm(SE[i], u) = {RecOf(stageLog[i], u, k) : k \in 1..Len(s.values)}  BY <1>2, <1>1, ViewOfTerm
  <2>2. \A k \in 1..Len(s.values) : RecOf(stageLog[i], u, k).seq = k  BY DEF RecOf
  <2>3. \A e \in agreeEntries : e \in {RecOf(stageLog[i], u, k) : k \in agreeSeqs}
    <3> SUFFICES ASSUME NEW e \in agreeEntries PROVE e \in {RecOf(stageLog[i], u, k) : k \in agreeSeqs}  OBVIOUS
    <3>1. e \in {RecOf(stageLog[i], u, k) : k \in 1..Len(s.values)} /\ Agree(e.seq) \in SuperQuorum  BY <2>1
    <3>2. PICK k \in 1..Len(s.values) : e = RecOf(stageLog[i], u, k)  BY <3>1
    <3> QED BY <3>1, <3>2, <2>2
  <2>4. \A k \in agreeSeqs : RecOf(stageLog[i], u, k) \in agreeEntries
    <3> SUFFICES ASSUME NEW k \in agreeSeqs PROVE RecOf(stageLog[i], u, k) \in agreeEntries  OBVIOUS
    <3>1. k \in 1..Len(s.values) /\ Agree(k) \in SuperQuorum  OBVIOUS
    <3> QED BY <3>1, <2>1, <2>2
  <2> QED BY <2>3, <2>4
<1>4. agreeEntries # {} <=> agreeSeqs # {}  BY <1>3
<1>7. O!StageAckedIndex(i) = IF agreeEntries # {} THEN O!Max({entry.baseIndex + entry.seq : entry \in agreeEntries}) ELSE 0
  BY QEq DEF O!StageAckedIndex, agreeEntries, Agree, u
<1>8. StageAckedIndex(i) = IF agreeSeqs # {} THEN s.baseIndex + Max(agreeSeqs) ELSE 0
  BY DEF StageAckedIndex, agreeSeqs, Agree, s, u
<1>5. CASE agreeSeqs = {}
  <2>1. agreeEntries = {}  BY <1>4, <1>5
  <2> QED BY <2>1, <1>5, <1>7, <1>8
<1>6. CASE agreeSeqs # {}
  <2>1. Len(s.values) \in Nat  BY <1>1, SetSFacts
  <2>2. agreeSeqs \in SUBSET Nat /\ \A x \in agreeSeqs : x <= Len(s.values)  BY <2>1
  <2>3. {entry.baseIndex + entry.seq : entry \in agreeEntries} = {s.baseIndex + k : k \in agreeSeqs}
    BY <1>3 DEF RecOf
  <2>4. s.baseIndex \in Nat  BY <1>1 DEF SetS
  <2>5. Max({s.baseIndex + k : k \in agreeSeqs}) = s.baseIndex + Max(agreeSeqs)
    BY <2>1, <2>2, <2>4, <1>6, ShiftMax
  <2>6. O!Max({entry.baseIndex + entry.seq : entry \in agreeEntries}) = Max({s.baseIndex + k : k \in agreeSeqs})
    BY <2>3, OMaxEq
  <2> QED BY <1>4, <1>6, <1>7, <1>8, <2>5, <2>6
<1> QED BY <1>5, <1>6

LEMMA HoldersEq ==
  ASSUME PF, NEW i \in Server, NEW j0 \in Server, NEW u \in Nat, NEW k \in Nat,
         1 <= k, k <= Len(voterStageLog[i][j0][u].values)
  PROVE  O!StageEntryHolders(i, RecOf(voterStageLog[i][j0], u, k)) = StageEntryHolders(i, u, k)
<1> DEFINE e == RecOf(voterStageLog[i][j0], u, k)
<1>0. PFa  BY DEF PF
<1>1. \A j \in Server : voterStageLog[i][j] \in [Nat -> SetS]  BY <1>0 DEF PFa
<1>2. \A j \in Server : (e \in View(voterStageLog[i][j])) <=> k <= Len(voterStageLog[i][j][u].values)
  <2> SUFFICES ASSUME NEW j \in Server
               PROVE  (e \in View(voterStageLog[i][j])) <=> k <= Len(voterStageLog[i][j][u].values)
    OBVIOUS
  <2>0. e.term = u /\ e.seq = k  BY DEF RecOf
  <2>1. ASSUME e \in View(voterStageLog[i][j]) PROVE k <= Len(voterStageLog[i][j][u].values)
    BY <2>1, <2>0, <1>1, ViewFields
  <2>2. ASSUME k <= Len(voterStageLog[i][j][u].values) PROVE e \in View(voterStageLog[i][j])
    <3>1. Len(voterStageLog[i][j][u].values) \in Nat  BY <1>1, SetSFacts
    <3>2. k \in 1..Len(voterStageLog[i][j][u].values)  BY <2>2, <3>1
    <3>3. e = RecOf(voterStageLog[i][j], u, k)  BY <2>2, <3>2, VoterCons
    <3> QED BY <3>2, <3>3, ViewRec
  <2> QED BY <2>1, <2>2
<1>3. {j \in Server : e \in VSE[i][j]} = {j \in Server : Len(voterStageLog[i][j][u].values) >= k}
  BY <1>2 DEF VSE
<1>4. e.term = u  BY DEF RecOf
<1> QED BY <1>3, <1>4 DEF O!StageEntryHolders, StageEntryHolders

LEMMA CSEView ==
  ASSUME TypeOK, PF, NEW i \in Server
  PROVE  O!CanonicalizableStageEntries(i) = View(CanonicalizableStages(i))
<1> DEFINE Z == CanonicalizableStages(i)
<1>0. PFa /\ PFi  BY DEF PF
<1>1. Z \in [Nat -> SetS]  BY CanonSupport
<1>2. \A e \in O!CanonicalizableStageEntries(i) : e \in View(Z)
  <2> SUFFICES ASSUME NEW e \in O!CanonicalizableStageEntries(i) PROVE e \in View(Z)  OBVIOUS
  <2>1. e \in UNION {VSE[i][j] : j \in Server} /\ O!StageEntryHolders(i, e) \in O!Quorum
    BY DEF O!CanonicalizableStageEntries
  <2>2. PICK j0 \in Server : e \in View(voterStageLog[i][j0])  BY <2>1 DEF VSE
  <2>3. voterStageLog[i][j0] \in [Nat -> SetS]  BY <1>0 DEF PFa
  <2>4. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(voterStageLog[i][j0][e.term].values)
        /\ e = RecOf(voterStageLog[i][j0], e.term, e.seq)
    BY <2>2, <2>3, ViewFields
  <2> DEFINE u == e.term
  <2> DEFINE k == e.seq
  <2>5. StageEntryHolders(i, u, k) \in Quorum
    BY <2>1, <2>4, HoldersEq, QEq
  <2>6. LongestReported(i, u) \in SetS /\ (\E j \in Server : LongestReported(i, u) = voterStageLog[i][j][u])
        /\ \A j \in Server : Len(voterStageLog[i][j][u].values) <= Len(LongestReported(i, u).values)
    BY <1>0, <2>4, LongestProps
  <2>7. PICK js \in Server : LongestReported(i, u) = voterStageLog[i][js][u]  BY <2>6
  <2>8a. voterStageLog[i][js][u] \in SetS /\ voterStageLog[i][j0][u] \in SetS  BY <1>0, <2>4 DEF PFa
  <2>8. Len(voterStageLog[i][js][u].values) \in Nat /\ Len(voterStageLog[i][j0][u].values) \in Nat
    BY <2>8a, SetSFacts
  <2>9. k <= Len(LongestReported(i, u).values)  BY <2>4, <2>6, <2>8, <2>7, SMT
  <2>10. k <= CanonicalizableLen(i, u)  BY <1>0, <2>4, <2>9, <2>5, <2>8, CanonLenProps, SMT
  <2>11. k <= Len(voterStageLog[i][js][u].values)  BY <2>9, <2>7
  <2>12. e = RecOf(voterStageLog[i][js], u, k)  BY <2>4, <2>11, <2>8, VoterCons
  <2>13. Z[u].baseIndex = voterStageLog[i][js][u].baseIndex /\ Z[u].baseTerm = voterStageLog[i][js][u].baseTerm
         /\ Len(Z[u].values) = CanonicalizableLen(i, u)
         /\ \A q \in 1..CanonicalizableLen(i, u) : Z[u].values[q] = voterStageLog[i][js][u].values[q]
    BY <1>0, <2>4, <2>7, CanonStagesProps
  <2>14. k \in 1..Len(Z[u].values)  BY <2>10, <2>13, <2>4, CanonLenProps, <1>0, SMT
  <2>15. e = RecOf(Z, u, k)  BY <2>12, <2>13, <2>10, <2>4 DEF RecOf
  <2> QED BY <2>14, <2>15, <2>4, ViewRec
<1>3. \A e \in View(Z) : e \in O!CanonicalizableStageEntries(i)
  <2> SUFFICES ASSUME NEW e \in View(Z) PROVE e \in O!CanonicalizableStageEntries(i)  OBVIOUS
  <2>1. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(Z[e.term].values) /\ e = RecOf(Z, e.term, e.seq)
    BY <1>1, ViewFields
  <2> DEFINE u == e.term
  <2> DEFINE k == e.seq
  <2>2. Len(Z[u].values) = CanonicalizableLen(i, u) /\ CanonicalizableLen(i, u) <= Len(LongestReported(i, u).values)
        /\ CanonicalizableLen(i, u) \in Nat
    BY <1>0, <2>1, CanonStagesProps, CanonLenProps
  <2>3. LongestReported(i, u) \in SetS /\ Len(LongestReported(i, u).values) \in Nat  BY <1>0, <2>1, LongestProps, SetSFacts
  <2>4. PICK js \in Server : LongestReported(i, u) = voterStageLog[i][js][u]  BY <1>0, <2>1, LongestProps
  <2>5. k <= Len(voterStageLog[i][js][u].values) /\ Len(voterStageLog[i][js][u].values) \in Nat
    BY <2>1, <2>2, <2>3, <2>4, SMT
  <2>6. Z[u].baseIndex = voterStageLog[i][js][u].baseIndex /\ Z[u].baseTerm = voterStageLog[i][js][u].baseTerm
        /\ \A q \in 1..CanonicalizableLen(i, u) : Z[u].values[q] = voterStageLog[i][js][u].values[q]
    BY <1>0, <2>1, <2>4, CanonStagesProps
  <2>7. e = RecOf(voterStageLog[i][js], u, k)  BY <2>1, <2>2, <2>6 DEF RecOf
  <2>8. e \in View(voterStageLog[i][js])  BY <2>5, <2>1, <2>7, ViewRec
  <2>9. StageEntryHolders(i, u, k) \in Quorum
    <3>1. CanonicalizableLen(i, u) >= 1  BY <2>1, <2>2, SMT
    <3>2. StageEntryHolders(i, u, CanonicalizableLen(i, u)) \in Quorum  BY <1>0, <2>1, <3>1, CanonLenProps
    <3>3. Ne(voterStageLog[i][js][u])  BY <2>5, <2>1 DEF Ne, SMT
    <3>4. ProleptorOf(u) \in Server  BY <3>3, <1>0, <2>1 DEF PFi
    <3>5. StageEntryHolders(i, u, CanonicalizableLen(i, u)) \subseteq StageEntryHolders(i, u, k)
      <4> SUFFICES ASSUME NEW j \in StageEntryHolders(i, u, CanonicalizableLen(i, u)) PROVE j \in StageEntryHolders(i, u, k)  OBVIOUS
      <4>1. CASE j = ProleptorOf(u)  BY <4>1 DEF StageEntryHolders
      <4>2. CASE j # ProleptorOf(u)
        <5>1. j \in Server /\ Len(voterStageLog[i][j][u].values) >= CanonicalizableLen(i, u)  BY <4>2 DEF StageEntryHolders
        <5>2. voterStageLog[i][j][u] \in SetS  BY <5>1, <2>1, <1>0 DEF PFa
        <5>3. Len(voterStageLog[i][j][u].values) \in Nat  BY <5>2, SetSFacts
        <5> QED BY <5>1, <5>3, <2>1, <2>2, SMT DEF StageEntryHolders
      <4> QED BY <4>1, <4>2
    <3>6. StageEntryHolders(i, u, k) \subseteq Server
      BY <3>4 DEF StageEntryHolders
    <3> QED BY <3>2, <3>5, <3>6, QuorumSuperset DEF Quorum
  <2>10. O!StageEntryHolders(i, e) = StageEntryHolders(i, u, k)  BY <2>5, <2>1, <2>7, HoldersEq
  <2> QED BY <2>8, <2>9, <2>10, QEq DEF O!CanonicalizableStageEntries, VSE
<1> QED BY <1>2, <1>3
=============================================================================
