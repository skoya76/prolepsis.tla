------------------------------ MODULE ProlepsisLM3 ------------------------------
(***************************************************************************)
(* Log Matching: stability of S_u = baseLog_u ++ run_u(1..m_u) under the   *)
(* steps (it only grows by a prefix) and inheritance of the position-wise  *)
(* invariants.                                                             *)
(***************************************************************************)
EXTENDS ProlepsisLM2

LEMMA ChooseExt ==
  ASSUME NEW S, NEW T, NEW k, \A x : (x \in S /\ x.seq = k) <=> (x \in T /\ x.seq = k)
  PROVE  (CHOOSE x \in S : x.seq = k) = (CHOOSE x \in T : x.seq = k)
<1> QED OBVIOUS

LEMMA CLEEntry ==
  ASSUME NEW E, StgSet(E), BoundOK(E), NEW u \in Nat, NEW k \in 1..MaxStageEntrySeq(E, u)
  PROVE  CanonicalLogEntries(E, u)[k] = [term |-> u,
          value |-> (CHOOSE entry \in StageEntriesOfTerm(E, u) : entry.seq = k).value, canonicalized |-> TRUE]
BY DEF CanonicalLogEntries

LEMMA CLEAppend ==
  ASSUME NEW E, NEW E2, NEW u \in Nat, NEW en,
         StgSet(E), BoundOK(E), StgSet(E2), BoundOK(E2),
         E2 = E \cup {en}, en.term = u, en \in E2, StgOK(en),
         en.seq = MaxStageEntrySeq(E, u) + 1
  PROVE  Pre(CanonicalLogEntries(E, u), CanonicalLogEntries(E2, u))
<1> DEFINE M == MaxStageEntrySeq(E, u)
<1>1. M \in Nat /\ (\A x \in StageEntriesOfTerm(E, u) : x.seq <= M)  BY MaxSeqProps
<1>2. MaxStageEntrySeq(E2, u) \in Nat /\ (\A x \in StageEntriesOfTerm(E2, u) : x.seq <= MaxStageEntrySeq(E2, u))
      /\ (StageEntriesOfTerm(E2, u) # {} =>
            (MaxStageEntrySeq(E2, u) >= 1 /\ (\E x \in StageEntriesOfTerm(E2, u) : x.seq = MaxStageEntrySeq(E2, u))))
  BY MaxSeqProps
<1>3. en \in StageEntriesOfTerm(E2, u)  BY DEF StageEntriesOfTerm
<1>4. MaxStageEntrySeq(E2, u) = M + 1
  <2>1. MaxStageEntrySeq(E2, u) >= M + 1  BY <1>2, <1>3, <1>1 DEF StgOK
  <2>2. PICK x \in StageEntriesOfTerm(E2, u) : x.seq = MaxStageEntrySeq(E2, u)  BY <1>2, <1>3
  <2>3. x = en \/ x \in StageEntriesOfTerm(E, u)  BY <2>2 DEF StageEntriesOfTerm
  <2>4. M \in Nat /\ MaxStageEntrySeq(E2, u) \in Nat  BY <1>1, <1>2
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <1>1, SMT DEF StgOK
<1>5. Typed(CanonicalLogEntries(E, u)) /\ Len(CanonicalLogEntries(E, u)) = M  BY CLETyped
<1>6. Typed(CanonicalLogEntries(E2, u)) /\ Len(CanonicalLogEntries(E2, u)) = M + 1  BY <1>4, CLETyped
<1>8. M \in Nat  BY <1>1
<1>7. \A k \in 1..M : CanonicalLogEntries(E, u)[k] = CanonicalLogEntries(E2, u)[k]
  <2> SUFFICES ASSUME NEW k \in 1..M
               PROVE  CanonicalLogEntries(E, u)[k] = CanonicalLogEntries(E2, u)[k]
    OBVIOUS
  <2>1. CanonicalLogEntries(E, u)[k] = [term |-> u,
          value |-> (CHOOSE entry \in StageEntriesOfTerm(E, u) : entry.seq = k).value, canonicalized |-> TRUE]
    BY CLEEntry
  <2>2a. k \in 1..MaxStageEntrySeq(E2, u)  BY <1>4, <1>8, SMT
  <2>2. CanonicalLogEntries(E2, u)[k] = [term |-> u,
          value |-> (CHOOSE entry \in StageEntriesOfTerm(E2, u) : entry.seq = k).value, canonicalized |-> TRUE]
    BY <2>2a, CLEEntry
  <2>3. \A x : (x \in StageEntriesOfTerm(E, u) /\ x.seq = k) <=> (x \in StageEntriesOfTerm(E2, u) /\ x.seq = k)
    BY <1>8, SMT DEF StageEntriesOfTerm, StgOK
  <2>4. (CHOOSE entry \in StageEntriesOfTerm(E, u) : entry.seq = k)
        = (CHOOSE entry \in StageEntriesOfTerm(E2, u) : entry.seq = k)
    BY <2>3, ChooseExt
  <2> QED BY <2>1, <2>2, <2>4
<1> QED BY <1>5, <1>6, <1>7, <1>8 DEF Pre


LEMMA PreConcatMono ==
  ASSUME NEW b, NEW c, NEW c2, Typed(b), Typed(c), Typed(c2), Pre(c, c2)
  PROVE  Pre(b \o c, b \o c2)
<1>1. Typed(b \o c) /\ Len(b \o c) = Len(b) + Len(c)
      /\ (\A k \in 1..Len(b) : (b \o c)[k] = b[k])
      /\ (\A k \in 1..Len(c) : (b \o c)[Len(b) + k] = c[k])
  BY TypedConcat
<1>2. Typed(b \o c2) /\ Len(b \o c2) = Len(b) + Len(c2)
      /\ (\A k \in 1..Len(b) : (b \o c2)[k] = b[k])
      /\ (\A k \in 1..Len(c2) : (b \o c2)[Len(b) + k] = c2[k])
  BY TypedConcat
<1>3. Len(b) \in Nat /\ Len(c) \in Nat /\ Len(c2) \in Nat  BY TypedLen
<1>4. \A k \in 1..Len(b \o c) : (b \o c)[k] = (b \o c2)[k]
  <2> SUFFICES ASSUME NEW k \in 1..Len(b \o c) PROVE (b \o c)[k] = (b \o c2)[k]  OBVIOUS
  <2>1. CASE k <= Len(b)  BY <2>1, <1>1, <1>2
  <2>2. CASE ~(k <= Len(b))
    <3>1. k - Len(b) \in 1..Len(c)  BY <2>2, <1>1, <1>3
    <3>2. k - Len(b) \in 1..Len(c2)  BY <3>1, <1>3 DEF Pre
    <3>3. (b \o c)[Len(b) + (k - Len(b))] = c[k - Len(b)]  BY <3>1, <1>1
    <3>4. (b \o c2)[Len(b) + (k - Len(b))] = c2[k - Len(b)]  BY <3>2, <1>2
    <3>5. Len(b) + (k - Len(b)) = k  BY <1>3, SMT
    <3>6. c[k - Len(b)] = c2[k - Len(b)]  BY <3>1 DEF Pre
    <3> QED BY <3>3, <3>4, <3>5, <3>6
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Pre

THEOREM SxExt ==
  ASSUME R10, PNext, NEW a \in hb
  PROVE  Pre(Sx(a), Sx(a)')
<1>0. a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3]) /\ ProleptorOf(a[2]) = a[1]  BY DEF R10, R9, B7, HB, H1
<1>0a. IT'  BY ITStep DEF R10, R9, B7
<1> DEFINE p == a[1]
<1> DEFINE u == a[2]
<1>1. StgSet(stageEntries[p]) /\ BoundOK(stageEntries[p])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF R10, R9, B7, IT, ITb, I4
  <2> QED BY <2>1, <1>0 DEF R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
<1>2. StgSet(stageEntries'[p]) /\ BoundOK(stageEntries'[p])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries'[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY <1>0a DEF IT, ITb, I4
  <2> QED BY <2>1, <1>0, <1>0a DEF IT, ITb, I3, StgSet, BoundOK
<1>3. Typed(CanonicalLogEntries(stageEntries[p], u)) /\ Typed(CanonicalLogEntries(stageEntries'[p], u))
  BY <1>0, <1>1, <1>2, CLETyped
<1>4. CASE StageEntriesOfTerm(stageEntries'[p], u) = StageEntriesOfTerm(stageEntries[p], u)
  <2>1. CanonicalLogEntries(stageEntries'[p], u) = CanonicalLogEntries(stageEntries[p], u)  BY <1>4, CLESameSEOT
  <2>2. Typed(Sx(a))  BY SxTyped DEF R10
  <2> QED BY <2>1, <2>2, PreRefl DEF Sx
<1>5. CASE StageEntriesOfTerm(stageEntries'[p], u) # StageEntriesOfTerm(stageEntries[p], u)
  <2>1. SStepCases  BY SStep DEF R10, R9, B7
  <2>2. DOMAIN stageEntries = Server  BY DEF R10, R9, B7, IT, ITb, I0
  <2>3. CASE \E i \in Server, v \in Value :
         /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i],
                  seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
    <3>0. PICK i \in Server : \E v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
           /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i],
                  seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <2>3
    <3>1. PICK v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
           /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i],
                  seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <3>0
    <3>2. i = p
      <4> SUFFICES ASSUME i # p PROVE FALSE  OBVIOUS
      <4>1. stageEntries'[p] = stageEntries[p]  BY <3>1, <2>2, <1>0
      <4> QED BY <4>1, <1>5
    <3> DEFINE en == [term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                      baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]
    <3>3. stageEntries'[p] = stageEntries[p] \cup {en}  BY <3>1, <3>2, <2>2, <1>0
    <3>4. en.term = u
      <4> SUFFICES ASSUME en.term # u PROVE FALSE  OBVIOUS
      <4> QED BY <3>3, <1>5 DEF StageEntriesOfTerm
    <3>5. StgOK(en)
      BY <3>3, <1>0a, <1>0 DEF IT, ITb, I3
    <3>5a. en.seq = MaxStageEntrySeq(stageEntries[p], u) + 1  BY <3>2, <3>4 DEF en
    <3>5b. en \in stageEntries'[p]  BY <3>3
    <3>6. Pre(CanonicalLogEntries(stageEntries[p], u), CanonicalLogEntries(stageEntries'[p], u))
      BY <3>3, <3>4, <3>5, <3>5a, <3>5b, <1>0, <1>1, <1>2, CLEAppend
    <3> QED BY <3>6, <1>0, <1>3, PreConcatMono DEF Sx
  <2>4. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>
    <3>0. PICK i \in Server : \E j \in Server : \E m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>  BY <2>4
    <3>1. PICK j \in Server : \E m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>  BY <3>0
    <3>2. PICK m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>  BY <3>1
    <3>3. m.mentry.term = m.mterm /\ j # i /\ ProleptorOf(m.mterm) = j  BY <3>2 DEF R10, R9, B7, JB, JB2, JB2one
    <3> QED BY <3>2, <3>3, <2>2, <1>0, <1>5 DEF StageEntriesOfTerm
  <2> QED BY <2>1, <2>3, <2>4, <1>5 DEF SStepCases
<1> QED BY <1>4, <1>5

=============================================================================
