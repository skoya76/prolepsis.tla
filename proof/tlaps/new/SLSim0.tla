------------------------------ MODULE SLSim0 ------------------------------
(***************************************************************************)
(* Lemmas on how the mapped state (SE, VSE, MB) changes in one step. *)
(***************************************************************************)
EXTENDS SLBag

LEMMA BagOKCur ==
  ASSUME PF, EX
  PROVE  BagOK(messages)
<1> SUFFICES ASSUME NEW m \in DOMAIN messages PROVE GM(m)  BY DEF BagOK
<1>1. EXm(m)  BY DEF EX
<1>2. m.mtype = RequestVoteResponse => m.mstageLog \in [Nat -> SetS]  BY DEF PF, PFh, RVMsg
<1> QED BY <1>1, <1>2 DEF GM

LEMMA ViewAppendRow ==
  ASSUME NEW S \in [Nat -> SetS], NEW u \in Nat, NEW new \in SetS, Ext(S[u], new),
         Len(new.values) = Len(S[u].values) + 1
  PROVE  /\ [S EXCEPT ![u] = new] \in [Nat -> SetS]
         /\ View([S EXCEPT ![u] = new]) = View(S) \cup {RecOf([S EXCEPT ![u] = new], u, Len(new.values))}
<1> DEFINE S2 == [S EXCEPT ![u] = new]
<1> DEFINE L == Len(S[u].values)
<1>1. S2 \in [Nat -> SetS]  OBVIOUS
<1>2. \A w \in Nat : S2[w] = IF w = u THEN new ELSE S[w]  OBVIOUS
<1>3. L \in Nat /\ Len(new.values) \in Nat  BY SetSFacts
<1>4. \A w \in Nat : Ext(S[w], S2[w])
  <2> SUFFICES ASSUME NEW w \in Nat PROVE Ext(S[w], S2[w])  OBVIOUS
  <2>1. CASE w = u  BY <2>1, <1>2
  <2>2. CASE w # u  BY <2>2, <1>2, ExtRefl
  <2> QED BY <2>1, <2>2
<1>5. View(S) \subseteq View(S2)  BY <1>1, <1>4, ViewExtMono
<1>6. RecOf(S2, u, Len(new.values)) \in View(S2)  BY <1>1, <1>2, <1>3, ViewRec
<1>7. \A e \in View(S2) : e \in View(S) \/ e = RecOf(S2, u, Len(new.values))
  <2> SUFFICES ASSUME NEW e \in View(S2) PROVE e \in View(S) \/ e = RecOf(S2, u, Len(new.values))  OBVIOUS
  <2>1. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(S2[e.term].values) /\ e = RecOf(S2, e.term, e.seq)
    BY <1>1, ViewFields
  <2>2. CASE e.term # u
    <3>1. S2[e.term] = S[e.term]  BY <2>2, <1>2, <2>1
    <3>2. e = RecOf(S, e.term, e.seq) /\ e.seq \in 1..Len(S[e.term].values)  BY <2>1, <3>1 DEF RecOf
    <3> QED BY <3>2, <2>1, ViewRec
  <2>3. CASE e.term = u /\ e.seq <= L
    <3>1. Ext(S[u], new) /\ e.seq \in 1..L  BY <2>1, <2>3, <1>3
    <3>2. Len(S[u].values) > 0  BY <3>1, <1>3, SMT
    <3>3. new.values[e.seq] = S[u].values[e.seq] /\ new.baseIndex = S[u].baseIndex /\ new.baseTerm = S[u].baseTerm
      BY <3>1, <3>2 DEF Ext
    <3>4. e = RecOf(S, u, e.seq)  BY <2>1, <2>3, <3>3, <1>2 DEF RecOf
    <3> QED BY <3>1, <3>4, ViewRec
  <2>4. CASE e.term = u /\ ~(e.seq <= L)
    <3>1. e.seq = Len(new.values)  BY <2>4, <2>1, <1>2, <1>3, SMT
    <3> QED BY <3>1, <2>1, <2>4
  <2> QED BY <2>2, <2>3, <2>4
<1> QED BY <1>1, <1>5, <1>6, <1>7

LEMMA ViewLonger ==
  ASSUME PF, NEW i \in Server, NEW j \in Server, NEW b \in [Nat -> SetS],
         \A w \in Nat : Ne(b[w]) =>
            /\ ProleptorOf(w) \in Server
            /\ Ext(b[w], stageLog[ProleptorOf(w)][w])
  PROVE  LET M == [w \in Nat |-> LongerStage(voterStageLog[i][j][w], b[w])]
         IN /\ M \in [Nat -> SetS]
            /\ View(M) = View(voterStageLog[i][j]) \cup View(b)
<1> DEFINE a == voterStageLog[i][j]
<1> DEFINE M == [w \in Nat |-> LongerStage(a[w], b[w])]
<1>0. PFa /\ PFi  BY DEF PF
<1>1. a \in [Nat -> SetS]  BY <1>0 DEF PFa
<1>2. M \in [Nat -> SetS]  BY <1>1 DEF LongerStage
<1>3. \A w \in Nat : M[w] = a[w] \/ M[w] = b[w]  BY DEF LongerStage
\* Both sequences are prefixes of the proleptor's sequence, so the shorter one is a prefix of the longer one.
<1>4. \A w \in Nat : Ext(a[w], M[w]) /\ Ext(b[w], M[w])
  <2> SUFFICES ASSUME NEW w \in Nat PROVE Ext(a[w], M[w]) /\ Ext(b[w], M[w])  OBVIOUS
  <2>1. a[w] \in SetS /\ b[w] \in SetS  BY <1>1
  <2>2. Len(a[w].values) \in Nat /\ Len(b[w].values) \in Nat  BY <2>1, SetSFacts
  <2>3. CASE Len(a[w].values) >= Len(b[w].values)
    <3>1. M[w] = a[w]  BY <2>3 DEF LongerStage
    <3>2. Ext(a[w], a[w])  BY <2>1, ExtRefl
    <3>3. Ext(b[w], a[w])
      <4>1. CASE Len(b[w].values) = 0  BY <4>1, <2>2 DEF Ext
      <4>2. CASE Len(b[w].values) > 0
        <5>1. Ne(a[w]) /\ Ne(b[w])  BY <4>2, <2>3, <2>2 DEF Ne
        <5>2. ProleptorOf(w) \in Server /\ Ext(b[w], stageLog[ProleptorOf(w)][w]) /\ Ext(a[w], stageLog[ProleptorOf(w)][w])
          BY <5>1, <1>0 DEF PFi
        <5>3. \A k \in 1..Len(b[w].values) : b[w].values[k] = a[w].values[k]
          <6> SUFFICES ASSUME NEW k \in 1..Len(b[w].values) PROVE b[w].values[k] = a[w].values[k]  OBVIOUS
          <6>1. k \in 1..Len(a[w].values)  BY <2>3, <2>2
          <6> QED BY <5>2, <6>1, <1>0, <2>1 DEF Ext
        <5>4. a[w].baseIndex = b[w].baseIndex /\ a[w].baseTerm = b[w].baseTerm
          BY <5>2, <5>1, <2>2 DEF Ext, Ne
        <5> QED BY <5>3, <5>4, <2>3, <2>2 DEF Ext
      <4> QED BY <4>1, <4>2, <2>2, SMT
    <3> QED BY <3>1, <3>2, <3>3
  <2>4. CASE ~(Len(a[w].values) >= Len(b[w].values))
    <3>1. M[w] = b[w]  BY <2>4 DEF LongerStage
    <3>2. Ext(b[w], b[w])  BY <2>1, ExtRefl
    <3>3. Ext(a[w], b[w])
      <4>1. CASE Len(a[w].values) = 0  BY <4>1, <2>2 DEF Ext
      <4>2. CASE Len(a[w].values) > 0
        <5>1. Ne(a[w]) /\ Ne(b[w])  BY <4>2, <2>4, <2>2 DEF Ne
        <5>2. ProleptorOf(w) \in Server /\ Ext(b[w], stageLog[ProleptorOf(w)][w]) /\ Ext(a[w], stageLog[ProleptorOf(w)][w])
          BY <5>1, <1>0 DEF PFi
        <5>3. \A k \in 1..Len(a[w].values) : a[w].values[k] = b[w].values[k]
          <6> SUFFICES ASSUME NEW k \in 1..Len(a[w].values) PROVE a[w].values[k] = b[w].values[k]  OBVIOUS
          <6>1. k \in 1..Len(b[w].values)  BY <2>4, <2>2
          <6> QED BY <5>2, <6>1, <1>0, <2>1 DEF Ext
        <5>4. a[w].baseIndex = b[w].baseIndex /\ a[w].baseTerm = b[w].baseTerm
          BY <5>2, <5>1, <2>2 DEF Ext, Ne
        <5> QED BY <5>3, <5>4, <2>4, <2>2 DEF Ext
      <4> QED BY <4>1, <4>2, <2>2, SMT
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <2>3, <2>4
<1>5. View(a) \subseteq View(M) /\ View(b) \subseteq View(M)  BY <1>1, <1>2, <1>4, ViewExtMono
<1>6. View(M) \subseteq View(a) \cup View(b)
  <2> SUFFICES ASSUME NEW e \in View(M) PROVE e \in View(a) \/ e \in View(b)  OBVIOUS
  <2>1. e.term \in Nat /\ e.seq \in Nat /\ 1 <= e.seq /\ e.seq <= Len(M[e.term].values) /\ e = RecOf(M, e.term, e.seq)
    BY <1>2, ViewFields
  <2>2. CASE M[e.term] = a[e.term]
    <3>1. e = RecOf(a, e.term, e.seq) /\ e.seq \in 1..Len(a[e.term].values)  BY <2>1, <2>2 DEF RecOf
    <3> QED BY <3>1, <2>1, ViewRec
  <2>3. CASE M[e.term] = b[e.term]
    <3>1. e = RecOf(b, e.term, e.seq) /\ e.seq \in 1..Len(b[e.term].values)  BY <2>1, <2>3 DEF RecOf
    <3> QED BY <3>1, <2>1, ViewRec
  <2> QED BY <2>2, <2>3, <1>3, <2>1
<1> QED BY <1>2, <1>5, <1>6

LEMMA OpEq ==
  /\ \A m, B : O!WithMessage(m, B) = WithMessage(m, B)
  /\ \A m, B : O!WithoutMessage(m, B) = WithoutMessage(m, B)
  /\ \A l : O!LastTerm(l) = LastTerm(l)
  /\ \A l : O!LastLog(l) = LastLog(l)
  /\ \A S : O!Min(S) = Min(S)
  /\ \A S : O!Max(S) = Max(S)
  /\ \A i, j, t : O!CanVoteForProleptor(i, j, t) = CanVoteForProleptor(i, j, t)
<1>1. \A m, B : O!WithMessage(m, B) = WithMessage(m, B)  BY DEF O!WithMessage, WithMessage
<1>2. \A m, B : O!WithoutMessage(m, B) = WithoutMessage(m, B)  BY DEF O!WithoutMessage, WithoutMessage
<1>3. \A l : O!LastTerm(l) = LastTerm(l)  BY DEF O!LastTerm, LastTerm
<1>4. \A l : O!LastLog(l) = LastLog(l)  BY DEF O!LastLog, LastLog, O!LastTerm, LastTerm
<1>5. \A S : O!Min(S) = Min(S)  BY DEF O!Min, Min
<1>6. \A S : O!Max(S) = Max(S)  BY DEF O!Max, Max
<1>7. \A i, j, t : O!CanVoteForProleptor(i, j, t) = CanVoteForProleptor(i, j, t)  BY DEF O!CanVoteForProleptor, CanVoteForProleptor
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7
=============================================================================
