------------------------- MODULE ProlepsisTypes -------------------------
(***************************************************************************)
(* Step 0 of the remaining safety proof: helper lemmas (Min, Max on finite *)
(* sets of naturals), and the definitions used by the later modules.       *)
(***************************************************************************)
EXTENDS ProlepsisElection, SequenceTheorems, NaturalsInduction

\* Max of a bounded non-empty set of naturals is attained.
BM(n) == \A S \in SUBSET Nat : (\A s \in S : s <= n) /\ S # {} => \E mx \in S : \A x \in S : x <= mx

LEMMA BMStep ==
  ASSUME NEW n \in Nat, BM(n)
  PROVE  BM(n + 1)
<1> SUFFICES ASSUME NEW S \in SUBSET Nat, \A s \in S : s <= n + 1, S # {}
             PROVE  \E mx \in S : \A x \in S : x <= mx
  BY DEF BM
<1>1. CASE n + 1 \in S
  <2>1. \A x \in S : x <= n + 1  OBVIOUS
  <2> QED BY <1>1, <2>1
<1>2. CASE n + 1 \notin S
  <2>1. \A s \in S : s <= n  BY <1>2
  <2>2. \E mx \in S : \A x \in S : x <= mx  BY <2>1 DEF BM
  <2> QED BY <2>2
<1> QED BY <1>1, <1>2

LEMMA BoundedHasMax ==
  ASSUME NEW S \in SUBSET Nat, NEW B \in Nat, \A s \in S : s <= B, S # {}
  PROVE  \E mx \in S : \A x \in S : x <= mx
<1>1. BM(0)
  <2> SUFFICES ASSUME NEW T \in SUBSET Nat, \A s \in T : s <= 0, T # {}
               PROVE  \E mx \in T : \A x \in T : x <= mx
    BY DEF BM
  <2>1. PICK s0 \in T : TRUE  OBVIOUS
  <2>2. \A x \in T : x <= s0  OBVIOUS
  <2> QED BY <2>1, <2>2
<1>2. \A n \in Nat : BM(n)  BY <1>1, BMStep, NatInduction
<1> QED BY <1>2 DEF BM

LEMMA MaxProps ==
  ASSUME NEW S \in SUBSET Nat, NEW B \in Nat, \A s \in S : s <= B, S # {}
  PROVE  Max(S) \in S /\ \A x \in S : x <= Max(S)
<1>1. PICK mx \in S : \A x \in S : x <= mx  BY BoundedHasMax
<1>2. Max(S) \in S /\ \A y \in S : Max(S) >= y
  BY <1>1 DEF Max
<1> QED BY <1>2

LEMMA MinTwo ==
  ASSUME NEW a \in Nat, NEW b \in Nat
  PROVE  /\ Min({a, b}) \in {a, b}
         /\ Min({a, b}) <= a /\ Min({a, b}) <= b
<1>1. \E x \in {a, b} : \A y \in {a, b} : x <= y
  <2>1. CASE a <= b  BY <2>1
  <2>2. CASE ~(a <= b)  BY <2>2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1 DEF Min


-----------------------------------------------------------------------------
(* Weakly typed logs: a log is a finite sequence whose entries have a      *)
(* natural-number term and a Boolean canonicalized flag (the value field is *)
(* not typed; later modules show that it is determined by stage entries).   *)

Ent(r) == r.term \in Nat /\ r.canonicalized \in BOOLEAN
IsSeq(l) == \E S : l \in Seq(S)
Typed(l) == IsSeq(l) /\ \A k \in 1..Len(l) : Ent(l[k])

LEMMA TypedLen ==
  ASSUME NEW l, Typed(l)
  PROVE  Len(l) \in Nat /\ DOMAIN l = 1..Len(l)
<1>1. PICK S : l \in Seq(S)  BY DEF Typed, IsSeq
<1> QED BY <1>1, LenProperties

LEMMA TypedEmpty == Typed(<<>>)
<1>1. <<>> \in Seq({})  OBVIOUS
<1> QED BY <1>1 DEF Typed, IsSeq

LEMMA TypedAppend ==
  ASSUME NEW l, NEW x, Typed(l), Ent(x)
  PROVE  /\ Typed(Append(l, x))
         /\ Len(Append(l, x)) = Len(l) + 1
         /\ \A k \in 1..Len(l) : Append(l, x)[k] = l[k]
         /\ Append(l, x)[Len(l) + 1] = x
<1>1. PICK S : l \in Seq(S)  BY DEF Typed, IsSeq
<1>2. l \in Seq(S \cup {x})  BY <1>1, SeqMonotonic
<1>3. Append(l, x) \in Seq(S \cup {x})
  BY <1>2, AppendProperties
<1>4. Len(Append(l, x)) = Len(l) + 1
  BY <1>2, AppendProperties
<1>5. \A k \in 1..Len(l) : Append(l, x)[k] = l[k]
  BY <1>2, AppendProperties
<1>6. Append(l, x)[Len(l) + 1] = x
  BY <1>2, AppendProperties
<1>7. Len(l) \in Nat  BY <1>1, LenProperties
<1>8. \A k \in 1..Len(Append(l, x)) : Ent(Append(l, x)[k])
  <2> SUFFICES ASSUME NEW k \in 1..Len(Append(l, x)) PROVE Ent(Append(l, x)[k])  OBVIOUS
  <2>1. CASE k <= Len(l)  BY <2>1, <1>5 DEF Typed
  <2>2. CASE k = Len(l) + 1  BY <2>2, <1>6
  <2> QED BY <2>1, <2>2, <1>4, <1>7
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>8 DEF Typed, IsSeq

LEMMA TypedSubSeq ==
  ASSUME NEW l, NEW m \in Nat, NEW n \in Nat, Typed(l), m >= 1, n <= Len(l)
  PROVE  /\ Typed(SubSeq(l, m, n))
         /\ Len(SubSeq(l, m, n)) = IF m <= n THEN n - m + 1 ELSE 0
         /\ \A k \in 1..(n - m + 1) : SubSeq(l, m, n)[k] = l[m + k - 1]
<1>1. PICK S : l \in Seq(S)  BY DEF Typed, IsSeq
<1>2. Len(l) \in Nat /\ \A k \in 1..Len(l) : l[k] \in S
  BY <1>1, LenProperties, ElementOfSeq
<1>3. \A i \in m..n : l[i] \in S  BY <1>2
<1>4. SubSeq(l, m, n) \in Seq(S)  BY <1>3, SubSeqProperties
<1>5. Len(SubSeq(l, m, n)) = IF m <= n THEN n - m + 1 ELSE 0  BY <1>3, SubSeqProperties
<1>6. \A k \in 1..(n - m + 1) : SubSeq(l, m, n)[k] = l[m + k - 1]  BY <1>3, SubSeqProperties
<1>7. \A k \in 1..Len(SubSeq(l, m, n)) : Ent(SubSeq(l, m, n)[k])
  <2> SUFFICES ASSUME NEW k \in 1..Len(SubSeq(l, m, n)) PROVE Ent(SubSeq(l, m, n)[k])  OBVIOUS
  <2>1. m <= n /\ k \in 1..(n - m + 1)  BY <1>5
  <2>2. m + k - 1 \in 1..Len(l)  BY <2>1, <1>2
  <2> QED BY <2>2, <1>6, <2>1 DEF Typed
<1> QED BY <1>4, <1>5, <1>6, <1>7 DEF Typed, IsSeq

LEMMA TypedConcat ==
  ASSUME NEW a, NEW b, Typed(a), Typed(b)
  PROVE  /\ Typed(a \o b)
         /\ Len(a \o b) = Len(a) + Len(b)
         /\ \A k \in 1..Len(a) : (a \o b)[k] = a[k]
         /\ \A k \in 1..Len(b) : (a \o b)[Len(a) + k] = b[k]
<1>1. PICK S1 : a \in Seq(S1)  BY DEF Typed, IsSeq
<1>2. PICK S2 : b \in Seq(S2)  BY DEF Typed, IsSeq
<1>3. a \in Seq(S1 \cup S2) /\ b \in Seq(S1 \cup S2)  BY <1>1, <1>2, SeqMonotonic
<1>4. a \o b \in Seq(S1 \cup S2) /\ Len(a \o b) = Len(a) + Len(b)
  BY <1>3, ConcatProperties
<1>5. Len(a) \in Nat /\ Len(b) \in Nat  BY <1>1, <1>2, LenProperties
<1>6. \A k \in 1..Len(a) + Len(b) : (a \o b)[k] = IF k <= Len(a) THEN a[k] ELSE b[k - Len(a)]
  BY <1>3, ConcatProperties
<1>7. \A k \in 1..Len(a \o b) : Ent((a \o b)[k])
  <2> SUFFICES ASSUME NEW k \in 1..Len(a \o b) PROVE Ent((a \o b)[k])  OBVIOUS
  <2>1. CASE k <= Len(a)  BY <2>1, <1>6, <1>4 DEF Typed
  <2>2. CASE ~(k <= Len(a))
    <3>1. k - Len(a) \in 1..Len(b)  BY <2>2, <1>4, <1>5
    <3> QED BY <2>2, <1>6, <1>4, <3>1 DEF Typed
  <2> QED BY <2>1, <2>2
<1> QED BY <1>4, <1>5, <1>6, <1>7 DEF Typed, IsSeq


\* A sequence built by a function expression whose entries are typed.
LEMMA TypedFun ==
  ASSUME NEW n \in Nat, NEW g(_), \A k \in 1..n : Ent(g(k))
  PROVE  /\ Typed([k \in 1..n |-> g(k)])
         /\ Len([k \in 1..n |-> g(k)]) = n
         /\ \A k \in 1..n : [k2 \in 1..n |-> g(k2)][k] = g(k)
<1> DEFINE S == {g(k) : k \in 1..n}
<1>1. \A k \in 1..n : g(k) \in S  OBVIOUS
<1>2. [k \in 1..n |-> g(k)] \in Seq(S)  BY <1>1, IsASeq
<1>3. Len([k \in 1..n |-> g(k)]) = n
  BY <1>2, LenProperties
<1> QED BY <1>2, <1>3 DEF Typed, IsSeq, Ent

LEMMA TypedPrefix ==
  ASSUME NEW l, NEW n \in Nat, Typed(l), n <= Len(l)
  PROVE  /\ Typed([k \in 1..n |-> l[k]])
         /\ Len([k \in 1..n |-> l[k]]) = n
         /\ \A k \in 1..n : [k2 \in 1..n |-> l[k2]][k] = l[k]
<1>1. Len(l) \in Nat  BY TypedLen
<1>2. \A k \in 1..n : Ent(l[k])  BY <1>1 DEF Typed
<1> QED BY <1>2, TypedFun

LEMMA MaxTwo ==
  ASSUME NEW a \in Nat, NEW b \in Nat
  PROVE  /\ Max({a, b}) \in {a, b}
         /\ Max({a, b}) >= a /\ Max({a, b}) >= b
<1>1. \E x \in {a, b} : \A y \in {a, b} : x >= y
  <2>1. CASE a >= b  BY <2>1
  <2>2. CASE ~(a >= b)  BY <2>2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1 DEF Max

=============================================================================
