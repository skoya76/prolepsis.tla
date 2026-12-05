------------------------------ MODULE ProlepsisL6 ------------------------------
(***************************************************************************)
(* Lemma 8, step 9: Claim F for all terms in (t, v) by induction on w.     *)
(***************************************************************************)
EXTENDS ProlepsisL5

PF(x, t, v, n) == \A w \in Nat : (w <= n /\ t < w /\ w < v) => CF(x, t, w)

LEMMA PFStep ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, IHyp(x, t, v), IC(x, t),
         NEW n \in Nat, PF(x, t, v, n)
  PROVE  PF(x, t, v, n + 1)
<1> SUFFICES ASSUME NEW w \in Nat, w <= n + 1, t < w, w < v PROVE CF(x, t, w)  BY DEF PF
<1>1. CASE w <= n  BY <1>1 DEF PF
<1>2. CASE w = n + 1
  <2>1. \A w2 \in Nat : (t < w2 /\ w2 < w) => CF(x, t, w2)  BY <1>2 DEF PF
  <2> SUFFICES ASSUME NEW l \in AL, Len(l) >= 1, l[Len(l)].term = w PROVE Has(l, x, t)  BY DEF CF
  <2> QED BY <2>1, ClaimF
<1> QED BY <1>1, <1>2

THEOREM CFAll ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW v \in Nat, x >= 1, IHyp(x, t, v), IC(x, t)
  PROVE  \A w \in Nat : (t < w /\ w < v) => CF(x, t, w)
<1>1. PF(x, t, v, 0)  BY DEF PF
<1>2. \A n \in Nat : PF(x, t, v, n) => PF(x, t, v, n + 1)  BY PFStep
<1>3. \A n \in Nat : PF(x, t, v, n)  BY <1>1, <1>2, NatInduction
<1> QED BY <1>3 DEF PF

=============================================================================
