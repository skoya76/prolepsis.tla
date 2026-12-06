--------------------------- MODULE SLFacts ---------------------------
(***************************************************************************)
(* 手証明 (tex/proof-section/main.tex) が使う数え上げの事実 (Num) と、     *)
(* 末尾の順序 \succeq の性質を、仕様 prolepsis.tla の定義そのものについて  *)
(* TLAPS で証明する。                                                      *)
(*   tlapm -I ../spec SLFacts.tla                                   *)
(***************************************************************************)
EXTENDS prolepsis, FiniteSetTheorems, TLAPS

ASSUME ServerAssm == IsFiniteSet(Server) /\ Server # {}

n == Cardinality(Server)
q == n \div 2 + 1

-----------------------------------------------------------------------------
LEMMA NType == n \in Nat /\ n >= 1
BY ServerAssm, FS_CardinalityType, FS_EmptySet DEF n

LEMMA QDef == q \in Nat /\ 2 * q > n /\ 2 * (q - 1) <= n /\ q <= n /\ q >= 1
BY NType DEF q

\* Quorum (仕様は「2 倍が n を超える」で定義) は「大きさ q 以上」と同じ。
THEOREM QuorumIsSizeQ ==
  ASSUME NEW Q \in SUBSET Server
  PROVE  Q \in Quorum <=> Cardinality(Q) >= q
<1>1. Cardinality(Q) \in Nat  BY ServerAssm, FS_Subset, FS_CardinalityType
<1>. QED  BY <1>1, NType, QDef DEF Quorum, n

\* 任意の 2 つの quorum は交わる。
THEOREM QuorumIntersect ==
  ASSUME NEW Q1 \in Quorum, NEW Q2 \in Quorum
  PROVE  Q1 \cap Q2 # {}
<1>1. Q1 \subseteq Server /\ Q2 \subseteq Server  BY DEF Quorum
<1>2. Cardinality(Q1) \in Nat /\ Cardinality(Q2) \in Nat
  BY <1>1, ServerAssm, FS_Subset, FS_CardinalityType
<1>3. Cardinality(Q1) + Cardinality(Q2) > Cardinality(Server)
  BY <1>2, NType DEF Quorum, n
<1>. QED  BY <1>1, <1>3, ServerAssm, FS_MajoritiesIntersect

\* SuperQuorum の要素は quorum である (定義そのもの)。
THEOREM SuperQuorumIsQuorum == SuperQuorum \subseteq Quorum
BY DEF SuperQuorum

\* SuperQuorum の大きさ: |S| >= q かつ |S| >= n - 1 (定義そのもの)。
THEOREM SuperQuorumSize ==
  ASSUME NEW S \in SuperQuorum
  PROVE  Cardinality(S) >= q /\ Cardinality(S) >= n - 1
<1>1. S \in Quorum /\ Cardinality(S) >= n - 1  BY DEF SuperQuorum, n
<1>2. S \in SUBSET Server  BY <1>1 DEF Quorum
<1>. QED  BY <1>1, <1>2, QuorumIsSizeQ DEF n

\* quorum を含む Server の部分集合は quorum。
THEOREM QuorumSuperset ==
  ASSUME NEW Q \in Quorum, NEW X, Q \subseteq X, X \subseteq Server
  PROVE  X \in Quorum
<1>1. Q \in SUBSET Server  BY DEF Quorum
<1>2. Cardinality(Q) >= q  BY <1>1, QuorumIsSizeQ
<1>3. IsFiniteSet(X) /\ Cardinality(Q) <= Cardinality(X)  BY <1>1, ServerAssm, FS_Subset
<1>4. Cardinality(X) \in Nat /\ Cardinality(Q) \in Nat
  BY <1>1, <1>3, ServerAssm, FS_Subset, FS_CardinalityType
<1>5. X \in SUBSET Server  OBVIOUS
<1>6. X \in Quorum <=> Cardinality(X) >= q  BY <1>5, QuorumIsSizeQ
<1>. QED  BY <1>2, <1>3, <1>4, <1>6, QDef

\* 補題 8 の場合 2: p \in W \in SuperQuorum, Q \in Quorum, p \notin Q ならば
\* |Q \cap (W \ {p})| >= q - 1 であり、(Q \cap (W \ {p})) \cup {p} は quorum。
\* (Q と W \ {p} はどちらも Server \ {p} (n-1 個) の部分集合で |W \ {p}| >= n-2。)
THEOREM Case2 ==
  ASSUME NEW p, NEW Q \in Quorum, p \notin Q, NEW W \in SuperQuorum, p \in W
  PROVE  /\ Cardinality(Q \cap (W \ {p})) >= q - 1
         /\ (Q \cap (W \ {p})) \cup {p} \in Quorum
<1>1. Q \in SUBSET Server /\ W \in SUBSET Server /\ p \in Server
  BY DEF SuperQuorum, Quorum
<1> DEFINE B == W \ {p}
<1> DEFINE R == Server \ {p}
<1>2. IsFiniteSet(Q) /\ IsFiniteSet(W) /\ Cardinality(Q) \in Nat /\ Cardinality(W) \in Nat
  BY <1>1, ServerAssm, FS_Subset, FS_CardinalityType
<1>3. Cardinality(Q) >= q  BY QuorumIsSizeQ, <1>1
<1>4. Cardinality(W) >= n - 1  BY SuperQuorumSize
<1>5. IsFiniteSet(B) /\ Cardinality(B) = Cardinality(W) - 1
  BY <1>2, FS_RemoveElement
<1>6. IsFiniteSet(R) /\ Cardinality(R) = n - 1
  BY <1>1, ServerAssm, FS_RemoveElement DEF n
<1>7. Cardinality(B) \in Nat /\ Cardinality(R) \in Nat
  BY <1>5, <1>6, FS_CardinalityType
<1>8. Q \subseteq R /\ B \subseteq R  BY <1>1
<1>9. IsFiniteSet(Q \cup B) /\ IsFiniteSet(Q \cap B)
      /\ Cardinality(Q \cup B) = Cardinality(Q) + Cardinality(B) - Cardinality(Q \cap B)
  BY <1>2, <1>5, FS_Union, FS_Intersection
<1>10. Q \cup B \subseteq R  BY <1>8
<1>11. Cardinality(Q \cup B) <= Cardinality(R)
  BY <1>10, <1>6, <1>9, FS_Subset
<1>12. Cardinality(Q \cap B) \in Nat  BY <1>9, FS_CardinalityType
<1>13. Cardinality(Q \cap B) >= q - 1
  BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>9, <1>11, <1>12, NType, QDef
<1>14. p \notin Q \cap B  OBVIOUS
<1>15. Cardinality((Q \cap B) \cup {p}) = Cardinality(Q \cap B) + 1
  BY <1>9, <1>14, FS_AddElement
<1>16. (Q \cap B) \cup {p} \in SUBSET Server  BY <1>1
<1>17. Cardinality((Q \cap B) \cup {p}) >= q  BY <1>13, <1>15, <1>12, QDef
<1>. QED  BY <1>13, <1>16, <1>17, QuorumIsSizeQ

\* 定理 1 (AdvanceCommitIndex): {i} が SuperQuorum に入るのは n = 1 のときだけ。
THEOREM SingletonSuperQuorum ==
  ASSUME NEW i \in Server, {i} \in SuperQuorum
  PROVE  n = 1
<1>1. Cardinality({i}) = 1  BY FS_Singleton
<1>3. {i} \in SUBSET Server  OBVIOUS
<1>4. 1 >= q  BY <1>1, <1>3, SuperQuorumIsQuorum, QuorumIsSizeQ
<1>. QED  BY <1>4, NType, QDef

-----------------------------------------------------------------------------
(* 末尾の順序 \succeq (prolepsis.tla 178 行) *)

EndRec == [term : Nat, index : Nat]

THEOREM SucceqRefl ==
  \A x \in EndRec : x \succeq x
BY SMTT(60) DEF EndRec, \succeq

THEOREM SucceqTrans ==
  \A x, y, z \in EndRec : x \succeq y /\ y \succeq z => x \succeq z
BY SMTT(60) DEF EndRec, \succeq

THEOREM SucceqTotal ==
  \A x, y \in EndRec : x \succeq y \/ y \succeq x
<1> SUFFICES ASSUME NEW x \in EndRec, NEW y \in EndRec PROVE x \succeq y \/ y \succeq x
  OBVIOUS
<1>1. x.term \in Nat /\ y.term \in Nat /\ x.index \in Nat /\ y.index \in Nat
  BY DEF EndRec
<1>2. CASE x.term # y.term  BY <1>1, <1>2 DEF \succeq
<1>4. CASE x.term = y.term
  BY <1>1, <1>4 DEF \succeq
<1>. QED  BY <1>2, <1>4

THEOREM SucceqAntisym ==
  \A x, y \in EndRec : x \succeq y /\ y \succeq x => x = y
BY SMTT(60) DEF EndRec, \succeq

\* LastLog と LastLogIfCanonicalized は EndRec に入る。
LogEntryType == [term : Nat, value : Value, canonicalized : BOOLEAN]

THEOREM LastLogType ==
  ASSUME NEW l \in Seq(LogEntryType)
  PROVE  LastLog(l) \in EndRec
BY DEF LastLog, LastTerm, EndRec, LogEntryType

\* 旧版 (stage entry の集合) の LastLogIfCanonicalized。証明の中では stage entry の record を
\* 引数とするこの形を使い、仕様の LastLogIfCanonicalized(u, s) (stage 列) との対応は下で示す。
LLCO(entry) == [term  |-> entry.term,
                index |-> entry.baseIndex + entry.seq]

THEOREM LastLogIfCanonicalizedType ==
  ASSUME NEW e, e.term \in Nat, e.baseIndex \in Nat, e.seq \in Nat
  PROVE  LLCO(e) \in EndRec
BY DEF LLCO, EndRec

\* 仕様の LastLogIfCanonicalized(u, s) は、列 s の最後の entry の LLCO である。
THEOREM LLCSeq ==
  ASSUME NEW u, NEW s, NEW k
  PROVE  LastLogIfCanonicalized(u, s) = LLCO([term |-> u, seq |-> Len(s.values), baseIndex |-> s.baseIndex,
                                              baseTerm |-> s.baseTerm, value |-> k])
BY DEF LLCO, LastLogIfCanonicalized

\* 補題 end の場合分け: LastLogIfCanonicalized は canonicalized = TRUE なので、
\* x \succeq LLCO(e) は次の 3 通りのどれかである。
THEOREM SucceqStageCases ==
  ASSUME NEW x \in EndRec, NEW e
  PROVE  x \succeq LLCO(e) <=>
           \/ x.term > e.term
           \/ x.term = e.term /\ x.index >= e.baseIndex + e.seq
BY DEF EndRec, \succeq, LLCO

\* 補題 lc の場合 2: 同じ term なら seq の大きい stage entry の末尾が大きい
\* (同じ term の stage entry は baseIndex が等しい: 補題 stage (a))。
THEOREM LastLogIfCanonicalizedMono ==
  ASSUME NEW e1, NEW e2,
         e1.term \in Nat, e1.baseIndex \in Nat, e1.seq \in Nat,
         e2.term \in Nat, e2.baseIndex \in Nat, e2.seq \in Nat,
         \/ e1.term > e2.term
         \/ e1.term = e2.term /\ e1.baseIndex = e2.baseIndex /\ e1.seq >= e2.seq
  PROVE  LLCO(e1) \succeq LLCO(e2)
BY DEF LLCO, \succeq

\* 補題 end の最後: LastTerm(l) < u なら \succeq は成り立たない。
THEOREM SucceqNeedsTerm ==
  ASSUME NEW x \in EndRec, NEW y \in EndRec, x.term < y.term
  PROVE  ~(x \succeq y)
BY DEF EndRec, \succeq

=============================================================================
