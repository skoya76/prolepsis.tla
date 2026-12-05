------------------------------ MODULE ProlepsisH3 ------------------------------
(***************************************************************************)
(* Lemma H part 3: static consequences of the commit definition (Lemma I   *)
(* item 1 for both kinds of commit), agreement of AppendEntries requests   *)
(* with committed prefixes, comparability of committed prefixes (sm:4).    *)
(***************************************************************************)
EXTENDS ProlepsisH2

\* an election of term t exists for every committed entry <x,t>
LEMMA ICElec ==
  ASSUME NEW x, NEW t, IC(x, t)
  PROVE  \E e \in elections : e.eterm = t
BY DEF IC, ICa, ICb

LEMMA Wit3 ==
  ASSUME R14, NEW x, NEW t, ICb(x, t)
  PROVE  \E e \in elections : e.eterm = t /\ Has(e.elog, x, t)
<1>1. PICK e \in elections : /\ e.eterm = t /\ (\E b \in hb : b[1] = e.eleader /\ b[2] = t)
        /\ \E se \in stageEntries[e.eleader] : se.term = t /\ x = se.baseIndex + se.seq
  BY DEF ICb
<1>2. PICK b \in hb : b[1] = e.eleader /\ b[2] = t  BY <1>1
<1>3. PICK se \in stageEntries[e.eleader] : se.term = t /\ x = se.baseIndex + se.seq  BY <1>1
<1>4. e.eleader \in Server /\ t \in Nat  BY <1>1 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
<1>5. Typed(b[3])  BY <1>2 DEF R14, R13, R12, R11, R10, R9, B7, HB, H1
<1> DEFINE Z == stageEntries[e.eleader]
<1>6. StgSet(Z) /\ BoundOK(Z)
  <2>1. PICK B \in Nat : \A k \in Server : \A en \in stageEntries[k] : en.term <= B /\ en.seq <= B /\ en.baseIndex <= B
    BY DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I4
  <2> QED BY <2>1, <1>4 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
<1>7. se.seq \in Nat /\ se.seq >= 1 /\ se.baseIndex \in Nat  BY <1>3, <1>6 DEF StgSet, StgOK
<1>8. ProleptorOf(b[2]) = b[1]  BY <1>2 DEF R14, R13, R12, R11, R10, R9, B7, HB, H1
<1>9. se.baseIndex = Len(b[3])
  BY <1>2, <1>3, <1>4, <1>8 DEF R14, R13, R12, R11, R10, R9, X1, X1g
<1>10. e.elog = b[3] \o CanonicalLogEntries(Z, t)  BY <1>1, <1>2 DEF R14, R13, R12, R11, R10, R9, B7, HB, H5
<1>11. se \in StageEntriesOfTerm(Z, t)  BY <1>3 DEF StageEntriesOfTerm
<1>12. MaxStageEntrySeq(Z, t) \in Nat /\ se.seq <= MaxStageEntrySeq(Z, t)  BY <1>6, <1>4, <1>11, MaxSeqProps
<1>13. Typed(CanonicalLogEntries(Z, t)) /\ Len(CanonicalLogEntries(Z, t)) = MaxStageEntrySeq(Z, t)
      /\ \A k \in 1..MaxStageEntrySeq(Z, t) : CanonicalLogEntries(Z, t)[k].term = t
  BY <1>6, <1>4, CLETyped
<1>14. Len(e.elog) = Len(b[3]) + MaxStageEntrySeq(Z, t)
      /\ \A k \in 1..MaxStageEntrySeq(Z, t) : e.elog[Len(b[3]) + k] = CanonicalLogEntries(Z, t)[k]
  BY <1>5, <1>10, <1>13, TypedConcat
<1>15. Len(b[3]) \in Nat  BY <1>5, TypedLen
<1>16. se.seq \in 1..MaxStageEntrySeq(Z, t)  BY <1>7, <1>12
<1>17. e.elog[x] = CanonicalLogEntries(Z, t)[se.seq]  BY <1>3, <1>9, <1>14, <1>16
<1> QED BY <1>1, <1>3, <1>7, <1>9, <1>12, <1>13, <1>14, <1>15, <1>16, <1>17 DEF Has

LEMMA Wit1 ==
  ASSUME R14, L6, NEW x, NEW t, IC(x, t)
  PROVE  \E lg : <<t, lg>> \in hl /\ Has(lg, x, t)
<1>1. CASE ICa(x, t)  BY <1>1 DEF ICa
<1>2. CASE ICb(x, t)
  <2>1. PICK e \in elections : e.eterm = t /\ Has(e.elog, x, t)  BY <1>2, Wit3
  <2>2. <<e.eterm, e.elog>> \in hl  BY <2>1 DEF L6
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2 DEF IC

\* Agreement of two logs of AL that have an entry of the same term at x
LEMMA LMAgree ==
  ASSUME R14, NEW l1 \in AL, NEW l2 \in AL, NEW x \in Nat, x >= 1, x <= Len(l1), x <= Len(l2),
         l1[x].term = l2[x].term, NEW k \in 1..x
  PROVE  l1[k] = l2[k]
BY LMCor DEF R14, R13, R12, R11

LEMMA AEAgree ==
  ASSUME R14, L6, L8, NEW x, NEW t, IC(x, t), NEW P \in AL, Has(P, x, t),
         NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest, m.mterm >= t,
         NEW k \in 1..x, k <= Len(m.mlog)
  PROVE  m.mlog[k] = P[k]
<1>0. x \in Nat /\ t \in Nat /\ Typed(m.mlog) /\ Typed(P) /\ m.mterm \in Nat /\ Len(m.mlog) \in Nat /\ Len(P) \in Nat
  <2>1. PICK e0 \in elections : e0.eterm = t  BY ICElec
  <2>2. t \in Nat  BY <2>1 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
  <2>3a. Typed(m.mlog)  BY DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I6, MTy
  <2>3b. m.mterm \in Nat  BY DEF R14, R13, R12, R11, R10, R9, B7, TypeOK, MsgOK
  <2>3. Typed(m.mlog) /\ m.mterm \in Nat  BY <2>3a, <2>3b
  <2>4. Typed(P)  BY DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, AL, I1
  <2> QED BY <2>2, <2>3, <2>4, TypedLen DEF Has, R14, R13, R12, R11, R10, R9, B7, JB, JB2
<1>1. <<m.mterm, m.mlog>> \in hl  BY DEF R14, R13, R12, GA, G2
<1>2. CASE m.mterm > t
  <2>1. PICK e \in elections : e.eterm = m.mterm /\ Pre(e.elog, m.mlog)  BY <1>1 DEF R14, R13, R12, R11, R10, R9, HLB, L5
  <2>2. Has(e.elog, x, t)  BY <2>1, <1>2, <1>0 DEF L8
  <2>3. e.elog \in AL  BY <2>1 DEF R14, R13, R12, R11, R10, X1, X1c
  <2>4. \A kk \in 1..x : P[kk] = e.elog[kk]  BY <2>2, <2>3, LMAgree DEF Has
  <2>5. k <= Len(e.elog) /\ Len(e.elog) \in Nat  BY <2>2, <1>0, TypedLen DEF Has, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
  <2>6. k \in 1..Len(e.elog)  BY <2>5, <1>0
  <2> QED BY <2>1, <2>4, <2>6 DEF Pre
<1>3. CASE m.mterm = t
  <2>1. PICK lg : <<t, lg>> \in hl /\ Has(lg, x, t)  BY Wit1 DEF R14
  <2>2. lg \in AL  BY <2>1 DEF R14, R13, R12, R11, R10, X1, X1b
  <2>3. \A kk \in 1..x : P[kk] = lg[kk]  BY <2>1, <2>2, LMAgree DEF Has
  <2>4. Pre(m.mlog, lg) \/ Pre(lg, m.mlog)  BY <1>1, <1>3, <2>1 DEF R14, R13, R12, R11, R10, R9, HLB, L3
  <2>5. CASE Pre(lg, m.mlog)
    <3>1. Typed(lg)  BY <2>1 DEF R14, R13, R12, R11, R10, R9, HLB, L1
    <3>2. Len(lg) \in Nat /\ x <= Len(lg)  BY <3>1, <2>1, TypedLen DEF Has
    <3>3. k \in 1..Len(lg)  BY <3>2, <1>0
    <3> QED BY <2>5, <2>3, <3>3 DEF Pre
  <2>6. CASE Pre(m.mlog, lg)  BY <2>6, <2>1, <2>3 DEF Pre, Has
  <2> QED BY <2>4, <2>5, <2>6
<1> QED BY <1>2, <1>3, <1>0

LEMMA CompIC1 ==
  ASSUME R14, L6, L8, NEW x1, NEW t1, NEW x2, NEW t2, IC(x1, t1), IC(x2, t2), x1 \in Nat, x2 \in Nat, t1 \in Nat, t2 \in Nat, t1 <= t2,
         NEW P1 \in AL, Has(P1, x1, t1), NEW P2 \in AL, Has(P2, x2, t2),
         NEW k \in 1..x1, k <= x2
  PROVE  P1[k] = P2[k]
<1>1. PICK lg2 : <<t2, lg2>> \in hl /\ Has(lg2, x2, t2)  BY Wit1 DEF R14
<1>2. lg2 \in AL /\ Typed(lg2)  BY <1>1 DEF R14, R13, R12, R11, R10, X1, X1b, R9, HLB, L1
<1>3. \A kk \in 1..x2 : P2[kk] = lg2[kk]  BY <1>1, <1>2, LMAgree DEF Has
<1>4. k \in 1..x2  BY DEF Has
<1>5. CASE t1 = t2
  <2>1. PICK lg1 : <<t1, lg1>> \in hl /\ Has(lg1, x1, t1)  BY Wit1 DEF R14
  <2>2. lg1 \in AL /\ Typed(lg1)  BY <2>1 DEF R14, R13, R12, R11, R10, X1, X1b, R9, HLB, L1
  <2>3. \A kk \in 1..x1 : P1[kk] = lg1[kk]  BY <2>1, <2>2, LMAgree DEF Has
  <2>4. Pre(lg1, lg2) \/ Pre(lg2, lg1)  BY <1>1, <2>1, <1>5 DEF R14, R13, R12, R11, R10, R9, HLB, L3
  <2>5. Len(lg1) \in Nat /\ Len(lg2) \in Nat /\ x1 <= Len(lg1) /\ x2 <= Len(lg2)  BY <1>2, <2>2, <2>1, <1>1, TypedLen DEF Has
  <2>6. k \in 1..Len(lg1) /\ k \in 1..Len(lg2)  BY <2>5, <1>4
  <2>7. lg1[k] = lg2[k]  BY <2>4, <2>6 DEF Pre
  <2> QED BY <2>3, <1>3, <2>7, <1>4
<1>6. CASE t1 < t2
  <2>1. PICK e \in elections : e.eterm = t2  BY ICElec
  <2>2. Has(e.elog, x1, t1)  BY <2>1, <1>6 DEF L8
  <2>3. e.elog \in AL /\ Typed(e.elog)  BY DEF R14, R13, R12, R11, R10, X1, X1c, R9, B7, IT, ITb, I7
  <2>4. \A kk \in 1..x1 : P1[kk] = e.elog[kk]  BY <2>2, <2>3, LMAgree DEF Has
  <2>5. PICK e2 \in elections : e2.eterm = t2 /\ Pre(e2.elog, lg2)  BY <1>1 DEF R14, R13, R12, R11, R10, R9, HLB, L5
  <2>6. e2 = e  BY <2>1, <2>5 DEF R14, R13, R12, R11, R10, R9, B7, LInv, LInv3
  <2>7. Len(e.elog) \in Nat /\ x1 <= Len(e.elog)  BY <2>2, <2>3, TypedLen DEF Has
  <2>8. k \in 1..Len(e.elog)  BY <2>7
  <2>9. e.elog[k] = lg2[k]  BY <2>5, <2>6, <2>8 DEF Pre
  <2> QED BY <2>4, <2>9, <1>3, <1>4
<1> QED BY <1>5, <1>6

LEMMA CompIC ==
  ASSUME R14, L6, L8, NEW x1, NEW t1, NEW x2, NEW t2, IC(x1, t1), IC(x2, t2), x1 \in Nat, x2 \in Nat, t1 \in Nat, t2 \in Nat,
         NEW P1 \in AL, Has(P1, x1, t1), NEW P2 \in AL, Has(P2, x2, t2),
         NEW k \in Nat, k >= 1, k <= x1, k <= x2
  PROVE  P1[k] = P2[k]
<1>1. CASE t1 <= t2  BY <1>1, CompIC1
<1>2. CASE t2 <= t1  BY <1>2, CompIC1
<1> QED BY <1>1, <1>2

=============================================================================
