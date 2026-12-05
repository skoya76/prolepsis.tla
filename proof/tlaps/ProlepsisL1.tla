------------------------------ MODULE ProlepsisL1 ------------------------------
(***************************************************************************)
(* Lemma 8, step 4: Lemma I (witnesses of an immediately committed entry)  *)
(* and helper facts on Has / Sx.  Everything is a state-level lemma under  *)
(* R17 = R16 /\ GF.                                                        *)
(***************************************************************************)
EXTENDS ProlepsisGF

LEMMA HasAgree ==
  ASSUME R10, LB, NEW l1 \in AL, NEW l2 \in AL, NEW x \in Nat, NEW t, Has(l1, x, t), Has(l2, x, t)
  PROVE  \A k \in 1..x : l1[k] = l2[k]
BY LMCor DEF Has

LEMMA HasPre ==
  ASSUME NEW l1, NEW l2, Typed(l1), Typed(l2), NEW x \in Nat, NEW t, Has(l1, x, t), Pre(l1, l2)
  PROVE  Has(l2, x, t)
<1>1. Len(l1) \in Nat /\ Len(l2) \in Nat  BY TypedLen
<1>2. x <= Len(l1) /\ l1[x].term = t /\ x >= 1  BY DEF Has
<1>3. x <= Len(l2) /\ l2[x] = l1[x]  BY <1>1, <1>2 DEF Pre
<1> QED BY <1>2, <1>3 DEF Has

LEMMA HasPreP ==
  ASSUME NEW l1, NEW l2, NEW x \in Nat, NEW t, Has(l1, x, t), PreP(l1, x, l2)
  PROVE  Has(l2, x, t)
<1>1. x <= Len(l1) /\ l1[x].term = t /\ x >= 1  BY DEF Has
<1>2. x <= Len(l2) /\ l2[x] = l1[x]  BY <1>1 DEF PreP
<1> QED BY <1>1, <1>2 DEF Has

\* the run part of Sx: positions Len(base)+k, 1 <= k <= MaxStageEntrySeq, hold canonicalized entries of the term
LEMMA SxPos ==
  ASSUME R10, NEW b \in hb, NEW k \in 1..MaxStageEntrySeq(stageEntries[b[1]], b[2])
  PROVE  /\ Len(b[3]) + k \in 1..Len(Sx(b))
         /\ Sx(b)[Len(b[3]) + k].term = b[2]
         /\ Sx(b)[Len(b[3]) + k].canonicalized
         /\ \A n \in 1..Len(b[3]) : Sx(b)[n] = b[3][n]
<1>1. b[1] \in Server /\ b[2] \in Nat /\ Typed(b[3])  BY DEF R10, R9, B7, HB, H1
<1>2. StgSet(stageEntries[b[1]]) /\ BoundOK(stageEntries[b[1]])
  <2>1. PICK B \in Nat : \A kk \in Server : \A e \in stageEntries[kk] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF R10, R9, B7, IT, ITb, I4
  <2> QED BY <2>1, <1>1 DEF R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
<1>3. Typed(CanonicalLogEntries(stageEntries[b[1]], b[2])) /\ Len(CanonicalLogEntries(stageEntries[b[1]], b[2])) = MaxStageEntrySeq(stageEntries[b[1]], b[2])
      /\ \A kk \in 1..MaxStageEntrySeq(stageEntries[b[1]], b[2]) :
           CanonicalLogEntries(stageEntries[b[1]], b[2])[kk].term = b[2]
           /\ CanonicalLogEntries(stageEntries[b[1]], b[2])[kk].canonicalized
  BY <1>1, <1>2, CLETyped
<1>4. Typed(Sx(b)) /\ Len(Sx(b)) = Len(b[3]) + MaxStageEntrySeq(stageEntries[b[1]], b[2])  BY SxTyped
<1>5. Typed(b[3]) /\ Typed(CanonicalLogEntries(stageEntries[b[1]], b[2]))
      /\ Len(b[3] \o CanonicalLogEntries(stageEntries[b[1]], b[2])) = Len(b[3]) + Len(CanonicalLogEntries(stageEntries[b[1]], b[2]))
      /\ \A n \in 1..Len(b[3]) : (b[3] \o CanonicalLogEntries(stageEntries[b[1]], b[2]))[n] = b[3][n]
      /\ \A kk \in 1..Len(CanonicalLogEntries(stageEntries[b[1]], b[2])) :
           (b[3] \o CanonicalLogEntries(stageEntries[b[1]], b[2]))[Len(b[3]) + kk] = CanonicalLogEntries(stageEntries[b[1]], b[2])[kk]
  BY <1>1, <1>3, TypedConcat
<1>6. Len(b[3]) \in Nat /\ MaxStageEntrySeq(stageEntries[b[1]], b[2]) \in Nat  BY <1>1, <1>2, <1>4, TypedLen, MaxSeqProps
<1> QED BY <1>3, <1>4, <1>5, <1>6 DEF Sx

\* eq:prol: the elog of a proleption contains the entry <baseIndex + seq, t> of a stage entry of term t
LEMMA ICbElog ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, NEW e \in elections, e.eterm = t,
         NEW b \in hb, b[1] = e.eleader, b[2] = t,
         NEW se \in stageEntries[e.eleader], se.term = t, x = se.baseIndex + se.seq
  PROVE  Has(e.elog, x, t)
<1>0. R10 /\ LB /\ KB /\ H1 /\ H5 /\ X1  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, JB
<1>2. e.eleader \in Server /\ ProleptorOf(t) = e.eleader /\ Typed(b[3])  BY <1>0 DEF H1
<1>3. e.elog = Sx(b)  BY <1>0 DEF H5, Sx
<1>4. se.baseIndex = Len(b[3])  BY <1>2, <1>0 DEF X1, X1g
<1>5. StgSet(stageEntries[b[1]]) /\ BoundOK(stageEntries[b[1]])
  <2>1. PICK B \in Nat : \A kk \in Server : \A en \in stageEntries[kk] : en.term <= B /\ en.seq <= B /\ en.baseIndex <= B
    BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I4
  <2> QED BY <2>1, <1>2 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I3, StgSet, BoundOK
<1>6. se \in StageEntriesOfTerm(stageEntries[b[1]], b[2])  BY DEF StageEntriesOfTerm
<1>7. se.seq <= MaxStageEntrySeq(stageEntries[b[1]], b[2]) /\ MaxStageEntrySeq(stageEntries[b[1]], b[2]) \in Nat
  BY <1>5, <1>6, <1>2, MaxSeqProps DEF StgSet
<1>8. se.seq \in Nat /\ se.seq >= 1  BY <1>5 DEF StgSet, StgOK
<1>9. se.seq \in 1..MaxStageEntrySeq(stageEntries[b[1]], b[2])  BY <1>7, <1>8
<1>10. Len(b[3]) + se.seq \in 1..Len(Sx(b)) /\ Sx(b)[Len(b[3]) + se.seq].term = t  BY <1>9, <1>0, SxPos DEF R17, R16, R15, R14, R13, R12, R11, R10
<1>11. Typed(Sx(b)) /\ Len(Sx(b)) \in Nat  BY <1>0, SxTyped, TypedLen DEF R17, R16, R15, R14, R13, R12, R11
<1> QED BY <1>3, <1>4, <1>10, <1>8, <1>11, <1>2, TypedLen DEF Has

\* Lemma I (wit:1): the leader of term t has a log lg with the entry <x,t>, as a leader-log record and as a snapshot
LEMMA WitLeader ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, IC(x, t)
  PROVE  \E e \in elections : /\ e.eterm = t
            /\ \E lg : /\ Typed(lg) /\ lg \in AL /\ <<t, lg>> \in hl /\ Has(lg, x, t) /\ <<e.eleader, t, lg>> \in htl
<1>0. R10 /\ LB /\ L1 /\ GFC1 /\ GFC2 /\ LInv3 /\ KB /\ H1 /\ H5 /\ X1  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, HLB, GF, LInv, JB
<1>1. CASE ICa(x, t)
  <2>1a. PICK e \in elections : e.eterm = t /\ \E lg : <<t, lg>> \in hl /\ Has(lg, x, t)  BY <1>1 DEF ICa
  <2>1b. PICK lg : <<t, lg>> \in hl /\ Has(lg, x, t)  BY <2>1a
  <2>1. e.eterm = t /\ <<t, lg>> \in hl /\ Has(lg, x, t)  BY <2>1a, <2>1b
  <2>2. Typed(lg)  BY <2>1, <1>0 DEF L1
  <2>3. lg \in AL  BY <2>1, <1>0 DEF X1, X1b
  <2>4. PICK e2 \in elections : e2.eterm = t /\ <<e2.eleader, t, lg>> \in htl  BY <2>1, <1>0 DEF GFC1
  <2>5. e2 = e  BY <2>1, <2>4, <1>0 DEF LInv3
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5
<1>2. CASE ICb(x, t)
  <2>1a. PICK e \in elections : e.eterm = t /\ (\E b \in hb : b[1] = e.eleader /\ b[2] = t)
            /\ \E se \in stageEntries[e.eleader] : se.term = t /\ x = se.baseIndex + se.seq
    BY <1>2 DEF ICb
  <2>1b. PICK b \in hb : b[1] = e.eleader /\ b[2] = t  BY <2>1a
  <2>1c. PICK se \in stageEntries[e.eleader] : se.term = t /\ x = se.baseIndex + se.seq  BY <2>1a
  <2>1. e.eterm = t /\ b[1] = e.eleader /\ b[2] = t /\ se.term = t /\ x = se.baseIndex + se.seq  BY <2>1a, <2>1b, <2>1c
  <2>12. Has(e.elog, x, t)  BY <2>1, ICbElog
  <2>13. <<t, e.elog>> \in hl  BY <2>1, <1>0 DEF GFC2
  <2>14. Typed(e.elog)  BY <2>13, <1>0 DEF L1
  <2>15. e.elog \in AL  BY <2>13, <1>0 DEF X1, X1b
  <2>16. PICK e2 \in elections : e2.eterm = t /\ <<e2.eleader, t, e.elog>> \in htl  BY <2>13, <1>0 DEF GFC1
  <2>17. e2 = e  BY <2>1, <2>16, <1>0 DEF LInv3
  <2> QED BY <2>1, <2>12, <2>13, <2>14, <2>15, <2>16, <2>17
<1> QED BY <1>1, <1>2 DEF IC

\* Lemma I (wit:2): a server with a successful response backed by a snapshot that has the entry
LEMMA WitAckA ==
  ASSUME R17, NEW x \in Nat, NEW t \in Nat, x >= 1, NEW lg, <<t, lg>> \in hl, Has(lg, x, t),
         NEW r \in hm, r.mtype = AppendEntriesResponse, r.msuccess, r.mterm = t, r.mmatchIndex >= x
  PROVE  \E a \in htl : a[1] = r.msource /\ a[2] = t /\ Has(a[3], x, t) /\ a[3] \in AL
<1>1. PICK Lr : /\ <<r.mterm, Lr>> \in hl /\ r.mmatchIndex <= Len(Lr)
               /\ \E l : <<r.msource, r.mterm, l>> \in htl /\ PreP(Lr, r.mmatchIndex, l)
  BY DEF R17, R16, R15, R14, AB5, AK
<1>2. PICK l : <<r.msource, r.mterm, l>> \in htl /\ PreP(Lr, r.mmatchIndex, l)  BY <1>1
<1>3. r.mmatchIndex \in Nat  BY DEF R17, R16, R15, R14, AB5, AK
<1>4. Typed(Lr) /\ Typed(lg) /\ L3  BY <1>1 DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, HLB, L1
<1>5. Pre(lg, Lr) \/ Pre(Lr, lg)  BY <1>1, <1>4 DEF L3
<1>6. Len(lg) \in Nat /\ Len(Lr) \in Nat /\ x <= Len(lg) /\ lg[x].term = t  BY <1>4, TypedLen DEF Has
<1>7. Has(Lr, x, t)
  <2>1. CASE Pre(lg, Lr)  BY <2>1, <1>4, HasPre
  <2>2. CASE Pre(Lr, lg)
    <3>1. x <= Len(Lr) /\ Lr[x] = lg[x]  BY <2>2, <1>1, <1>3, <1>6, SMT DEF Pre
    <3> QED BY <3>1, <1>6 DEF Has
  <2> QED BY <1>5, <2>1, <2>2
<1>8. PreP(Lr, x, l)
  <2>0. Typed(l)  BY <1>2 DEF R17, R16, R15, R14, R13, R12, GA, G1c
  <2>0a. Len(l) \in Nat /\ r.mmatchIndex <= Len(l) /\ \A k \in 1..r.mmatchIndex : Lr[k] = l[k]  BY <1>2, <2>0, TypedLen DEF PreP
  <2>1. x <= r.mmatchIndex  BY <1>3
  <2>2. x <= Len(l)  BY <2>1, <2>0a, <1>3, SMT
  <2>3. \A k \in 1..x : Lr[k] = l[k]
    <3> SUFFICES ASSUME NEW k \in 1..x PROVE Lr[k] = l[k]  OBVIOUS
    <3>1. k \in 1..r.mmatchIndex  BY <2>1, <1>3, SMT
    <3> QED BY <3>1, <2>0a
  <2> QED BY <2>2, <2>3 DEF PreP
<1>9. Has(l, x, t)  BY <1>7, <1>8, HasPreP
<1>10. l \in AL  BY <1>2 DEF R17, GF, GFC3
<1> QED BY <1>2, <1>9, <1>10

\* Lemma I (wit:3): an acknowledging server holds the stage entry
LEMMA WitAckB ==
  ASSUME R17, NEW p \in Server, NEW se \in stageEntries[p],
         NEW r \in hm, r.mtype = AppendStageEntriesResponse, r.mterm = se.term, r.mmatchSeq >= se.seq
  PROVE  r.msource \in Server /\ se \in stageEntries[r.msource] /\ ProleptorOf(se.term) # r.msource
<1>1. r.msource \in Server /\ (\E s2 \in stageEntries[r.msource] : s2.term = r.mterm /\ s2.seq = r.mmatchSeq)
      /\ ProleptorOf(r.mterm) # r.msource
  BY DEF R17, GF, GFB1
<1>2. PICK s2 \in stageEntries[r.msource] : s2.term = r.mterm /\ s2.seq = r.mmatchSeq  BY <1>1
<1>3a. \A kk \in Server : \A en \in stageEntries[kk] : StgOK(en)
  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, IT, ITb, I3
<1>3. se.seq \in Nat /\ se.seq >= 1 /\ s2.seq \in Nat  BY <1>3a, <1>1 DEF StgOK
<1>4. se.seq \in 1..s2.seq  BY <1>2, <1>3, SMT
<1>4a. \A kk \in Server : \A en \in stageEntries[kk] : \A k \in 1..en.seq : \E e2 \in stageEntries[kk] : e2.term = en.term /\ e2.seq = k
  BY DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7, KB, K3
<1>5. PICK s3 \in stageEntries[r.msource] : s3.term = s2.term /\ s3.seq = se.seq  BY <1>4, <1>4a, <1>1, <1>2
<1>6. s3 = se  BY <1>5, <1>1, <1>2, StageUnique DEF R17, R16, R15, R14, R13, R12, R11, R10, R9, B7
<1> QED BY <1>1, <1>6, <1>2

=============================================================================
