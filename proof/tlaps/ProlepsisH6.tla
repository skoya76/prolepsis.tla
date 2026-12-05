------------------------------ MODULE ProlepsisH6 ------------------------------
(***************************************************************************)
(* Lemma H part 6: new commit values (AppendEntries accept, AdvanceCommit) *)
(***************************************************************************)
EXTENDS ProlepsisH5

LEMMA SAINat ==
  ASSUME IT, NEW i \in Server
  PROVE  StageAckedIndex(i) \in Nat
<1>4. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
  BY DEF IT, ITb, I4
<1> DEFINE AE == {en \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) :
                    ({i} \cup {k \in Server : stageMatchSeq[i][k] >= en.seq}) \in SuperQuorum}
<1> DEFINE SS == {en.baseIndex + en.seq : en \in AE}
<1>1. \A en \in AE : en \in stageEntries[i] /\ en.baseIndex \in Nat /\ en.seq \in Nat /\ en.baseIndex + en.seq <= B + B
  BY <1>4 DEF IT, ITb, I3, StgOK, StageEntriesOfTerm
<1>2. SS \in SUBSET Nat /\ \A x \in SS : x <= B + B  BY <1>1
<1>3. AE # {} => Max(SS) \in Nat  BY <1>2, MaxProps
<1>5. StageAckedIndex(i) = IF AE # {} THEN Max(SS) ELSE 0  BY DEF StageAckedIndex
<1> QED BY <1>3, <1>5

LEMMA AdvCases ==
  ASSUME TypeOK, IT, T1, NEW i \in Server, AdvanceCommitIndex(i), commitIndex'[i] > 0, commitIndex'[i] # commitIndex[i]
  PROVE  \/ \E x \in 1..Len(log[i]) : /\ ({i} \cup {k \in Server : matchIndex[i][k] >= x}) \in Quorum
                                      /\ log[i][x].term = currentTerm[i] /\ commitIndex'[i] = x
         \/ StageAckedIndex(i) > 0 /\ commitIndex'[i] = StageAckedIndex(i)
<1>1. Typed(log[i]) /\ Len(log[i]) \in Nat  BY TypedLen DEF IT, ITb, I1
<1> DEFINE AI == {x \in 1..Len(log[i]) : ({i} \cup {k \in Server : matchIndex[i][k] >= x}) \in Quorum}
<1> DEFINE NCI == IF AI # {} /\ log[i][Max(AI)].term = currentTerm[i] THEN Max(AI) ELSE commitIndex[i]
<1>2. commitIndex' = [commitIndex EXCEPT ![i] = Max({NCI, StageAckedIndex(i)})]  BY DEF AdvanceCommitIndex
<1>3. DOMAIN commitIndex = Server  BY DEF T1
<1>4. commitIndex'[i] = Max({NCI, StageAckedIndex(i)})  BY <1>2, <1>3
<1>5. AI \in SUBSET Nat /\ \A x \in AI : x <= Len(log[i])  BY <1>1
<1>6. AI # {} => Max(AI) \in AI  BY <1>1, <1>5, MaxProps
<1>7a. NCI \in Nat  BY <1>6, <1>5 DEF T1
<1>7b. StageAckedIndex(i) \in Nat  BY SAINat
<1>7. NCI \in Nat /\ StageAckedIndex(i) \in Nat  BY <1>7a, <1>7b
<1>8. Max({NCI, StageAckedIndex(i)}) \in {NCI, StageAckedIndex(i)}  BY <1>7, MaxTwo
<1>9. CASE commitIndex'[i] = NCI
  <2>1. AI # {} /\ log[i][Max(AI)].term = currentTerm[i]  BY <1>9, <1>4 DEF T1
  <2>2. Max(AI) \in AI  BY <2>1, <1>6
  <2> QED BY <2>1, <2>2, <1>9
<1>10. CASE commitIndex'[i] = StageAckedIndex(i)  BY <1>10
<1> QED BY <1>4, <1>8, <1>9, <1>10

LEMMA HAERNew ==
  ASSUME R14, AB5, HP, SM1, SM2, SM3, L8, TNext, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, m.mdest = i, HandleAppendEntriesRequest(i, j, m),
         commitIndex' # commitIndex, commitIndex'[i] > 0
  PROVE  Cert(log[i], commitIndex'[i], currentTerm[i]) /\ state[i] = Follower /\ log' = log /\ UNCHANGED serverVars
<1>0. TypeOK /\ IT  BY DEF R14, R13, R12, R11, R10, R9, B7
<1>1. state[i] = Follower /\ m.mterm = currentTerm[i] /\ commitIndex' = [commitIndex EXCEPT ![i] = m.mcommitIndex] /\ log' = log
      /\ (m.mprevLogIndex = 0 \/ (m.mprevLogIndex > 0 /\ m.mprevLogIndex <= Len(log[i]) /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term))
      /\ (m.mentries # << >> => Len(log[i]) >= m.mprevLogIndex + 1 /\ log[i][m.mprevLogIndex + 1].term = m.mentries[1].term)
      /\ UNCHANGED serverVars
  BY HAERCommit
<1>2. DOMAIN commitIndex = Server  BY DEF HP, T1
<1>3. commitIndex'[i] = m.mcommitIndex /\ m.mcommitIndex > 0  BY <1>1, <1>2
<1>4. m.mcommitIndex \in Nat /\ m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries)  BY DEF HP, AEc
<1>4a. m.mcommitIndex \in Nat  BY <1>4
<1>4b. m.mcommitIndex <= m.mprevLogIndex + Len(m.mentries)  BY <1>4
<1>5. Typed(m.mentries) /\ Typed(m.mlog) /\ m.mprevLogIndex \in Nat /\ Len(m.mentries) \in Nat  BY TypedLen DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I6, MTy
<1>6. Len(m.mentries) <= 1 /\ m.mprevLogIndex <= Len(m.mlog) /\ (m.mentries # << >> => m.mprevLogIndex + 1 <= Len(m.mlog))
      /\ (m.mprevLogIndex > 0 => m.mprevLogTerm = m.mlog[m.mprevLogIndex].term)
  BY DEF AB5, AE2
<1>7. Typed(log[i]) /\ Len(log[i]) \in Nat /\ Len(m.mlog) \in Nat  BY <1>0, <1>5, TypedLen DEF IT, ITb, I1
<1>8. log[i] \in AL /\ m.mlog \in AL  BY <1>1 DEF AL, R14, R13, R12, R11, R10, X1, X1d
<1>9. PICK x \in Nat, t \in Nat, P \in AL : IC(x, t) /\ Has(P, x, t) /\ m.mcommitIndex <= x /\ t <= m.mterm /\ CP(m.mlog, m.mcommitIndex, P)
  BY <1>3 DEF SM3, Cert
<1>10. m.mcommitIndex <= Len(log[i]) /\ \A k \in 1..m.mcommitIndex : log[i][k] = m.mlog[k]
  <2>1. CASE m.mentries = << >>
    <3>1. Len(m.mentries) = 0  BY <2>1, EmptySeq
    <3>2. m.mprevLogIndex > 0  BY <1>3, <1>4a, <1>4b, <1>5, <3>1, SMT
    <3>3. m.mprevLogIndex <= Len(log[i]) /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term  BY <1>1, <3>2
    <3>4. m.mprevLogTerm = m.mlog[m.mprevLogIndex].term  BY <1>6, <3>2
    <3>5. \A k \in 1..m.mprevLogIndex : log[i][k] = m.mlog[k]
      BY <1>8, <1>7, <1>5, <1>6, <3>2, <3>3, <3>4, LMAgree DEF R14, Has
    <3>6. m.mcommitIndex <= Len(log[i])  BY <3>1, <3>3, <1>4a, <1>4b, <1>5, <1>7, SMT
    <3>7. \A k \in 1..m.mcommitIndex : log[i][k] = m.mlog[k]
      <4> SUFFICES ASSUME NEW k \in 1..m.mcommitIndex PROVE log[i][k] = m.mlog[k]  OBVIOUS
      <4>1. k \in 1..m.mprevLogIndex  BY <3>1, <1>4a, <1>4b, <1>5, SMT
      <4> QED BY <4>1, <3>5
    <3> QED BY <3>6, <3>7
  <2>2. CASE m.mentries # << >>
    <3>1. Len(m.mentries) >= 1  BY <1>5, <2>2, EmptySeq DEF Typed, IsSeq
    <3>2. Len(m.mentries) = 1  BY <3>1, <1>6, <1>5, SMT
    <3>3. Len(log[i]) >= m.mprevLogIndex + 1 /\ log[i][m.mprevLogIndex + 1].term = m.mentries[1].term  BY <1>1, <2>2
    <3>4. m.mentries[1] = m.mlog[m.mprevLogIndex + 1] /\ m.mprevLogIndex + 1 <= Len(m.mlog)
      BY <2>2 DEF R14, R13, R12, R11, R10, R9, B7, MB, M2, M2one
    <3>5. \A k \in 1..(m.mprevLogIndex + 1) : log[i][k] = m.mlog[k]
      BY <1>8, <1>7, <1>5, <3>3, <3>4, LMAgree DEF R14
    <3>6. m.mcommitIndex <= Len(log[i])  BY <3>2, <3>3, <1>4a, <1>4b, <1>5, <1>7, SMT
    <3>7. \A k \in 1..m.mcommitIndex : log[i][k] = m.mlog[k]
      <4> SUFFICES ASSUME NEW k \in 1..m.mcommitIndex PROVE log[i][k] = m.mlog[k]  OBVIOUS
      <4>1. k \in 1..(m.mprevLogIndex + 1)  BY <3>2, <1>4a, <1>4b, <1>5, SMT
      <4> QED BY <4>1, <3>5
    <3> QED BY <3>6, <3>7
  <2> QED BY <2>1, <2>2
<1>11. CP(log[i], m.mcommitIndex, P)
  <2>1. \A k \in 1..m.mcommitIndex : log[i][k] = P[k]
    <3> SUFFICES ASSUME NEW k \in 1..m.mcommitIndex PROVE log[i][k] = P[k]  OBVIOUS
    <3>1. log[i][k] = m.mlog[k]  BY <1>10
    <3>2. m.mlog[k] = P[k]  BY <1>9 DEF CP
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <1>10 DEF CP
<1>12. Cert(log[i], m.mcommitIndex, currentTerm[i])  BY <1>9, <1>11, <1>1, <1>3 DEF Cert
<1> QED BY <1>1, <1>3, <1>12

LEMMA AdvNew ==
  ASSUME R14, AB5, HP, NEW i \in Server, AdvanceCommitIndex(i), commitIndex'[i] > 0, commitIndex'[i] # commitIndex[i]
  PROVE  Cert(log[i], commitIndex'[i], currentTerm[i]) /\ state[i] = Leader
<1>0. TypeOK /\ IT /\ T1  BY DEF R14, R13, R12, R11, R10, R9, B7, HP
<1>1. state[i] = Leader  BY DEF AdvanceCommitIndex
<1>2. PICK e \in elections : e.eleader = i /\ e.eterm = currentTerm[i] /\ Pre(e.elog, log[i])
  BY <1>1 DEF R14, R13, R12, R11, R10, R9, B7, LInv, LInv1
<1>3. <<currentTerm[i], log[i]>> \in hl  BY <1>1 DEF R14, R13, R12, R11, R10, R9, HLB, L2
<1>4. Typed(log[i]) /\ Len(log[i]) \in Nat /\ currentTerm[i] \in Nat  BY <1>0, TypedLen DEF IT, ITb, I1, TypeOK
<1>5. log[i] \in AL  BY DEF AL
<1>6. CASE \E x \in 1..Len(log[i]) : /\ ({i} \cup {k \in Server : matchIndex[i][k] >= x}) \in Quorum
                                    /\ log[i][x].term = currentTerm[i] /\ commitIndex'[i] = x
  <2>1. PICK x \in 1..Len(log[i]) : /\ ({i} \cup {k \in Server : matchIndex[i][k] >= x}) \in Quorum
                                    /\ log[i][x].term = currentTerm[i] /\ commitIndex'[i] = x  BY <1>6
  <2>2. x \in Nat /\ x >= 1  BY <2>1, <1>4
  <2>3. Has(log[i], x, currentTerm[i])  BY <2>1, <2>2, <1>4 DEF Has
  <2> DEFINE sub == {k \in Server : matchIndex[i][k] >= x} \ {i}
  <2>4. (sub \cup {e.eleader}) = {i} \cup {k \in Server : matchIndex[i][k] >= x}  BY <1>2
  <2>5. \A j \in sub : \E r \in hm : /\ r.mtype = AppendEntriesResponse /\ r.msuccess
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = currentTerm[i] /\ r.mmatchIndex >= x
    <3> SUFFICES ASSUME NEW j \in sub PROVE \E r \in hm : /\ r.mtype = AppendEntriesResponse /\ r.msuccess
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = currentTerm[i] /\ r.mmatchIndex >= x  OBVIOUS
    <3>1. j \in Server /\ matchIndex[i][j] >= x /\ matchIndex[i][j] \in Nat  BY <1>0 DEF T1
    <3>2. matchIndex[i][j] > 0  BY <3>1, <2>2, SMT
    <3>3. PICK r \in hm : /\ r.mtype = AppendEntriesResponse /\ r.msuccess /\ r.msource = j /\ r.mdest = i
                          /\ r.mterm = currentTerm[i] /\ r.mmatchIndex >= matchIndex[i][j]
      BY <1>1, <3>1, <3>2 DEF HP, M1
    <3>4. r.mmatchIndex >= x  BY <3>1, <3>3, <2>2, <3>3, AK, SMT DEF AB5, AK
    <3> QED BY <3>3, <3>4, <1>2
  <2>6. ICa(x, currentTerm[i])  BY <2>1, <2>3, <2>4, <2>5, <1>2, <1>3 DEF ICa
  <2>7. IC(x, currentTerm[i])  BY <2>6 DEF IC
  <2>8. CP(log[i], x, log[i])  BY <2>1, <1>4 DEF CP
  <2> QED BY <2>1, <2>2, <2>3, <2>5, <2>7, <2>8, <1>1, <1>4, <1>5 DEF Cert
<1>7. CASE StageAckedIndex(i) > 0 /\ commitIndex'[i] = StageAckedIndex(i)
  <2>0. Typed(log[i])  BY <1>4
  <2> DEFINE u == currentTerm[i]
  <2> DEFINE AE == {en \in StageEntriesOfTerm(stageEntries[i], u) :
                    ({i} \cup {k \in Server : stageMatchSeq[i][k] >= en.seq}) \in SuperQuorum}
  <2> DEFINE SS == {en.baseIndex + en.seq : en \in AE}
  <2>1. PICK B \in Nat : \A k \in Server : \A en \in stageEntries[k] : en.term <= B /\ en.seq <= B /\ en.baseIndex <= B
    BY <1>0 DEF IT, ITb, I4
  <2>2. \A en \in AE : en \in stageEntries[i] /\ en.term = u /\ en.baseIndex \in Nat /\ en.seq \in Nat /\ en.seq >= 1 /\ en.baseIndex + en.seq <= B + B
    BY <2>1, <1>0 DEF IT, ITb, I3, StgOK, StageEntriesOfTerm
  <2>3. StageAckedIndex(i) = IF AE # {} THEN Max(SS) ELSE 0  BY DEF StageAckedIndex
  <2>4. AE # {}  BY <1>7, <2>3
  <2>5. SS \in SUBSET Nat /\ \A y \in SS : y <= B + B  BY <2>2
  <2>5a. SS # {}  BY <2>4
  <2>5b. B + B \in Nat  BY <2>1
  <2>6. Max(SS) \in SS  BY <2>5a, <2>5, <2>5b, MaxProps
  <2>7. PICK se \in AE : commitIndex'[i] = se.baseIndex + se.seq  BY <2>6, <2>3, <1>7
  <2>8. se \in stageEntries[i] /\ se.term = u /\ se.seq >= 1 /\ se.seq \in Nat /\ se.baseIndex \in Nat  BY <2>2
  <2>9. ({i} \cup {k \in Server : stageMatchSeq[i][k] >= se.seq}) \in SuperQuorum  BY <2>7 DEF StageEntriesOfTerm
  <2>10. PICK a \in hb : a[1] = ProleptorOf(se.term) /\ a[2] = se.term
    BY <2>8, <1>0 DEF R14, R13, R12, R11, R10, X1, X1f
  <2>11. a[1] \in Server  BY <2>10 DEF R14, R13, R12, R11, R10, R9, B7, HB, H1
  <2>12. ProleptorOf(u) = i
    <3>1. CASE \E k \in Server : k # i /\ stageMatchSeq[i][k] >= se.seq
      <4>1. PICK k \in Server : k # i /\ stageMatchSeq[i][k] >= se.seq  BY <3>1
      <4>2. stageMatchSeq[i][k] > 0  BY <4>1, <2>8, <1>0 DEF T1, SMT
      <4>3. PICK r \in hm : r.mtype = AppendStageEntriesResponse /\ r.mdest = i /\ r.mterm = u
        BY <1>1, <4>2 DEF HP, S1
      <4> QED BY <4>3 DEF HP, A1
    <3>2. CASE \A k \in Server : k = i \/ ~(stageMatchSeq[i][k] >= se.seq)
      <4>1. {i} \cup {k \in Server : stageMatchSeq[i][k] >= se.seq} = {i}  BY <3>2
      <4>2. n = 1  BY <2>9, <4>1, SingletonSuperQuorum
      <4>3. Cardinality(Server) = 1  BY <4>2 DEF n
      <4>4. PICK y : Server = {y}  BY <4>3, ServerAssm, FS_Singleton
      <4> QED BY <2>10, <2>11, <2>8, <4>4
    <3> QED BY <3>1, <3>2
  <2>13. \E b \in hb : b[1] = e.eleader /\ b[2] = u  BY <2>10, <2>12, <2>8, <1>2
  <2>14. ICb(commitIndex'[i], u)
    <3>1. \E R \in SUBSET Server : (R \cup {e.eleader}) \in SuperQuorum
              /\ \A j \in R \ {e.eleader} : \E r \in hm : r.mtype = AppendStageEntriesResponse
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = u /\ r.mmatchSeq >= se.seq
      <4> DEFINE R == {i} \cup {k \in Server : stageMatchSeq[i][k] >= se.seq}
      <4>1. R \in SUBSET Server  BY <1>2, <1>0
      <4>2. (R \cup {e.eleader}) \in SuperQuorum  BY <2>9, <1>2
      <4>3. \A j \in R \ {e.eleader} : \E r \in hm : r.mtype = AppendStageEntriesResponse
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = u /\ r.mmatchSeq >= se.seq
        <5> SUFFICES ASSUME NEW j \in R \ {e.eleader} PROVE \E r \in hm : r.mtype = AppendStageEntriesResponse
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = u /\ r.mmatchSeq >= se.seq  OBVIOUS
        <5>1. j \in Server /\ stageMatchSeq[i][j] >= se.seq /\ stageMatchSeq[i][j] \in Nat  BY <1>2, <1>0 DEF T1
        <5>2. stageMatchSeq[i][j] > 0  BY <5>1, <2>8, SMT
        <5>3. PICK r \in hm : r.mtype = AppendStageEntriesResponse /\ r.msource = j /\ r.mdest = i /\ r.mterm = u /\ r.mmatchSeq >= stageMatchSeq[i][j]
          BY <1>1, <5>2 DEF HP, S1
        <5>4. r.mmatchSeq >= se.seq  BY <5>3, <5>1, <2>8, SMT DEF HP, A1
        <5> QED BY <5>3, <5>4, <1>2
      <4> QED BY <4>1, <4>2, <4>3
    <3> QED BY <1>2, <2>13, <2>8, <2>7, <3>1 DEF ICb
  <2>15. IC(commitIndex'[i], u)  BY <2>14 DEF IC
  <2>16. PICK e2 \in elections : e2.eterm = u /\ Has(e2.elog, commitIndex'[i], u)  BY <2>14, Wit3 DEF R14
  <2>17. e2 = e  BY <1>2, <2>16 DEF R14, R13, R12, R11, R10, R9, B7, LInv, LInv3
  <2>18. e.elog \in AL /\ Typed(e.elog)  BY <1>0 DEF R14, R13, R12, R11, R10, X1, X1c, IT, ITb, I7
  <2>19. commitIndex'[i] \in Nat /\ commitIndex'[i] <= Len(e.elog)  BY <2>16, <2>17 DEF Has
  <2>20. CP(log[i], commitIndex'[i], e.elog)
    <3>1. commitIndex'[i] <= Len(log[i])  BY <1>2, <2>19, <1>4, <2>18, TypedLen DEF Pre, SMT
    <3>2. \A k \in 1..commitIndex'[i] : log[i][k] = e.elog[k]
      <4> SUFFICES ASSUME NEW k \in 1..commitIndex'[i] PROVE log[i][k] = e.elog[k]  OBVIOUS
      <4>1. k \in 1..Len(e.elog)  BY <2>19, <2>18, TypedLen, SMT
      <4> QED BY <4>1, <1>2 DEF Pre
    <3> QED BY <3>1, <3>2 DEF CP
  <2>21. Has(e.elog, commitIndex'[i], u)  BY <2>16, <2>17
  <2>22. u \in Nat  BY <1>4
  <2> QED BY <2>15, <2>18, <2>19, <2>20, <2>21, <2>22, <1>1 DEF Cert
<1> QED BY <1>6, <1>7, <1>0, AdvCases DEF HP

=============================================================================
