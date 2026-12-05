------------------------------ MODULE ProlepsisLM4 ------------------------------
(***************************************************************************)
(* Log Matching, step proof part 1: invariants persist for old logs, and   *)
(* inherit along prefixes / agreeing logs.                                 *)
(***************************************************************************)
EXTENDS ProlepsisLM3

GoodPos(l, x) == LApos(l, x) /\ LBpos(l, x) /\ LB2pos(l, x)
GoodAll(l) == \A x \in 1..Len(l) : GoodPos(l, x)

LEMMA InhPos ==
  ASSUME NEW l, NEW l2, NEW x \in 1..Len(l), NEW y, y \in 1..Len(l2), y = x,
         \A k \in 1..x : l2[k] = l[k], GoodPos(l, x)'
  PROVE  GoodPos(l2, y)'
<1>1. l2[y] = l[x]  OBVIOUS
<1>2. \A f : PreP(l, x, f) => PreP(l2, y, f)  BY DEF PreP
<1> QED BY <1>1, <1>2 DEF GoodPos, LApos, LBpos, LB2pos

LEMMA SxTypedP ==
  ASSUME R10, PNext, NEW a \in hb
  PROVE  Typed(Sx(a)')
<1>0. a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3])  BY DEF R10, R9, B7, HB, H1
<1>0a. IT'  BY ITStep DEF R10, R9, B7
<1>2. StgSet(stageEntries'[a[1]]) /\ BoundOK(stageEntries'[a[1]])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries'[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY <1>0a DEF IT, ITb, I4
  <2> QED BY <2>1, <1>0, <1>0a DEF IT, ITb, I3, StgSet, BoundOK
<1>3. Typed(CanonicalLogEntries(stageEntries'[a[1]], a[2]))  BY <1>0, <1>2, CLETyped
<1> QED BY <1>0, <1>3, TypedConcat DEF Sx

\* old logs keep all the properties (hl, hb, elections, stage only grow; S_u only grows)
THEOREM Persist ==
  ASSUME R10, LB, RNext
  PROVE  \A l \in AL : \A x \in 1..Len(l) : GoodPos(l, x)'
<1>P. PNext  BY DEF RNext, QNext
<1>0. hl \subseteq hl' /\ hb \subseteq hb'  BY DEF RNext, QNext
<1>1. elections \subseteq elections'  BY <1>P, ElecMono DEF R10, R9, B7
<1>2. \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]  BY <1>P, StageMonoStep DEF R10, R9
<1> SUFFICES ASSUME NEW l \in AL, NEW x \in 1..Len(l) PROVE GoodPos(l, x)'  OBVIOUS
<1>3. LApos(l, x)  BY DEF LB, LA, LAone
<1>4. LBpos(l, x)  BY DEF LB, LBb, LBone
<1>5. LB2pos(l, x)  BY DEF LB, LB2, LB2one
<1>6. LApos(l, x)'  BY <1>3, <1>0 DEF LApos, PreP
<1>7. LBpos(l, x)'
  <2> SUFFICES ASSUME l[x].canonicalized
               PROVE  \E a \in hb' : a[2] = l[x].term /\ PreP(l, x, Sx(a)')
    BY DEF LBpos
  <2>1. PICK a \in hb : a[2] = l[x].term /\ PreP(l, x, Sx(a))  BY <1>4 DEF LBpos
  <2>2. Pre(Sx(a), Sx(a)')  BY <1>P, SxExt DEF R10
  <2>3. Typed(Sx(a)) /\ Typed(Sx(a)')  BY <1>P, SxTyped, SxTypedP DEF R10
  <2>4. x \in Nat  OBVIOUS
  <2>5. PreP(l, x, Sx(a)')  BY <2>1, <2>2, <2>3, <2>4, PrePTrans
  <2> QED BY <2>1, <2>5, <1>0
<1>8. LB2pos(l, x)'
  <2> SUFFICES ASSUME l[x].canonicalized
               PROVE  \/ /\ ProleptorOf(l[x].term) \in Server
                         /\ \E s \in stageEntries'[ProleptorOf(l[x].term)] :
                              s.term = l[x].term /\ {k \in Server : s \in stageEntries'[k]} \in Quorum
                      \/ \E e \in elections' : e.eterm = l[x].term /\ \E a \in hb' : a[1] = e.eleader /\ a[2] = e.eterm
    BY DEF LB2pos
  <2>1. CASE /\ ProleptorOf(l[x].term) \in Server
             /\ \E s \in stageEntries[ProleptorOf(l[x].term)] :
                  s.term = l[x].term /\ {k \in Server : s \in stageEntries[k]} \in Quorum
    <3>1. PICK s \in stageEntries[ProleptorOf(l[x].term)] :
              s.term = l[x].term /\ {k \in Server : s \in stageEntries[k]} \in Quorum  BY <2>1
    <3>2. s \in stageEntries'[ProleptorOf(l[x].term)]  BY <3>1, <2>1, <1>2
    <3>3. {k \in Server : s \in stageEntries[k]} \subseteq {k \in Server : s \in stageEntries'[k]}  BY <1>2
    <3>4. {k \in Server : s \in stageEntries'[k]} \in Quorum  BY <3>1, <3>3, QuorumSuperset
    <3> QED BY <3>1, <3>2, <3>4, <2>1
  <2>2. CASE \E e \in elections : e.eterm = l[x].term /\ \E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm
    <3>1. PICK e \in elections : e.eterm = l[x].term /\ \E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm  BY <2>2
    <3>2. PICK a \in hb : a[1] = e.eleader /\ a[2] = e.eterm  BY <3>1
    <3> QED BY <3>1, <3>2, <1>0, <1>1
  <2> QED BY <1>5, <2>1, <2>2 DEF LB2pos
<1> QED BY <1>6, <1>7, <1>8 DEF GoodPos


LEMMA NewCR ==
  ASSUME R10, LB, RNext, NEW i \in Server, NEW v \in Value, state[i] = Leader, ClientRequest(i, v),
         NEW l2, l2 = log'[i]
  PROVE  \A x \in 1..Len(l2) : GoodPos(l2, x)'
<1>P. PNext  BY DEF RNext, QNext
<1> DEFINE entry == [term |-> currentTerm[i], value |-> v, canonicalized |-> FALSE]
<1>1. log' = [log EXCEPT ![i] = Append(log[i], entry)] /\ UNCHANGED serverVars
  BY StateAssm DEF ClientRequest
<1>2. DOMAIN log = Server  BY DEF R10, R9, B7, IT, ITb, I0
<1>3. l2 = Append(log[i], entry)  BY <1>1, <1>2
<1>4. Typed(log[i]) /\ Ent(entry)  BY DEF R10, R9, B7, IT, ITb, I1, TypeOK, Ent
<1>5. Len(l2) = Len(log[i]) + 1 /\ (\A k \in 1..Len(log[i]) : l2[k] = log[i][k]) /\ l2[Len(log[i]) + 1] = entry
  BY <1>3, <1>4, TypedAppend
<1>6. Len(log[i]) \in Nat  BY <1>4, TypedLen
<1>7. log[i] \in AL  BY DEF AL
<1>7a. PICK ll : ll = log[i]  OBVIOUS
<1>8. state'[i] = Leader /\ currentTerm'[i] = currentTerm[i] /\ log'[i] = l2  BY <1>1 DEF serverVars
<1>9. <<currentTerm'[i], log'[i]>> \in hl'  BY <1>8 DEF RNext
<1>PP. \A l \in AL : \A x \in 1..Len(l) : GoodPos(l, x)'  BY Persist
<1> SUFFICES ASSUME NEW x \in 1..Len(l2) PROVE GoodPos(l2, x)'  OBVIOUS
<1>10. CASE x <= Len(log[i])
  <2>1. x \in 1..Len(log[i])  BY <1>10, <1>5, <1>6
  <2>2. GoodPos(ll, x)'  BY <1>7, <1>7a, <2>1, <1>PP
  <2>3. \A k \in 1..x : l2[k] = log[i][k]
    <3> SUFFICES ASSUME NEW k \in 1..x PROVE l2[k] = log[i][k]  OBVIOUS
    <3>1. k \in 1..Len(log[i])  BY <1>10, <1>6, SMT
    <3> QED BY <3>1, <1>5
  <2>4. x \in 1..Len(ll)  BY <2>1, <1>7a
  <2>5. \A k \in 1..x : l2[k] = ll[k]  BY <2>3, <1>7a
  <2> QED BY <2>4, <2>2, <2>5, <1>7a, InhPos
<1>11. CASE ~(x <= Len(log[i]))
  <2>1. x = Len(log[i]) + 1  BY <1>11, <1>5, <1>6
  <2>2. l2[x] = entry  BY <2>1, <1>5
  <2>3. LApos(l2, x)'
    <3> SUFFICES ASSUME ~l2[x].canonicalized
                 PROVE  \E a \in hl' : a[1] = l2[x].term /\ PreP(l2, x, a[2])
      BY DEF LApos
    <3> QED BY <1>9, <1>8, <2>2, <2>1, <1>5 DEF PreP
  <2> QED BY <2>3, <2>2 DEF GoodPos, LBpos, LB2pos
<1> QED BY <1>10, <1>11


LEMMA NewHAER ==
  ASSUME R10, LB, RNext, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(i, j, m),
         NEW l2, l2 = log'[i]
  PROVE  \A x \in 1..Len(l2) : GoodPos(l2, x)'
<1>P. PNext  BY DEF RNext, QNext
<1>PP. \A l \in AL : \A x \in 1..Len(l) : GoodPos(l, x)'  BY Persist
<1>0. PICK ll : ll = log[i]  OBVIOUS
<1>1. ll \in AL  BY <1>0 DEF AL
<1>2. Typed(ll) /\ Typed(m.mentries) /\ Typed(m.mlog) /\ m.mprevLogIndex \in Nat
  BY <1>0 DEF R10, R9, B7, IT, ITb, I1, I6, MTy
<1>3. m.mlog \in AL  BY DEF R10, X1, X1d
<1>4. DOMAIN log = Server  BY DEF R10, R9, B7, IT, ITb, I0
<1>5. \/ UNCHANGED log
      \/ /\ m.mentries # << >> /\ Len(ll) >= m.mprevLogIndex + 1
         /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(ll) - 1) |-> ll[k]]]
      \/ /\ m.mentries # << >> /\ Len(ll) = m.mprevLogIndex /\ AELogOk(i, m)
         /\ log' = [log EXCEPT ![i] = Append(ll, m.mentries[1])]
  BY <1>0, HAERLog
<1> SUFFICES ASSUME NEW x \in 1..Len(l2) PROVE GoodPos(l2, x)'  OBVIOUS
<1>6. CASE UNCHANGED log
  <2>1. l2 = ll  BY <1>6, <1>0, <1>4
  <2> QED BY <2>1, <1>1, <1>PP
<1>7. CASE /\ m.mentries # << >> /\ Len(ll) >= m.mprevLogIndex + 1
           /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(ll) - 1) |-> ll[k]]]
  <2>1. Len(ll) \in Nat /\ Len(ll) >= 1  BY <1>2, <1>7, TypedLen
  <2>2. l2 = [k \in 1..(Len(ll) - 1) |-> ll[k]]  BY <1>7, <1>4, <1>0
  <2>3. Len(l2) = Len(ll) - 1 /\ \A k \in 1..(Len(ll) - 1) : l2[k] = ll[k]  BY <2>1, <2>2, <1>2, TypedPrefix
  <2>4. x \in 1..Len(ll)  BY <2>3, <2>1, SMT
  <2>5. GoodPos(ll, x)'  BY <1>1, <2>4, <1>PP
  <2>6. \A k \in 1..x : l2[k] = ll[k]  BY <2>3, <2>1, SMT
  <2> QED BY <2>4, <2>5, <2>6, InhPos
<1>8. CASE /\ m.mentries # << >> /\ Len(ll) = m.mprevLogIndex /\ AELogOk(i, m)
           /\ log' = [log EXCEPT ![i] = Append(ll, m.mentries[1])]
  <2>1. PICK mm : mm = m.mlog  OBVIOUS
  <2>2. M2one(m)  BY DEF R10, R9, B7, MB, M2
  <2>3. m.mprevLogIndex + 1 <= Len(mm) /\ m.mentries[1] = mm[m.mprevLogIndex + 1]
        /\ (m.mprevLogIndex > 0 => m.mprevLogTerm = mm[m.mprevLogIndex].term)
    BY <2>1, <2>2, <1>8 DEF M2one
  <2>4. Len(m.mentries) \in Nat /\ Len(m.mentries) >= 1
    <3>1. PICK S : m.mentries \in Seq(S)  BY <1>2 DEF Typed, IsSeq
    <3> QED BY <3>1, <1>8, EmptySeq, <1>2, TypedLen
  <2>5. Ent(m.mentries[1])  BY <2>4, <1>2 DEF Typed
  <2>6. l2 = Append(ll, m.mentries[1])  BY <1>8, <1>4, <1>0
  <2>7. Len(l2) = Len(ll) + 1 /\ (\A k \in 1..Len(ll) : l2[k] = ll[k]) /\ l2[Len(ll) + 1] = m.mentries[1]
    BY <2>6, <1>2, <2>5, TypedAppend
  <2>8. mm \in AL /\ Typed(mm)  BY <2>1, <1>3, <1>2
  <2>9. \A k \in 1..Len(ll) : ll[k] = mm[k]
    <3>1. CASE Len(ll) = 0  BY <3>1
    <3>2. CASE Len(ll) # 0
      <4>1. Len(ll) \in Nat /\ Len(ll) >= 1  BY <3>2, <1>2, TypedLen
      <4>2. m.mprevLogIndex = Len(ll) /\ m.mprevLogIndex > 0 /\ m.mprevLogIndex <= Len(ll)
            /\ m.mprevLogTerm = ll[m.mprevLogIndex].term
        BY <1>8, <4>1, <1>0, SMT DEF AELogOk
      <4>3. ll[Len(ll)].term = mm[Len(ll)].term  BY <4>2, <2>3
      <4>4. Len(ll) <= Len(mm)  BY <2>3, <4>2, <2>8, TypedLen, <1>2, SMT
      <4> QED BY <1>1, <2>8, <4>1, <4>3, <4>4, LMCor DEF R10
    <3> QED BY <3>1, <3>2
  <2>10. \A k \in 1..Len(l2) : l2[k] = mm[k]
    <3> SUFFICES ASSUME NEW k \in 1..Len(l2) PROVE l2[k] = mm[k]  OBVIOUS
    <3>1. Len(ll) \in Nat  BY <1>2, TypedLen
    <3>2. CASE k <= Len(ll)  BY <3>2, <2>7, <2>9, <3>1
    <3>3. CASE ~(k <= Len(ll))
      <4>1. k = Len(ll) + 1  BY <3>3, <2>7, <3>1
      <4> QED BY <4>1, <2>7, <2>3, <1>8
    <3> QED BY <3>2, <3>3
  <2>11. x \in 1..Len(mm)  BY <2>7, <2>3, <1>8, <1>2, <2>8, TypedLen, SMT
  <2>12. GoodPos(mm, x)'  BY <2>8, <2>11, <1>PP
  <2>13. \A k \in 1..x : l2[k] = mm[k]
    <3> SUFFICES ASSUME NEW k \in 1..x PROVE l2[k] = mm[k]  OBVIOUS
    <3>1. Len(l2) \in Nat  BY <2>7, <1>2, TypedLen
    <3>2. k \in 1..Len(l2)  BY <3>1, SMT
    <3> QED BY <3>2, <2>10
  <2> QED BY <2>11, <2>12, <2>13, <2>1, InhPos
<1> QED BY <1>5, <1>6, <1>7, <1>8

=============================================================================
