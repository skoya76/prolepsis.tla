------------------------------ MODULE SLSim4 ------------------------------
(***************************************************************************)
(* Continued from Receive: the handlers that touch stage (the RequestVote request and response, *)
(* the RequestLeadership request, and the AppendStageEntries request). *)
(***************************************************************************)
EXTENDS SLSim3

LEMMA RVReplyGM ==
  ASSUME PF, EX, NEW i \in Server, NEW t \in Nat, NEW r,
         r = [mtype |-> RequestVoteResponse, mterm |-> r.mterm, mvoteGranted |-> r.mvoteGranted, mlog |-> r.mlog,
              mstageLog |-> PastStageLog(i, t), msource |-> r.msource, mdest |-> r.mdest]
  PROVE  GM(r) /\ r.mstageLog = PastStageLog(i, t)
<1>0. PFa  BY DEF PF
<1>1. r.mtype = RequestVoteResponse /\ r.mstageLog = PastStageLog(i, t)  OBVIOUS
<1>2. r.mstageLog \in [Nat -> SetS]  BY <1>0, <1>1, EmptyStageS DEF PFa, PastStageLog, Term
<1>3. \A u \in Nat : NormS(r.mstageLog[u])
  <2> SUFFICES ASSUME NEW u \in Nat PROVE NormS(r.mstageLog[u])  OBVIOUS
  <2>1. r.mstageLog[u] = IF u < t /\ ProleptorOf(u) # i THEN stageLog[i][u] ELSE EmptyStage  BY <1>1 DEF PastStageLog, Term
  <2> QED BY <2>1 DEF EX, NormS, EmptyStage
<1>4. RVShape(r)  BY <1>1 DEF RVShape
<1>5. r.mtype # RequestLeadershipRequest  BY <1>1, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF GM, EXm

LEMMA SimHRVReq ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteRequest, HandleRequestVoteRequest(i, j, m)
  PROVE  O!HandleRequestVoteRequest(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. Fm(m) = m /\ m.mterm \in Nat  BY FmProps, MsgDistinct DEF TypeOK, MsgOK
<1> DEFINE gr == /\ m.mterm = currentTerm[i]
                 /\ \/ m.mlastLogTerm > LastTerm(log[i])
                    \/ /\ m.mlastLogTerm = LastTerm(log[i])
                       /\ m.mlastLogIndex >= Len(log[i])
                 /\ votedFor[i] \in {Nil, j}
<1> DEFINE lit(g) == [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> g,
                      mlog |-> log[i], mstageLog |-> PastStageLog(i, m.mterm), msource |-> i, mdest |-> j]
<1>2. Reply(lit(gr), m)  BY DEF HandleRequestVoteRequest, gr
<1>3. GM(lit(gr))  BY <1>1, RVReplyGM DEF TypeOK, ITN
<1>4. GM(m)  BY <1>0 DEF BagOK
<1>5. MB' = O!WithoutMessage(m, O!WithMessage(Fm(lit(gr)), MB))
  <2>1. messages' = WithoutMessage(m, WithMessage(lit(gr), messages))  BY <1>2 DEF Reply
  <2> QED BY <1>0, <1>3, <1>4, <1>1, <2>1, MapReply, OpEq DEF MB
<1>6. PFa  BY DEF ITN, PF
<1>7. Fm(lit(gr)) = [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i], mvoteGranted |-> gr,
               mlog |-> log[i], mstageEntries |-> O!PastStageEntries(i, m.mterm), msource |-> i, mdest |-> j]
  <2>1. O!PastStageEntries(i, m.mterm) = View(PastStageLog(i, m.mterm))  BY <1>1, <1>6, PastView
  <2> QED BY <2>1 DEF Fm
<1>8. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleRequestVoteRequest, candidateVars, stageVars
<1>9. SE' = SE /\ VSE' = VSE  BY <1>8, SEUnch, VSEUnch
<1>10. O!LastTerm(log[i]) = LastTerm(log[i])  BY OpEq
<1> QED BY <1>5, <1>7, <1>9, <1>10, OpEq DEF O!HandleRequestVoteRequest, HandleRequestVoteRequest, O!Reply, Reply, gr, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA FmRV ==
  ASSUME NEW m, m.mtype = RequestVoteResponse
  PROVE  /\ Fm(m).mterm = m.mterm /\ Fm(m).mvoteGranted = m.mvoteGranted /\ Fm(m).mlog = m.mlog
         /\ Fm(m).mstageEntries = View(m.mstageLog) /\ Fm(m).mtype = m.mtype
BY DEF Fm

LEMMA SimHRVResp ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, m.msource = j, m.mdest = i, HandleRequestVoteResponse(i, j, m)
  PROVE  O!HandleRequestVoteResponse(i, j, Fm(m))
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. PFa /\ PFh  BY DEF ITN, PF
<1>2. RVMsg(m)  BY <1>1 DEF PFh
<1>3. m.mstageLog \in [Nat -> SetS]  BY <1>2 DEF RVMsg
<1>4. MB' = WithoutMessage(Fm(m), MB)  BY <1>0, DiscardSim DEF HandleRequestVoteResponse
<1>5. stageLog' = stageLog
      /\ voterStageLog' = [voterStageLog EXCEPT ![i][j] = [w \in Nat |-> LongerStage(voterStageLog[i][j][w], m.mstageLog[w])]]
  BY DEF HandleRequestVoteResponse, stageVars, Term
<1>6. SE' = SE  BY <1>5, SEUnch
<1> DEFINE M == [w \in Nat |-> LongerStage(voterStageLog[i][j][w], m.mstageLog[w])]
<1>7. M \in [Nat -> SetS] /\ View(M) = View(voterStageLog[i][j]) \cup View(m.mstageLog)
  <2>1. \A w \in Nat : Ne(m.mstageLog[w]) => ProleptorOf(w) \in Server /\ Ext(m.mstageLog[w], stageLog[ProleptorOf(w)][w])
    BY <1>2 DEF RVMsg
  <2> QED BY <1>1, <1>3, <2>1, ViewLonger DEF M, ITN
<1>8. VSE' = [VSE EXCEPT ![i][j] = VSE[i][j] \cup View(m.mstageLog)]
  <2>1. \A a \in Server : \A b \in Server : voterStageLog'[a][b] = IF a = i /\ b = j THEN M ELSE voterStageLog[a][b]
    BY <1>5, <1>1 DEF PFa
  <2>2. \A a \in Server : \A b \in Server :
          VSE'[a][b] = IF a = i /\ b = j THEN VSE[i][j] \cup View(m.mstageLog) ELSE VSE[a][b]
    BY <2>1, <1>7 DEF VSE
  <2> QED BY <2>2 DEF VSE
<1>9. Fm(m).mterm = m.mterm /\ Fm(m).mvoteGranted = m.mvoteGranted /\ Fm(m).mlog = m.mlog
      /\ Fm(m).mstageEntries = View(m.mstageLog)  BY FmRV
<1> QED BY <1>4, <1>6, <1>8, <1>9, OpEq DEF O!HandleRequestVoteResponse, HandleRequestVoteResponse, O!Discard, Discard, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimHRLReq ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestLeadershipRequest, HandleRequestLeadershipRequest(i, j, m)
  PROVE  O!HandleRequestLeadershipRequest(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. Fm(m) = m /\ m.mterm \in Nat  BY FmProps, MsgDistinct DEF TypeOK, MsgOK
<1>2. PFa  BY DEF ITN, PF
<1>3. RLTy(m)  BY MsgDistinct DEF EX, EXm
<1>4. PastStageLog(i, m.mterm) \in [Nat -> SetS]  BY <1>1, <1>2, EmptyStageS DEF PFa, PastStageLog, Term
<1> DEFINE gr == /\ CanVoteForProleptor(i, j, m.mterm)
                 /\ /\ \/ m.mlastLog.term > LastTerm(log[i])
                       \/ /\ m.mlastLog.term = LastTerm(log[i])
                          /\ m.mlastLog.index >= Len(log[i])
                    /\ IsLastLogReadyForNewStage(m.mlastLog, PastStageLog(i, m.mterm))
<1>5. O!IsLastLogReadyForNewStage(m.mlastLog, O!PastStageEntries(i, m.mterm))
      = IsLastLogReadyForNewStage(m.mlastLog, PastStageLog(i, m.mterm))
  <2>1. O!PastStageEntries(i, m.mterm) = View(PastStageLog(i, m.mterm))  BY <1>1, <1>2, PastView
  <2>2. m.mlastLog.term \in Nat /\ m.mlastLog.index \in Nat  BY <1>3 DEF RLTy
  <2>3. O!IsLastLogReadyForNewStage(m.mlastLog, View(PastStageLog(i, m.mterm)))
         <=> IsLastLogReadyForNewStage(m.mlastLog, PastStageLog(i, m.mterm))
    BY <2>2, <1>4, ReadyView
  <2>4. O!IsLastLogReadyForNewStage(m.mlastLog, O!PastStageEntries(i, m.mterm))
         = O!IsLastLogReadyForNewStage(m.mlastLog, View(PastStageLog(i, m.mterm)))  BY <2>1
  <2>5. O!IsLastLogReadyForNewStage(m.mlastLog, View(PastStageLog(i, m.mterm)))
         = IsLastLogReadyForNewStage(m.mlastLog, PastStageLog(i, m.mterm))  BY <2>3 DEF O!IsLastLogReadyForNewStage, IsLastLogReadyForNewStage
  <2> QED BY <2>4, <2>5
<1>6. O!LastTerm(log[i]) = LastTerm(log[i])  BY OpEq
<1> DEFINE lit(g) == [mtype |-> RequestLeadershipResponse, mterm |-> currentTerm[i], mvoteGranted |-> g,
                      msource |-> i, mdest |-> j]
<1>7. Reply(lit(gr), m)  BY DEF HandleRequestLeadershipRequest, gr
<1>8. lit(gr).mtype # RequestVoteResponse /\ lit(gr).mtype # RequestLeadershipRequest  BY MsgDistinct
<1>9. MB' = O!WithoutMessage(Fm(m), O!WithMessage(lit(gr), MB))  BY <1>0, <1>7, <1>8, ReplySimNS
<1>10. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleRequestLeadershipRequest, candidateVars, stageVars
<1>11. SE' = SE /\ VSE' = VSE  BY <1>10, SEUnch, VSEUnch
<1> QED BY <1>1, <1>5, <1>6, <1>9, <1>11, OpEq DEF O!HandleRequestLeadershipRequest, HandleRequestLeadershipRequest, O!Reply, Reply, gr, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA ArA ==
  ASSUME NEW L \in Nat, NEW q \in Nat, q >= 1
  PROVE  /\ q = 1 => L >= q - 1
         /\ (q # 1 /\ L >= q - 1) => q - 1 \in 1..L
         /\ (L = q - 1) => L + 1 = q
         /\ L + 1 > 0
         /\ (L >= q - 1 /\ ~(L = q - 1)) => (L >= q /\ L > 0 /\ q \in 1..L)
BY SMT

LEMMA AppendFacts ==
  ASSUME NEW q \in Seq(Value), NEW v \in Value, Len(q) \in Nat
  PROVE  /\ Append(q, v) \in Seq(Value) /\ Len(Append(q, v)) = Len(q) + 1
         /\ Append(q, v)[Len(q) + 1] = v /\ \A k \in 1..Len(q) : Append(q, v)[k] = q[k]
BY AppendProperties

LEMMA ArC ==
  ASSUME NEW L \in Nat, NEW k, k \in 1..(L + 1)
  PROVE  k \in Nat
BY SMT

LEMMA ArB ==
  ASSUME NEW L \in Nat, NEW q \in Nat, NEW k \in Nat
  PROVE  /\ (k \in 1..L /\ k = q - 1) => L >= q - 1
         /\ (k \in 1..(L + 1) /\ k <= L) => L > 0
         /\ (k \in 1..(L + 1) /\ ~(k <= L)) => k = L + 1
BY SMT

ASEPred(i, j, m) ==
  LET u == m.mterm
             e == m.mentry
             s == stageLog[i][u]
             newS == IF Len(s.values) = e.seq - 1
                     THEN [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)]
                     ELSE s
         IN /\ u \in Nat /\ i # j /\ ProleptorOf(u) = j /\ e.seq \in Nat /\ 1 <= e.seq
            /\ (e.seq = 1 \/ \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1)
                  <=> Len(s.values) >= e.seq - 1
            /\ (O!IsLastLogReadyForNewStage(LastLog(log[i]), O!PastStageEntries(i, u))
                  <=> IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u)))
            /\ (Len(s.values) >= e.seq - 1 =>
                  /\ newS \in SetS /\ Ext(s, newS)
                  /\ [stageLog[i] EXCEPT ![u] = newS] \in [Nat -> SetS]
                  /\ View([stageLog[i] EXCEPT ![u] = newS]) = View(stageLog[i]) \cup {e}
                  /\ (\A k \in Server : stageLog[i] \in [Nat -> SetS])
                  /\ Len(newS.values) > 0 /\ (Len(newS.values) > 0 => Ext(newS, stageLog[j][u])))

LEMMA ASEFacts ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesRequest, m.msource = j, m.mdest = i
  PROVE  ASEPred(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>2. PFa /\ PFc /\ PFf /\ PFi  BY DEF ITN, PF
<1>3. ASEMsg(m)  BY <1>2 DEF PFf
<1> DEFINE u == m.mterm
<1> DEFINE e == m.mentry
<1> DEFINE s == stageLog[i][u]
<1> DEFINE ps == stageLog[j][u]
<1> DEFINE newS == IF Len(s.values) = e.seq - 1
                   THEN [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)]
                   ELSE s
<1>4. u \in Nat /\ s \in SetS /\ ps \in SetS /\ stageLog[i] \in [Nat -> SetS] /\ i # j /\ ProleptorOf(u) = j
  BY <1>2, <1>3 DEF ASEMsg, PFa, TypeOK, MsgOK
<1>5. e \in [term : Nat, seq : Nat, baseIndex : Nat, baseTerm : Nat, value : Value] /\ e.term = u /\ 1 <= e.seq
      /\ e.seq <= Len(ps.values) /\ e.value = ps.values[e.seq]
      /\ e.baseIndex = ps.baseIndex /\ e.baseTerm = ps.baseTerm
  BY <1>3, <1>4 DEF ASEMsg
<1>6. Len(s.values) \in Nat /\ Len(ps.values) \in Nat /\ e.seq \in Nat /\ e.baseIndex \in Nat /\ e.baseTerm \in Nat /\ e.value \in Value
  BY <1>4, <1>5, SetSFacts
<1>7. Ne(s) => Ext(s, ps)  BY <1>2, <1>4 DEF PFc
<1>8. (e.seq = 1 \/ \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1) <=> Len(s.values) >= e.seq - 1
  <2>1. ASSUME e.seq = 1 \/ \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1
        PROVE  Len(s.values) >= e.seq - 1
    <3>1. CASE e.seq = 1  BY <3>1, <1>6, <1>5, ArA
    <3>2. CASE \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1
      <4>1. PICK previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1  BY <3>2
      <4>2. O!StageEntriesOfTerm(SE[i], u) = {RecOf(stageLog[i], u, k) : k \in 1..Len(s.values)}
        BY <1>4, ViewOfTerm DEF SE
      <4>3. PICK k \in 1..Len(s.values) : previous = RecOf(stageLog[i], u, k)  BY <4>1, <4>2
      <4>4. previous.seq = k  BY <4>3 DEF RecOf
      <4>5. Len(s.values) \in Nat /\ e.seq \in Nat /\ k \in 1..Len(s.values) /\ k = e.seq - 1  BY <4>1, <4>4, <4>3, <1>5, <1>6
      <4> QED BY <4>5, <1>5, ArB
    <3> QED BY <2>1, <3>1, <3>2
  <2>2. ASSUME Len(s.values) >= e.seq - 1 PROVE e.seq = 1 \/ \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1
    <3>1. CASE e.seq = 1  BY <3>1
    <3>2. CASE e.seq # 1
      <4>1. e.seq - 1 \in 1..Len(s.values)  BY <3>2, <2>2, <1>5, <1>6, ArA
      <4>2. RecOf(stageLog[i], u, e.seq - 1) \in O!StageEntriesOfTerm(SE[i], u)  BY <4>1, <1>4, ViewOfTerm DEF SE
      <4>3. RecOf(stageLog[i], u, e.seq - 1).seq = e.seq - 1  BY DEF RecOf
      <4> QED BY <4>2, <4>3
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>1, <2>2
<1>9. Typed(log[i])  BY DEF ITN, LP, L1
<1>10. LastLog(log[i]).term \in Nat /\ LastLog(log[i]).index \in Nat  BY <1>9, TypedLen, TypedLastTerm DEF LastLog
<1>11. PastStageLog(i, u) \in [Nat -> SetS]  BY <1>2, <1>4, EmptyStageS DEF PFa, PastStageLog, Term
<1>12. O!IsLastLogReadyForNewStage(LastLog(log[i]), O!PastStageEntries(i, u)) <=> IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u))
  <2>1. O!PastStageEntries(i, u) = View(PastStageLog(i, u))  BY <1>2, <1>4, PastView
  <2>2. O!IsLastLogReadyForNewStage(LastLog(log[i]), View(PastStageLog(i, u))) <=> IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u))
    BY <1>10, <1>11, ReadyView
  <2> QED BY <2>1, <2>2
<1>13. ASSUME Len(s.values) >= e.seq - 1
       PROVE  /\ newS \in SetS /\ Ext(s, newS)
              /\ [stageLog[i] EXCEPT ![u] = newS] \in [Nat -> SetS]
              /\ View([stageLog[i] EXCEPT ![u] = newS]) = View(stageLog[i]) \cup {e}
              /\ Len(newS.values) > 0 /\ Ext(newS, ps)
  <2>1. CASE Len(s.values) = e.seq - 1
    <3>1. Len(s.values) > 0 => s.baseIndex = e.baseIndex /\ s.baseTerm = e.baseTerm
      <4> SUFFICES ASSUME Len(s.values) > 0 PROVE s.baseIndex = e.baseIndex /\ s.baseTerm = e.baseTerm  OBVIOUS
      <4>1. Ext(s, ps)  BY <1>7 DEF Ne
      <4> QED BY <4>1, <1>5 DEF Ext
    <3>2. newS = [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)]  BY <2>1
    <3>2a. newS.values = Append(s.values, e.value) /\ newS.baseIndex = e.baseIndex /\ newS.baseTerm = e.baseTerm  BY <3>2
    <3>2c. s.values \in Seq(Value) /\ e.value \in Value /\ e.baseIndex \in Nat /\ e.baseTerm \in Nat  BY <1>4, <1>6 DEF SetS
    <3>2d. Append(s.values, e.value) \in Seq(Value) /\ Len(Append(s.values, e.value)) = Len(s.values) + 1
           /\ Append(s.values, e.value)[Len(s.values) + 1] = e.value
           /\ \A k \in 1..Len(s.values) : Append(s.values, e.value)[k] = s.values[k]
      BY <3>2c, <1>6, AppendFacts
    <3>2e1. [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)] \in SetS
      BY <3>2c, <3>2d DEF SetS
    <3>2e. newS \in SetS  BY <3>2, <3>2e1
    <3>2f. Ext(s, newS)
      <4>1. Len(s.values) <= Len(newS.values)  BY <3>2a, <3>2d, <1>6
      <4>2. \A k \in 1..Len(s.values) : s.values[k] = newS.values[k]  BY <3>2a, <3>2d
      <4>3. Len(s.values) > 0 => s.baseIndex = newS.baseIndex /\ s.baseTerm = newS.baseTerm  BY <3>1, <3>2a
      <4> QED BY <4>1, <4>2, <4>3 DEF Ext
    <3>3. newS \in SetS /\ Ext(s, newS) /\ Len(newS.values) = Len(s.values) + 1
          /\ newS.values[Len(s.values) + 1] = e.value /\ \A k \in 1..Len(s.values) : newS.values[k] = s.values[k]
      BY <3>2a, <3>2d, <3>2e, <3>2f
    <3>4. Ext(newS, ps)
      <4>1. Len(newS.values) <= Len(ps.values)
          <5>1. Len(s.values) + 1 = e.seq  BY <2>1, <1>6, ArA, <1>5
          <5> QED BY <3>3, <5>1, <1>5, <1>6
      <4>2. \A k \in 1..Len(newS.values) : newS.values[k] = ps.values[k]
        <5> SUFFICES ASSUME NEW k \in 1..Len(newS.values) PROVE newS.values[k] = ps.values[k]  OBVIOUS
        <5>1. CASE k <= Len(s.values)
          <6>0. k \in 1..(Len(s.values) + 1)  BY <3>3
          <6>1. Len(s.values) > 0  BY <5>1, <6>0, <1>6, ArB
          <6>2. Ext(s, ps) /\ k \in 1..Len(s.values)  BY <6>1, <1>7, <5>1, <1>6 DEF Ne
          <6> QED BY <6>2, <3>3, <5>1 DEF Ext
        <5>2. CASE ~(k <= Len(s.values))
          <6>1. k = e.seq
            <7>1. k \in 1..(Len(s.values) + 1)  BY <3>3
            <7>0. k \in Nat  BY <7>1, ArC
            <7>2. k = Len(s.values) + 1  BY <7>0, <7>1, <5>2, <1>6, ArB
            <7>3. Len(s.values) + 1 = e.seq  BY <2>1, <1>6, <1>5, ArA
            <7> QED BY <7>2, <7>3
          <6> QED BY <6>1, <3>3, <2>1, <1>5, <1>6
        <5> QED BY <5>1, <5>2
      <4> QED BY <4>1, <4>2, <3>2, <1>5 DEF Ext
    <3>5a. Len(s.values) + 1 > 0  BY <1>6, <1>5, ArA
    <3>5. Len(newS.values) > 0  BY <3>3, <3>5a
    <3>6. [stageLog[i] EXCEPT ![u] = newS] \in [Nat -> SetS] /\ View([stageLog[i] EXCEPT ![u] = newS]) = View(stageLog[i]) \cup {RecOf([stageLog[i] EXCEPT ![u] = newS], u, Len(newS.values))}
      BY <3>3, <1>4, ViewAppendRow
    <3>7. RecOf([stageLog[i] EXCEPT ![u] = newS], u, Len(newS.values)) = e
      <4>1. [stageLog[i] EXCEPT ![u] = newS][u] = newS  BY <1>4
      <4>2. Len(newS.values) = e.seq /\ newS.values[e.seq] = e.value
        <5>1. Len(s.values) + 1 = e.seq  BY <2>1, <1>6, <1>5, ArA
        <5> QED BY <3>3, <5>1
      <4>3. e = [term |-> u, seq |-> e.seq, baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, value |-> e.value]  BY <1>5
      <4> QED BY <4>1, <4>2, <4>3, <3>2 DEF RecOf
    <3> QED BY <3>3, <3>4, <3>5, <3>6, <3>7
  <2>2. CASE ~(Len(s.values) = e.seq - 1)
    <3>1. newS = s /\ Len(s.values) >= e.seq  BY <2>2, <1>13, <1>5, <1>6, ArA
    <3>2. Len(s.values) > 0  BY <3>1, <1>5, <1>6, <1>13, <2>2, ArA
    <3>3. Ext(s, ps)  BY <3>2, <1>7 DEF Ne
    <3>4. e.seq \in 1..Len(s.values)  BY <3>1, <1>5, <1>6, <1>13, <2>2, ArA
    <3>5. s.values[e.seq] = ps.values[e.seq] /\ s.baseIndex = ps.baseIndex /\ s.baseTerm = ps.baseTerm
      BY <3>3, <3>4, <1>4, ExtAt
    <3>6. e = RecOf(stageLog[i], u, e.seq)  BY <3>5, <1>5 DEF RecOf
    <3>7a. RecOf(stageLog[i], u, e.seq) \in View(stageLog[i])  BY <3>4, <1>4, ViewRec DEF s, u
    <3>7. e \in View(stageLog[i])  BY <3>6, <3>7a
    <3>8. [stageLog[i] EXCEPT ![u] = s] = stageLog[i]  BY <1>4
    <3>9. View(stageLog[i]) \cup {e} = View(stageLog[i])  BY <3>7
    <3> QED BY <3>1, <3>2, <3>3, <3>8, <3>9, <1>4, ExtRefl
  <2> QED BY <2>1, <2>2
<1> QED BY <1>4, <1>5, <1>6, <1>8, <1>12, <1>13 DEF ASEPred
=============================================================================
