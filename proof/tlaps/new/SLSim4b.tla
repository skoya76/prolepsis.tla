------------------------------ MODULE SLSim4b ------------------------------
(***************************************************************************)
(* The handler of the AppendStageEntries request.                  *)
(***************************************************************************)
EXTENDS SLSim4

LEMMA SimHASEReq ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesRequest, m.msource = j, m.mdest = i,
         HandleAppendStageEntriesRequest(i, j, m)
  PROVE  O!HandleAppendStageEntriesRequest(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. Fm(m) = m  BY FmProps, MsgDistinct
<1>2. PFa  BY DEF ITN, PF
<1> DEFINE u == m.mterm
<1> DEFINE e == m.mentry
<1> DEFINE s == stageLog[i][u]
<1> DEFINE newS == IF Len(s.values) = e.seq - 1
                   THEN [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)]
                   ELSE s
<1>3. ASEPred(i, j, m)  BY ASEFacts
<1>3b. /\ u \in Nat /\ i # j /\ e.seq \in Nat /\ 1 <= e.seq
      /\ (e.seq = 1 \/ \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1)
            <=> Len(s.values) >= e.seq - 1
      /\ (O!IsLastLogReadyForNewStage(LastLog(log[i]), O!PastStageEntries(i, u))
            <=> IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u)))
      /\ (Len(s.values) >= e.seq - 1 =>
            /\ newS \in SetS /\ Ext(s, newS)
            /\ [stageLog[i] EXCEPT ![u] = newS] \in [Nat -> SetS]
            /\ View([stageLog[i] EXCEPT ![u] = newS]) = View(stageLog[i]) \cup {e}
            /\ Len(newS.values) > 0)
  BY <1>3 DEF ASEPred, u, e, s, newS
<1>3c. Len(s.values) >= e.seq - 1 => View([stageLog[i] EXCEPT ![u] = newS]) = View(stageLog[i]) \cup {e}
  BY <1>3 DEF ASEPred, u, e, s, newS
<1>3d. (e.seq = 1 \/ \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1) <=> Len(s.values) >= e.seq - 1
  BY <1>3 DEF ASEPred, u, e, s, newS
<1>3e. O!IsLastLogReadyForNewStage(LastLog(log[i]), O!PastStageEntries(i, u))
       <=> IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u))
  BY <1>3 DEF ASEPred, u, e, s, newS
<1>13. O!LastTerm(log[i]) = LastTerm(log[i])  BY OpEq
<1>16a. O!CanVoteForProleptor(i, j, u) <=> CanVoteForProleptor(i, j, u)  BY OpEq
<1>17. (/\ O!CanVoteForProleptor(i, j, u)
        /\ (e.seq = 1 \/ \E previous \in O!StageEntriesOfTerm(SE[i], u) : previous.seq = e.seq - 1)
        /\ Len(log[i]) = e.baseIndex
        /\ O!LastTerm(log[i]) = e.baseTerm
        /\ O!IsLastLogReadyForNewStage(LastLog(log[i]), O!PastStageEntries(i, u)))
       <=>
       (/\ CanVoteForProleptor(i, j, u)
        /\ Len(s.values) >= e.seq - 1
        /\ Len(log[i]) = e.baseIndex
        /\ LastTerm(log[i]) = e.baseTerm
        /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u)))
  BY <1>3d, <1>3e, <1>13, <1>16a, OpEq
<1>14. VSE' = VSE  BY VSEUnch DEF HandleAppendStageEntriesRequest, candidateVars
<1>15. CASE ~(/\ CanVoteForProleptor(i, j, u)
              /\ Len(s.values) >= e.seq - 1
              /\ Len(log[i]) = e.baseIndex
              /\ LastTerm(log[i]) = e.baseTerm
              /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u)))
  <2>1. Discard(m) /\ UNCHANGED <<votedFor, stageLog>>  BY <1>15 DEF HandleAppendStageEntriesRequest
  <2>2. MB' = O!WithoutMessage(m, MB)  BY <1>0, <1>1, <2>1, DiscardSim, OpEq
  <2>3. SE' = SE  BY <2>1, SEUnch
  <2> QED BY <1>3b, <1>13, <1>14, <1>17, <2>2, <2>3, <1>15, OpEq DEF O!HandleAppendStageEntriesRequest, HandleAppendStageEntriesRequest, O!Discard, Discard, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars
<1>16. CASE /\ CanVoteForProleptor(i, j, u)
            /\ Len(s.values) >= e.seq - 1
            /\ Len(log[i]) = e.baseIndex
            /\ LastTerm(log[i]) = e.baseTerm
            /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, u))
  <2> DEFINE lit == [mtype |-> AppendStageEntriesResponse, mterm |-> currentTerm[i], mmatchSeq |-> e.seq, msource |-> i, mdest |-> j]
  <2>1. Reply(lit, m) /\ stageLog' = [stageLog EXCEPT ![i][u] = newS]  BY <1>16 DEF HandleAppendStageEntriesRequest
  <2>2. MB' = O!WithoutMessage(m, O!WithMessage(lit, MB))
    <3>1. lit.mtype # RequestVoteResponse /\ lit.mtype # RequestLeadershipRequest  BY MsgDistinct
    <3> QED BY <1>0, <1>1, <2>1, <3>1, ReplySimNS
  <2>3. \A k \in Server : stageLog'[k] = IF k = i THEN [stageLog[i] EXCEPT ![u] = newS] ELSE stageLog[k]
    BY <2>1, <1>2 DEF PFa
  <2>4. SE' = [SE EXCEPT ![i] = SE[i] \cup {e}]
    <3>0. Len(s.values) >= e.seq - 1 /\ i \in Server  BY <1>16
    <3>0a. View([stageLog[i] EXCEPT ![u] = newS]) = View(stageLog[i]) \cup {e}  BY <3>0, <1>3c
    <3>1. \A k \in Server : SE'[k] = IF k = i THEN View(stageLog[i]) \cup {e} ELSE SE[k]
      BY <3>0a, <2>3 DEF SE
    <3> QED BY <3>1 DEF SE
  <2> QED BY <1>3b, <1>13, <1>14, <1>17, <2>1, <2>2, <2>4, <1>16, OpEq DEF O!HandleAppendStageEntriesRequest, HandleAppendStageEntriesRequest, O!Reply, Reply, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars
<1> QED BY <1>15, <1>16
=============================================================================
