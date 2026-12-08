------------------------------ MODULE SLSim3 ------------------------------
(***************************************************************************)
(* The mapping of each handler of Receive.                        *)
(***************************************************************************)
EXTENDS SLSim2

LEMMA FmProps ==
  ASSUME NEW m
  PROVE  /\ Fm(m).mtype = m.mtype /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mterm = m.mterm
         /\ (m.mtype # RequestVoteResponse => Fm(m) = m)
BY DEF Fm

LEMMA ReplySimNS ==
  ASSUME BagOK(messages), NEW q \in DOMAIN messages, NEW r, Reply(r, q),
         r.mtype # RequestVoteResponse, r.mtype # RequestLeadershipRequest
  PROVE  MB' = O!WithoutMessage(Fm(q), O!WithMessage(r, MB))
<1>1. GM(q)  BY DEF BagOK
<1>2. GM(r)  BY EXmOther DEF GM
<1>3. Fm(r) = r  BY DEF Fm
<1>4. messages' = WithoutMessage(q, WithMessage(r, messages))  BY DEF Reply
<1> QED BY <1>1, <1>2, <1>3, <1>4, MapReply, OpEq DEF MB


LEMMA SimUpdateTerm ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, UpdateTerm(i, j, m)
  PROVE  O!UpdateTerm(i, j, Fm(m))
<1>1. UNCHANGED <<messages, stageLog, voterStageLog>>  BY DEF UpdateTerm, candidateVars, stageVars
<1>2. SE' = SE /\ VSE' = VSE /\ MB' = MB  BY <1>1, SEUnch, VSEUnch, MBUnch
<1> QED BY <1>2, FmProps DEF O!UpdateTerm, UpdateTerm, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimDropStale ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, DropStaleResponse(i, j, m)
  PROVE  O!DropStaleResponse(i, j, Fm(m))
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. MB' = WithoutMessage(Fm(m), MB)  BY <1>0, DiscardSim DEF DropStaleResponse
<1>2. UNCHANGED <<stageLog, voterStageLog>>  BY DEF DropStaleResponse, candidateVars, stageVars
<1>3. SE' = SE /\ VSE' = VSE  BY <1>2, SEUnch, VSEUnch
<1> QED BY <1>1, <1>3, FmProps, OpEq DEF O!DropStaleResponse, DropStaleResponse, O!Discard, Discard, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimHRLResp ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype # RequestVoteResponse,
         HandleRequestLeadershipResponse(i, j, m)
  PROVE  O!HandleRequestLeadershipResponse(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>f. Fm(m) = m  BY FmProps
<1>1. MB' = WithoutMessage(m, MB)  BY <1>0, <1>f, DiscardSim DEF HandleRequestLeadershipResponse
<1>2. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleRequestLeadershipResponse, stageVars
<1>3. SE' = SE /\ VSE' = VSE  BY <1>2, SEUnch, VSEUnch
<1> QED BY <1>1, <1>3, OpEq DEF O!HandleRequestLeadershipResponse, HandleRequestLeadershipResponse, O!Discard, Discard, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimHAEResp ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype # RequestVoteResponse,
         HandleAppendEntriesResponse(i, j, m)
  PROVE  O!HandleAppendEntriesResponse(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>f. Fm(m) = m  BY FmProps
<1>1. MB' = WithoutMessage(m, MB)  BY <1>0, <1>f, DiscardSim DEF HandleAppendEntriesResponse
<1>2. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleAppendEntriesResponse, candidateVars, stageVars
<1>3. SE' = SE /\ VSE' = VSE  BY <1>2, SEUnch, VSEUnch
<1> QED BY <1>1, <1>3, OpEq DEF O!HandleAppendEntriesResponse, HandleAppendEntriesResponse, O!Discard, Discard, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimHASEResp ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype # RequestVoteResponse,
         HandleAppendStageEntriesResponse(i, j, m)
  PROVE  O!HandleAppendStageEntriesResponse(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>f. Fm(m) = m  BY FmProps
<1>1. MB' = WithoutMessage(m, MB)  BY <1>0, <1>f, DiscardSim DEF HandleAppendStageEntriesResponse
<1>2. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleAppendStageEntriesResponse, candidateVars, stageVars
<1>3. SE' = SE /\ VSE' = VSE  BY <1>2, SEUnch, VSEUnch
<1> QED BY <1>1, <1>3, OpEq DEF O!HandleAppendStageEntriesResponse, HandleAppendStageEntriesResponse, O!Discard, Discard, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimHAEReq ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(i, j, m)
  PROVE  O!HandleAppendEntriesRequest(i, j, m)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. Fm(m) = m  BY FmProps, MsgDistinct
<1>2. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleAppendEntriesRequest, candidateVars, stageVars
<1>3. SE' = SE /\ VSE' = VSE  BY <1>2, SEUnch, VSEUnch
<1>4. \A r : Reply(r, m) /\ r.mtype = AppendEntriesResponse => MB' = O!WithoutMessage(m, O!WithMessage(r, MB))
  <2> SUFFICES ASSUME NEW r, Reply(r, m), r.mtype = AppendEntriesResponse PROVE MB' = O!WithoutMessage(m, O!WithMessage(r, MB))  OBVIOUS
  <2> QED BY <1>0, <1>1, ReplySimNS, MsgDistinct
<1>5. messages' = messages => MB' = MB  BY MBUnch
<1> QED BY <1>3, <1>4, <1>5, OpEq DEF O!HandleAppendEntriesRequest, HandleAppendEntriesRequest, O!Reply, Reply, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars
=============================================================================
