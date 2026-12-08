------------------------------ MODULE SLSim5 ------------------------------
(***************************************************************************)
(* The mapping of Receive, DuplicateMessage, DropMessage, and then the whole of Next. *)
(***************************************************************************)
EXTENDS SLSim4b

LEMMA SimDuplicate ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, DuplicateMessage(m)
  PROVE  /\ Fm(m) \in DOMAIN MB
         /\ O!DuplicateMessage(Fm(m))
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. GM(m)  BY <1>0 DEF BagOK
<1>2. Fm(m) \in DOMAIN MapBag(messages)  BY <1>0, MBVal
<1>3. messages' = WithMessage(m, messages)  BY DEF DuplicateMessage, Send
<1>4. MB' = WithMessage(Fm(m), MB)  BY <1>0, <1>1, <1>3, MapWith DEF MB
<1>5. UNCHANGED <<stageLog, voterStageLog>>  BY DEF DuplicateMessage, candidateVars, stageVars
<1>6. SE' = SE /\ VSE' = VSE  BY <1>5, SEUnch, VSEUnch
<1> QED BY <1>2, <1>4, <1>6, OpEq DEF MB, O!DuplicateMessage, DuplicateMessage, O!Send, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimDrop ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, DropMessage(m)
  PROVE  /\ Fm(m) \in DOMAIN MB
         /\ O!DropMessage(Fm(m))
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. Fm(m) \in DOMAIN MapBag(messages)  BY <1>0, MBVal
<1>2. MB' = WithoutMessage(Fm(m), MB)  BY <1>0, DiscardSim DEF DropMessage
<1>3. UNCHANGED <<stageLog, voterStageLog>>  BY DEF DropMessage, candidateVars, stageVars
<1>4. SE' = SE /\ VSE' = VSE  BY <1>3, SEUnch, VSEUnch
<1> QED BY <1>1, <1>2, <1>4, OpEq DEF MB, O!DropMessage, DropMessage, O!Discard, Discard, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA RecBase ==
  ASSUME NEW m \in DOMAIN messages, TypeOK
  PROVE  /\ m.mdest \in Server /\ m.msource \in Server
         /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
BY FmProps DEF TypeOK, MsgOK

LEMMA RC_UT ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, UpdateTerm(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource  BY RecBase
<1>2. O!UpdateTerm(m.mdest, m.msource, Fm(m))  BY <1>1, SimUpdateTerm
<1> QED BY <1>1, <1>2 DEF O!Receive

LEMMA RC_DS ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, DropStaleResponse(m.mdest, m.msource, m),
         m.mtype \in {RequestVoteResponse, RequestLeadershipResponse, AppendEntriesResponse, AppendStageEntriesResponse}
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. O!DropStaleResponse(m.mdest, m.msource, Fm(m))  BY <1>1, SimDropStale
<1> QED BY <1>1, <1>2 DEF O!Receive

LEMMA RC_RVReq ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = RequestVoteRequest,
         HandleRequestVoteRequest(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. Fm(m) = m  BY MsgDistinct, FmProps
<1>3. O!HandleRequestVoteRequest(m.mdest, m.msource, m)  BY <1>1, SimHRVReq
<1> QED BY <1>1, <1>2, <1>3 DEF O!Receive

LEMMA RC_RVResp ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = RequestVoteResponse,
         HandleRequestVoteResponse(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. O!HandleRequestVoteResponse(m.mdest, m.msource, Fm(m))  BY <1>1, SimHRVResp
<1> QED BY <1>1, <1>2 DEF O!Receive

LEMMA RC_RLReq ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = RequestLeadershipRequest,
         HandleRequestLeadershipRequest(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. Fm(m) = m  BY MsgDistinct, FmProps
<1>3. O!HandleRequestLeadershipRequest(m.mdest, m.msource, m)  BY <1>1, SimHRLReq
<1> QED BY <1>1, <1>2, <1>3 DEF O!Receive

LEMMA RC_RLResp ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = RequestLeadershipResponse,
         HandleRequestLeadershipResponse(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. Fm(m) = m  BY MsgDistinct, FmProps
<1>3. O!HandleRequestLeadershipResponse(m.mdest, m.msource, m)  BY <1>1, <1>2, SimHRLResp, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3 DEF O!Receive

LEMMA RC_AEReq ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
         HandleAppendEntriesRequest(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. Fm(m) = m  BY MsgDistinct, FmProps
<1>3. O!HandleAppendEntriesRequest(m.mdest, m.msource, m)  BY <1>1, SimHAEReq
<1> QED BY <1>1, <1>2, <1>3 DEF O!Receive

LEMMA RC_AEResp ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = AppendEntriesResponse,
         HandleAppendEntriesResponse(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. Fm(m) = m  BY MsgDistinct, FmProps
<1>3. O!HandleAppendEntriesResponse(m.mdest, m.msource, m)  BY <1>1, <1>2, SimHAEResp, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3 DEF O!Receive

LEMMA RC_ASEReq ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = AppendStageEntriesRequest,
         HandleAppendStageEntriesRequest(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. Fm(m) = m  BY MsgDistinct, FmProps
<1>3. O!HandleAppendStageEntriesRequest(m.mdest, m.msource, m)  BY <1>1, SimHASEReq
<1> QED BY <1>1, <1>2, <1>3 DEF O!Receive

LEMMA RC_ASEResp ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, m.mtype = AppendStageEntriesResponse,
         HandleAppendStageEntriesResponse(m.mdest, m.msource, m)
  PROVE  O!Receive(Fm(m))
<1>1. m.mdest \in Server /\ m.msource \in Server /\ Fm(m).mdest = m.mdest /\ Fm(m).msource = m.msource /\ Fm(m).mtype = m.mtype
  BY RecBase
<1>2. Fm(m) = m  BY MsgDistinct, FmProps
<1>3. O!HandleAppendStageEntriesResponse(m.mdest, m.msource, m)  BY <1>1, <1>2, SimHASEResp, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3 DEF O!Receive

LEMMA SimReceive ==
  ASSUME TypeOK, ITN, EX, NEW m \in DOMAIN messages, Receive(m)
  PROVE  /\ Fm(m) \in DOMAIN MB
         /\ O!Receive(Fm(m))
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>1. Fm(m) \in DOMAIN MapBag(messages)  BY <1>0, MBVal
<1>2. O!Receive(Fm(m))
  <2>1. \/ UpdateTerm(m.mdest, m.msource, m)
        \/ m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
        \/ m.mtype = RequestVoteResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestVoteResponse(m.mdest, m.msource, m))
        \/ m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m)
        \/ m.mtype = RequestLeadershipResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestLeadershipResponse(m.mdest, m.msource, m))
        \/ m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
        \/ m.mtype = AppendEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendEntriesResponse(m.mdest, m.msource, m))
        \/ m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m)
        \/ m.mtype = AppendStageEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendStageEntriesResponse(m.mdest, m.msource, m))
    BY DEF Receive
  <2>2. CASE UpdateTerm(m.mdest, m.msource, m)  BY <2>2, RC_UT
  <2>3. CASE m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m)  BY <2>3, RC_RVReq
  <2>4. CASE m.mtype = RequestVoteResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestVoteResponse(m.mdest, m.msource, m))
    <3>1. CASE DropStaleResponse(m.mdest, m.msource, m)  BY <3>1, <2>4, RC_DS
    <3>2. CASE HandleRequestVoteResponse(m.mdest, m.msource, m)  BY <3>2, <2>4, RC_RVResp
    <3> QED BY <2>4, <3>1, <3>2
  <2>5. CASE m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m)  BY <2>5, RC_RLReq
  <2>6. CASE m.mtype = RequestLeadershipResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestLeadershipResponse(m.mdest, m.msource, m))
    <3>1. CASE DropStaleResponse(m.mdest, m.msource, m)  BY <3>1, <2>6, RC_DS
    <3>2. CASE HandleRequestLeadershipResponse(m.mdest, m.msource, m)  BY <3>2, <2>6, RC_RLResp
    <3> QED BY <2>6, <3>1, <3>2
  <2>7. CASE m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)  BY <2>7, RC_AEReq
  <2>8. CASE m.mtype = AppendEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendEntriesResponse(m.mdest, m.msource, m))
    <3>1. CASE DropStaleResponse(m.mdest, m.msource, m)  BY <3>1, <2>8, RC_DS
    <3>2. CASE HandleAppendEntriesResponse(m.mdest, m.msource, m)  BY <3>2, <2>8, RC_AEResp
    <3> QED BY <2>8, <3>1, <3>2
  <2>9. CASE m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m)  BY <2>9, RC_ASEReq
  <2>10. CASE m.mtype = AppendStageEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendStageEntriesResponse(m.mdest, m.msource, m))
    <3>1. CASE DropStaleResponse(m.mdest, m.msource, m)  BY <3>1, <2>10, RC_DS
    <3>2. CASE HandleAppendStageEntriesResponse(m.mdest, m.msource, m)  BY <3>2, <2>10, RC_ASEResp
    <3> QED BY <2>10, <3>1, <3>2
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10
<1> QED BY <1>1, <1>2 DEF MB

LEMMA SimNext ==
  ASSUME TypeOK, ITN, EX, Next
  PROVE  O!Next
<1>1. \/ \E i \in Server : Restart(i)
      \/ \E i \in Server : Timeout(i)
      \/ \E i, j \in Server : RequestVote(i, j)
      \/ \E i, j \in Server : RequestLeadership(i, j)
      \/ \E i \in Server : BecomeLeader(i)
      \/ \E i \in Server, v \in Value : ClientRequest(i, v)
      \/ \E i, j \in Server : AppendStageEntries(i, j)
      \/ \E i \in Server : AdvanceCommitIndex(i)
      \/ \E i, j \in Server : AppendEntries(i, j)
      \/ \E m \in DOMAIN messages : Receive(m)
      \/ \E m \in DOMAIN messages : DuplicateMessage(m)
      \/ \E m \in DOMAIN messages : DropMessage(m)
  BY DEF Next
<1>2. allLogs' = allLogs \cup {log[i] : i \in Server}  BY DEF Next
<1>3. \/ \E i \in Server : O!Restart(i)
      \/ \E i \in Server : O!Timeout(i)
      \/ \E i, j \in Server : O!RequestVote(i, j)
      \/ \E i, j \in Server : O!RequestLeadership(i, j)
      \/ \E i \in Server : O!BecomeLeader(i)
      \/ \E i \in Server, v \in Value : O!ClientRequest(i, v)
      \/ \E i, j \in Server : O!AppendStageEntries(i, j)
      \/ \E i \in Server : O!AdvanceCommitIndex(i)
      \/ \E i, j \in Server : O!AppendEntries(i, j)
      \/ \E m \in DOMAIN MB : O!Receive(m)
      \/ \E m \in DOMAIN MB : O!DuplicateMessage(m)
      \/ \E m \in DOMAIN MB : O!DropMessage(m)
  <2>1. CASE \E i \in Server : Restart(i)  BY <2>1, SimRestart
  <2>2. CASE \E i \in Server : Timeout(i)  BY <2>2, SimTimeout
  <2>3. CASE \E i, j \in Server : RequestVote(i, j)  BY <2>3, SimRequestVote
  <2>4. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <2>4, SimRequestLeadership
  <2>5. CASE \E i \in Server : BecomeLeader(i)  BY <2>5, SimBecomeLeader
  <2>6. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <2>6, SimClientRequest
  <2>7. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <2>7, SimAppendStageEntries
  <2>8. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <2>8, SimAdvanceCommitIndex
  <2>9. CASE \E i, j \in Server : AppendEntries(i, j)  BY <2>9, SimAppendEntries
  <2>10. CASE \E m \in DOMAIN messages : Receive(m)
    <3>1. PICK m \in DOMAIN messages : Receive(m)  BY <2>10
    <3>2. Fm(m) \in DOMAIN MB /\ O!Receive(Fm(m))  BY <3>1, SimReceive
    <3> QED BY <3>2
  <2>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
    <3>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <2>11
    <3>2. Fm(m) \in DOMAIN MB /\ O!DuplicateMessage(Fm(m))  BY <3>1, SimDuplicate
    <3> QED BY <3>2
  <2>12. CASE \E m \in DOMAIN messages : DropMessage(m)
    <3>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <2>12
    <3>2. Fm(m) \in DOMAIN MB /\ O!DropMessage(Fm(m))  BY <3>1, SimDrop
    <3> QED BY <3>2
  <2> QED BY <1>1, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12
<1> QED BY <1>2, <1>3 DEF O!Next
=============================================================================
