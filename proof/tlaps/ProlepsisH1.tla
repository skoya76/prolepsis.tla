------------------------------ MODULE ProlepsisH1 ------------------------------
(***************************************************************************)
(* Lemma H part 1: classification of commitIndex / matchIndex /           *)
(* stageMatchSeq changes, typing + evidence invariants (HP).              *)
(***************************************************************************)
EXTENDS ProlepsisC6

HCases == (UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>) \/ (\E i \in Server : Restart(i)) \/ (\E i \in Server : Timeout(i)) \/ (\E i \in Server : BecomeLeader(i)) \/ (\E i \in Server : AdvanceCommitIndex(i))
  \/ (\E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesRequest /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesRequest(i, j, m))
  \/ (\E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesResponse(i, j, m))
  \/ (\E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendStageEntriesResponse(i, j, m))

THEOREM HCls == TypeOK /\ IT /\ PNext => HCases
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE HCases  OBVIOUS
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
  BY DEF PNext, Next
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2 DEF HCases
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3 DEF HCases
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF HCases, RequestVote, leaderVars, logVars, stageVars
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF HCases, RequestLeadership, leaderVars, logVars, stageVars
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6 DEF HCases
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2> QED BY <2>1 DEF HCases, ClientRequest, leaderVars, logVars, stageVars
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF HCases, AppendStageEntries, leaderVars, logVars, stageVars
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9 DEF HCases
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF HCases, AppendEntries, leaderVars, logVars, stageVars
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF HCases, DuplicateMessage, leaderVars, logVars, stageVars
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF HCases, DropMessage, leaderVars, logVars, stageVars
<1>13. CASE \E m \in DOMAIN messages : Receive(m)
  <2>1. PICK m \in DOMAIN messages : Receive(m)  BY <1>13
  <2>2. m.mdest \in Server /\ m.msource \in Server  BY <2>1 DEF TypeOK, MsgOK
  <2>3. Receive(m) <=> (
          \/ UpdateTerm(m.mdest, m.msource, m)
          \/ m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
          \/ m.mtype = RequestVoteResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestVoteResponse(m.mdest, m.msource, m))
          \/ m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m)
          \/ m.mtype = RequestLeadershipResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestLeadershipResponse(m.mdest, m.msource, m))
          \/ m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
          \/ m.mtype = AppendEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendEntriesResponse(m.mdest, m.msource, m))
          \/ m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m)
          \/ m.mtype = AppendStageEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendStageEntriesResponse(m.mdest, m.msource, m)))
    BY DEF Receive
  <2>4. UpdateTerm(m.mdest, m.msource, m) => UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY DEF UpdateTerm, leaderVars, logVars, stageVars
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY DEF HandleRequestVoteRequest, leaderVars, logVars, stageVars
  <2>6. HandleRequestVoteResponse(m.mdest, m.msource, m) => UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY DEF HandleRequestVoteResponse, leaderVars, logVars, stageVars
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY DEF DropStaleResponse, leaderVars, logVars, stageVars
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY DEF HandleRequestLeadershipRequest, leaderVars, logVars, stageVars
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY DEF HandleRequestLeadershipResponse, leaderVars, logVars, stageVars
  <2>10. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => UNCHANGED <<commitIndex, matchIndex, stageMatchSeq>>  BY DEF HandleAppendStageEntriesRequest, leaderVars, logVars, stageVars
  <2>11. m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) => HCases
    BY <2>1, <2>2 DEF HCases
  <2>12. m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(m.mdest, m.msource, m) => HCases
    BY <2>1, <2>2 DEF HCases
  <2>13. m.mtype = AppendStageEntriesResponse /\ HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => HCases
    BY <2>1, <2>2 DEF HCases
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13 DEF HCases
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

AEC5(m) == \E i \in Server, j \in Server :
     /\ state[i] = Leader /\ m.msource = i /\ m.mterm = currentTerm[i] /\ m.mlog = log[i]
     /\ m.mprevLogIndex = nextIndex[i][j] - 1
     /\ m.mcommitIndex = Min({commitIndex[i], Min({Len(log[i]), nextIndex[i][j]})})
     /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
     /\ m.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0
NewAE5 == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ m.mtype # AppendEntriesRequest \/ AEC5(m)

LEMMA NDPres ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : m.mtype # AppendEntriesRequest
  PROVE  NewAE5
BY DEF NewAE5

LEMMA NDRestart == ASSUME NEW i \in Server, Restart(i) PROVE NewAE5
BY NDPres DEF Restart

LEMMA NDTimeout == ASSUME NEW i \in Server, Timeout(i) PROVE NewAE5
BY NDPres DEF Timeout

LEMMA NDRequestVote == ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j) PROVE NewAE5
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest  BY DEF RequestVote
<1> QED BY <1>1, SendDomain, NDPres, MsgDistinct

LEMMA NDRequestLeadership == ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j) PROVE NewAE5
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest  BY DEF RequestLeadership
<1> QED BY <1>1, SendDomain, NDPres, MsgDistinct

LEMMA NDAppendStageEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j) PROVE NewAE5
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest  BY DEF AppendStageEntries
<1> QED BY <1>1, SendDomain, NDPres, MsgDistinct

LEMMA NDAppendEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j) PROVE NewAE5
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ AEC5(m)
  <2>1. PICK mm : Send(mm) /\ mm.mtype = AppendEntriesRequest /\ mm.mlog = log[i]
         /\ mm.mterm = currentTerm[i] /\ mm.msource = i /\ state[i] = Leader
         /\ mm.mprevLogIndex = nextIndex[i][j] - 1
         /\ mm.mcommitIndex = Min({commitIndex[i], Min({Len(log[i]), nextIndex[i][j]})})
         /\ mm.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
         /\ mm.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0
    BY DEF AppendEntries
  <2>2. AEC5(mm)  BY <2>1 DEF AEC5
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, SendDomain DEF NewAE5

LEMMA NDAdvance == ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE NewAE5
BY NDPres DEF AdvanceCommitIndex

LEMMA NDBecomeLeader == ASSUME NEW i \in Server, BecomeLeader(i) PROVE NewAE5
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, NDPres DEF StartLeadership
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, NDPres DEF StartLeadership
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA NDClientRequest == ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE NewAE5
BY NDPres DEF ClientRequest

LEMMA NDDuplicate == ASSUME NEW m \in DOMAIN messages, DuplicateMessage(m) PROVE NewAE5
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1> QED BY <1>1 DEF NewAE5

LEMMA NDDrop == ASSUME NEW m \in DOMAIN messages, DropMessage(m) PROVE NewAE5
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, NDPres

LEMMA NDDropStale == ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m) PROVE NewAE5
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, NDPres

LEMMA NDUpdateTerm == ASSUME NEW i, NEW j, NEW m, UpdateTerm(i, j, m) PROVE NewAE5
BY NDPres DEF UpdateTerm

LEMMA NDHandleRVReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m) PROVE NewAE5
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse  BY DEF HandleRequestVoteRequest
<1> QED BY <1>1, ReplyDomain, NDPres, MsgDistinct

LEMMA NDHandleRVResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m) PROVE NewAE5
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1> QED BY <1>1, NDPres

LEMMA NDHandleRLReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m) PROVE NewAE5
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
<1> QED BY <1>1, ReplyDomain, NDPres, MsgDistinct

LEMMA NDHandleRLResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m) PROVE NewAE5
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, NDPres

LEMMA NDHandleAEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m) PROVE NewAE5
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, NDPres

LEMMA NDHandleASEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m) PROVE NewAE5
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, NDPres

LEMMA NDHandleASEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m) PROVE NewAE5
<1>1. \/ Discard(m) \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  BY DEF HandleAppendStageEntriesRequest
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, NDPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NDPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3

LEMMA NDHandleAEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m) PROVE NewAE5
<1>1. \/ UNCHANGED messages
      \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2> DEFINE r1 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                    mmatchIndex |-> 0, msource |-> i, mdest |-> j]
  <2> DEFINE r2 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
  <2>1. \/ Reply(r1, m) \/ Reply(r2, m) \/ UNCHANGED messages
    BY DEF HandleAppendEntriesRequest
  <2> QED BY <2>1 DEF r1, r2
<1>2. CASE UNCHANGED messages  BY <1>2, NDPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NDPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3


THEOREM NewAE5Thm == TypeOK /\ IT /\ PNext => NewAE5
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE NewAE5  OBVIOUS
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
  BY DEF PNext, Next
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, NDRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, NDTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, NDRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, NDRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, NDBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, NDClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, NDAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, NDAdvance
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, NDAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, NDDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, NDDrop
<1>13. CASE \E m \in DOMAIN messages : Receive(m)
  <2>1. PICK m \in DOMAIN messages : Receive(m)  BY <1>13
  <2>2. m.mdest \in Server /\ m.msource \in Server  BY <2>1 DEF TypeOK, MsgOK
  <2>3. Receive(m) <=> (
          \/ UpdateTerm(m.mdest, m.msource, m)
          \/ m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m)
          \/ m.mtype = RequestVoteResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestVoteResponse(m.mdest, m.msource, m))
          \/ m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m)
          \/ m.mtype = RequestLeadershipResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleRequestLeadershipResponse(m.mdest, m.msource, m))
          \/ m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m)
          \/ m.mtype = AppendEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendEntriesResponse(m.mdest, m.msource, m))
          \/ m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m)
          \/ m.mtype = AppendStageEntriesResponse /\ (DropStaleResponse(m.mdest, m.msource, m) \/ HandleAppendStageEntriesResponse(m.mdest, m.msource, m)))
    BY DEF Receive
  <2>5. UpdateTerm(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleRLResp
  <2>11. HandleAppendEntriesRequest(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleAEResp
  <2>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => NewAE5  BY <2>2, NDHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13





=============================================================================
