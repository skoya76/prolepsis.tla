------------------------------ MODULE ProlepsisC2 ------------------------------
(***************************************************************************)
(* Commit part, step 2: provenance of the messages that matter for         *)
(* commit: RequestVote / RequestLeadership requests, vote grants,          *)
(* successful AppendEntries responses, AppendStageEntries responses.       *)
(***************************************************************************)
EXTENDS ProlepsisC1

LogOkRV(req, i) == \/ req.mlastLogTerm > LastTerm(log[i])
                   \/ req.mlastLogTerm = LastTerm(log[i]) /\ req.mlastLogIndex >= Len(log[i])
LogOkRL(req, i) == \/ req.mlastLog.term > LastTerm(log[i])
                   \/ req.mlastLog.term = LastTerm(log[i]) /\ req.mlastLog.index >= Len(log[i])

Sh(m) ==
  /\ m.mtype = RequestVoteRequest =>
       \E i \in Server : m.msource = i /\ state[i] = Candidate /\ m.mterm = currentTerm[i]
                         /\ m.mlastLogTerm = LastTerm(log[i]) /\ m.mlastLogIndex = Len(log[i])
  /\ m.mtype = RequestLeadershipRequest =>
       \E i \in Server : m.msource = i /\ state[i] = Proleptor /\ m.mterm = currentTerm[i]
                         /\ m.mlastLog = LastLog(log[i])
  /\ (m.mtype \in {RequestVoteResponse, RequestLeadershipResponse} /\ m.mvoteGranted) =>
       \E i \in Server : \E req \in DOMAIN messages :
          /\ m.msource = i /\ m.mdest = req.msource /\ m.mterm = currentTerm[i]
          /\ req.mterm = currentTerm[i] /\ req.mdest = i /\ votedFor[i] \in {Nil, req.msource}
          /\ (m.mtype = RequestVoteResponse =>
                /\ req.mtype = RequestVoteRequest /\ m.mlog = log[i]
                /\ m.mstageEntries = PastStageEntries(i, req.mterm) /\ LogOkRV(req, i))
          /\ (m.mtype = RequestLeadershipResponse =>
                /\ req.mtype = RequestLeadershipRequest /\ ProleptorOf(req.mterm) = req.msource
                /\ LogOkRL(req, i)
                /\ IsLastLogReadyForNewStage(req.mlastLog, PastStageEntries(i, req.mterm)))
  /\ (m.mtype = AppendEntriesResponse /\ m.msuccess) =>
       \E i \in Server : \E req \in DOMAIN messages :
          /\ req.mtype = AppendEntriesRequest /\ m.msource = i /\ m.mdest = req.msource
          /\ m.mterm = currentTerm[i] /\ req.mterm = currentTerm[i] /\ state[i] = Follower
          /\ AELogOk(i, req) /\ m.mmatchIndex = req.mprevLogIndex + Len(req.mentries)
          /\ (req.mentries # << >> =>
                /\ Len(log[i]) >= req.mprevLogIndex + 1
                /\ log[i][req.mprevLogIndex + 1].term = req.mentries[1].term)
  /\ m.mtype = AppendStageEntriesResponse =>
       \E i \in Server : \E req \in DOMAIN messages :
          /\ req.mtype = AppendStageEntriesRequest /\ m.msource = i /\ m.mdest = req.msource
          /\ m.mterm = currentTerm[i] /\ m.mmatchSeq = req.mentry.seq
          /\ ASEAcc(i, req.msource, req) /\ req.mterm <= currentTerm[i]

NewSh == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ Sh(m)

LEMMA NSPres ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : Sh(m)
  PROVE  NewSh
BY DEF NewSh

LEMMA NSRestart == ASSUME NEW i \in Server, Restart(i) PROVE NewSh
BY NSPres DEF Restart

LEMMA NSTimeout == ASSUME NEW i \in Server, Timeout(i) PROVE NewSh
BY NSPres DEF Timeout

LEMMA NSAppendStageEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j) PROVE NewSh
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest  BY DEF AppendStageEntries
<1> QED BY <1>1, SendDomain, NSPres, MsgDistinct DEF Sh

LEMMA NSAdvance == ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE NewSh
BY NSPres DEF AdvanceCommitIndex

LEMMA NSBecomeLeader == ASSUME NEW i \in Server, BecomeLeader(i) PROVE NewSh
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, NSPres DEF StartLeadership
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, NSPres DEF StartLeadership
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA NSClientRequest == ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE NewSh
BY NSPres DEF ClientRequest

LEMMA NSDuplicate == ASSUME NEW m \in DOMAIN messages, DuplicateMessage(m) PROVE NewSh
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1> QED BY <1>1 DEF NewSh

LEMMA NSDrop == ASSUME NEW m \in DOMAIN messages, DropMessage(m) PROVE NewSh
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, NSPres

LEMMA NSDropStale == ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m) PROVE NewSh
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, NSPres

LEMMA NSUpdateTerm == ASSUME NEW i, NEW j, NEW m, UpdateTerm(i, j, m) PROVE NewSh
BY NSPres DEF UpdateTerm

LEMMA NSHandleRVResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m) PROVE NewSh
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1> QED BY <1>1, NSPres

LEMMA NSHandleRLResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m) PROVE NewSh
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, NSPres

LEMMA NSHandleAEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m) PROVE NewSh
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, NSPres

LEMMA NSHandleASEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m) PROVE NewSh
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, NSPres


LEMMA NSAppendEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j) PROVE NewSh
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest  BY DEF AppendEntries
<1> QED BY <1>1, SendDomain, NSPres, MsgDistinct DEF Sh

LEMMA NSRequestVote == ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j) PROVE NewSh
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest /\ m.msource = i /\ m.mterm = currentTerm[i]
              /\ m.mlastLogTerm = LastTerm(log[i]) /\ m.mlastLogIndex = Len(log[i])
  BY DEF RequestVote
<1>2. Sh(m)  BY <1>1, MsgDistinct DEF Sh, RequestVote
<1> QED BY <1>1, <1>2, SendDomain, NSPres

LEMMA NSRequestLeadership == ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j) PROVE NewSh
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest /\ m.msource = i /\ m.mterm = currentTerm[i]
              /\ m.mlastLog = LastLog(log[i])
  BY DEF RequestLeadership
<1>2. Sh(m)  BY <1>1, MsgDistinct DEF Sh, RequestLeadership
<1> QED BY <1>1, <1>2, SendDomain, NSPres

LEMMA NSHandleRVReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = RequestVoteRequest,
         m.mdest = i, m.msource = j, HandleRequestVoteRequest(i, j, m)
  PROVE  NewSh
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse /\ r.msource = i /\ r.mdest = j
       /\ r.mterm = currentTerm[i] /\ r.mlog = log[i] /\ r.mstageEntries = PastStageEntries(i, m.mterm)
       /\ (r.mvoteGranted => m.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j} /\ LogOkRV(m, i))
  BY DEF HandleRequestVoteRequest, LogOkRV
<1>2. Sh(r)
  <2> SUFFICES ASSUME r.mvoteGranted PROVE Sh(r)  BY <1>1, MsgDistinct DEF Sh
  <2>1. m.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j} /\ LogOkRV(m, i)  BY <1>1
  <2>2. r.mtype # RequestLeadershipResponse  BY <1>1, MsgTypeAssm
  <2> QED BY <1>1, <2>1, <2>2, MsgDistinct DEF Sh
<1> QED BY <1>1, <1>2, ReplyDomain, NSPres

LEMMA NSHandleRLReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = RequestLeadershipRequest,
         m.mdest = i, m.msource = j, HandleRequestLeadershipRequest(i, j, m)
  PROVE  NewSh
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse /\ r.msource = i /\ r.mdest = j
       /\ r.mterm = currentTerm[i]
       /\ (r.mvoteGranted => m.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j} /\ ProleptorOf(m.mterm) = j
              /\ LogOkRL(m, i) /\ IsLastLogReadyForNewStage(m.mlastLog, PastStageEntries(i, m.mterm)))
  BY DEF HandleRequestLeadershipRequest, CanVoteForProleptor, LogOkRL
<1>2. Sh(r)
  <2> SUFFICES ASSUME r.mvoteGranted PROVE Sh(r)  BY <1>1, MsgDistinct DEF Sh
  <2>1. r.mtype # RequestVoteResponse  BY <1>1, MsgTypeAssm
  <2> QED BY <1>1, <2>1, MsgDistinct DEF Sh
<1> QED BY <1>1, <1>2, ReplyDomain, NSPres

LEMMA NSHandleASEReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = AppendStageEntriesRequest,
         m.mdest = i, m.msource = j, HandleAppendStageEntriesRequest(i, j, m)
  PROVE  NewSh
<1>1. \/ Discard(m)
      \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i /\ r.mdest = j
             /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = m.mentry.seq /\ ASEAcc(i, j, m) /\ m.mterm <= currentTerm[i]
  BY DEF HandleAppendStageEntriesRequest, ASEAcc
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, NSPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i /\ r.mdest = j
             /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = m.mentry.seq /\ ASEAcc(i, j, m) /\ m.mterm <= currentTerm[i]
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i /\ r.mdest = j
             /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = m.mentry.seq /\ ASEAcc(i, j, m) /\ m.mterm <= currentTerm[i]  BY <1>3
  <2>2. Sh(r)  BY <2>1, MsgDistinct DEF Sh
  <2> QED BY <2>1, <2>2, ReplyDomain, NSPres
<1> QED BY <1>1, <1>2, <1>3

LEMMA NSHandleAEReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
         m.mdest = i, m.msource = j, HandleAppendEntriesRequest(i, j, m)
  PROVE  NewSh
<1> DEFINE r1 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                  mmatchIndex |-> 0, msource |-> i, mdest |-> j]
<1> DEFINE r2 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                  mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
<1>1. \/ Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                mmatchIndex |-> 0, msource |-> i, mdest |-> j], m)
      \/ /\ Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                   mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j], m)
         /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ AELogOk(i, m)
         /\ (m.mentries # << >> =>
               /\ Len(log[i]) >= m.mprevLogIndex + 1
               /\ log[i][m.mprevLogIndex + 1].term = m.mentries[1].term)
      \/ UNCHANGED messages
  BY DEF HandleAppendEntriesRequest, AELogOk
<1>2. CASE Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                  mmatchIndex |-> 0, msource |-> i, mdest |-> j], m)
  <2>1. PICK r : r = [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                      mmatchIndex |-> 0, msource |-> i, mdest |-> j]  OBVIOUS
  <2>2. Sh(r)  BY <2>1, MsgDistinct DEF Sh
  <2> QED BY <2>1, <2>2, <1>2, ReplyDomain, NSPres
<1>3. CASE /\ Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                     mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j], m)
           /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ AELogOk(i, m)
           /\ (m.mentries # << >> =>
                 /\ Len(log[i]) >= m.mprevLogIndex + 1
                 /\ log[i][m.mprevLogIndex + 1].term = m.mentries[1].term)
  <2>1. PICK r : r = [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                      mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]  OBVIOUS
  <2>2. Sh(r)  BY <2>1, <1>3, MsgDistinct DEF Sh
  <2> QED BY <2>1, <2>2, <1>3, ReplyDomain, NSPres
<1>4. CASE UNCHANGED messages  BY <1>4, NSPres
<1> QED BY <1>1, <1>2, <1>3, <1>4

THEOREM NewShThm == TypeOK /\ IT /\ PNext => NewSh
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE NewSh  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, NSRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, NSTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, NSRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, NSRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, NSBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, NSClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, NSAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, NSAdvance
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, NSAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, NSDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, NSDrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => NewSh  BY <2>2, NSUpdateTerm
  <2>6. m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m) => NewSh  BY <2>1, <2>2, NSHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => NewSh  BY <2>2, NSHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => NewSh  BY <2>2, NSDropStale
  <2>9. m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m) => NewSh  BY <2>1, <2>2, NSHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => NewSh  BY <2>2, NSHandleRLResp
  <2>11. m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) => NewSh  BY <2>1, <2>2, NSHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => NewSh  BY <2>2, NSHandleAEResp
  <2>13. m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => NewSh  BY <2>1, <2>2, NSHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => NewSh  BY <2>2, NSHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13




=============================================================================
