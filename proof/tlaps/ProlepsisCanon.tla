------------------------------ MODULE ProlepsisCanon ------------------------------
(***************************************************************************)
(* Closure of the stage entries reported by voters (needed for the formula *)
(* of the log after a candidate election, main.tex eq:canon).              *)
(***************************************************************************)
EXTENDS ProlepsisBase

RVCreate(m) == \E i \in Server : \E w : m.mstageEntries = PastStageEntries(i, w)
NewRV == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ m.mtype # RequestVoteResponse \/ RVCreate(m)

LEMMA NRPres ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : m.mtype # RequestVoteResponse
  PROVE  NewRV
BY DEF NewRV

LEMMA NRRestart == ASSUME NEW i \in Server, Restart(i) PROVE NewRV
BY NRPres DEF Restart

LEMMA NRTimeout == ASSUME NEW i \in Server, Timeout(i) PROVE NewRV
BY NRPres DEF Timeout

LEMMA NRRequestVote == ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j) PROVE NewRV
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest  BY DEF RequestVote
<1> QED BY <1>1, SendDomain, NRPres, MsgDistinct

LEMMA NRRequestLeadership == ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j) PROVE NewRV
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest  BY DEF RequestLeadership
<1> QED BY <1>1, SendDomain, NRPres, MsgDistinct

LEMMA NRAppendStageEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j) PROVE NewRV
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest  BY DEF AppendStageEntries
<1> QED BY <1>1, SendDomain, NRPres, MsgDistinct

LEMMA NRAppendEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j) PROVE NewRV
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest  BY DEF AppendEntries
<1> QED BY <1>1, SendDomain, NRPres, MsgDistinct

LEMMA NRAdvance == ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE NewRV
BY NRPres DEF AdvanceCommitIndex

LEMMA NRBecomeLeader == ASSUME NEW i \in Server, BecomeLeader(i) PROVE NewRV
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, NRPres DEF StartLeadership
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, NRPres DEF StartLeadership
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA NRClientRequest == ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE NewRV
BY NRPres DEF ClientRequest

LEMMA NRDuplicate == ASSUME NEW m \in DOMAIN messages, DuplicateMessage(m) PROVE NewRV
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1> QED BY <1>1 DEF NewRV

LEMMA NRDrop == ASSUME NEW m \in DOMAIN messages, DropMessage(m) PROVE NewRV
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, NRPres

LEMMA NRDropStale == ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m) PROVE NewRV
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, NRPres

LEMMA NRUpdateTerm == ASSUME NEW i, NEW j, NEW m, UpdateTerm(i, j, m) PROVE NewRV
BY NRPres DEF UpdateTerm

LEMMA NRHandleRVReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m) PROVE NewRV
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse /\ r.msource = i
              /\ r.mstageEntries = PastStageEntries(i, m.mterm)
  BY DEF HandleRequestVoteRequest
<1>2. RVCreate(r)  BY <1>1 DEF RVCreate
<1> QED BY <1>1, <1>2, ReplyDomain DEF NewRV

LEMMA NRHandleRVResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m) PROVE NewRV
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1> QED BY <1>1, NRPres

LEMMA NRHandleRLReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m) PROVE NewRV
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
<1> QED BY <1>1, ReplyDomain, NRPres, MsgDistinct

LEMMA NRHandleRLResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m) PROVE NewRV
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, NRPres

LEMMA NRHandleAEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m) PROVE NewRV
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, NRPres

LEMMA NRHandleASEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m) PROVE NewRV
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, NRPres

LEMMA NRHandleASEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m) PROVE NewRV
<1>1. \/ Discard(m) \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  BY DEF HandleAppendStageEntriesRequest
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, NRPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NRPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3

LEMMA NRHandleAEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m) PROVE NewRV
<1>1. \/ UNCHANGED messages
      \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2> DEFINE r1 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                    mmatchIndex |-> 0, msource |-> i, mdest |-> j]
  <2> DEFINE r2 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
  <2>1. \/ Reply(r1, m) \/ Reply(r2, m) \/ UNCHANGED messages
    BY DEF HandleAppendEntriesRequest
  <2> QED BY <2>1 DEF r1, r2
<1>2. CASE UNCHANGED messages  BY <1>2, NRPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NRPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3


THEOREM NewRVThm == TypeOK /\ IT /\ PNext => NewRV
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE NewRV  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, NRRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, NRTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, NRRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, NRRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, NRBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, NRClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, NRAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, NRAdvance
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, NRAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, NRDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, NRDrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => NewRV  BY <2>2, NRUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => NewRV  BY <2>2, NRDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleRLResp
  <2>11. HandleAppendEntriesRequest(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleAEResp
  <2>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => NewRV  BY <2>2, NRHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13


VC == \A i, j \in Server : \/ voterStageEntries'[i][j] = voterStageEntries[i][j]
                           \/ voterStageEntries'[i][j] = {}
                           \/ \E m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ m.msource = j
                                /\ voterStageEntries'[i][j] = voterStageEntries[i][j] \cup m.mstageEntries

LEMMA RestartV == ASSUME TypeOK, IT, NEW i \in Server, Restart(i) PROVE VC
<1>1. voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]  BY DEF Restart
<1> QED BY <1>1 DEF VC, IT, ITb, I0

LEMMA TimeoutV == ASSUME TypeOK, IT, NEW i \in Server, Timeout(i) PROVE VC
<1>1. voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]  BY DEF Timeout
<1> QED BY <1>1 DEF VC, IT, ITb, I0

LEMMA HRVRespV ==
  ASSUME TypeOK, IT, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, m.msource = j, HandleRequestVoteResponse(i, j, m)
  PROVE  VC
<1>1. voterStageEntries' = [voterStageEntries EXCEPT ![i][j] = voterStageEntries[i][j] \cup m.mstageEntries]
  BY DEF HandleRequestVoteResponse
<1> QED BY <1>1 DEF VC, IT, ITb, I0

THEOREM VCls == TypeOK /\ IT /\ PNext => VC
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE VC  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)
  <2>1. PICK i \in Server : Restart(i)  BY <1>2
  <2> QED BY <2>1, RestartV
<1>3. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>3
  <2> QED BY <2>1, TimeoutV
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, candidateVars, VC
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, candidateVars, VC
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF StartLeadership, candidateVars, VC
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF StartLeadership, candidateVars, VC
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2> QED BY <2>1 DEF ClientRequest, candidateVars, VC
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, candidateVars, VC
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, candidateVars, VC
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, candidateVars, VC
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, candidateVars, VC
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, candidateVars, VC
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => VC  BY DEF UpdateTerm, candidateVars, VC
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => VC  BY DEF HandleRequestVoteRequest, candidateVars, VC
  <2>6. m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m) => VC  BY <2>1, <2>2, HRVRespV
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => VC  BY DEF DropStaleResponse, candidateVars, VC
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => VC  BY DEF HandleRequestLeadershipRequest, candidateVars, VC
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => VC  BY DEF HandleRequestLeadershipResponse, candidateVars, VC
  <2>10. HandleAppendEntriesRequest(m.mdest, m.msource, m) => VC  BY DEF HandleAppendEntriesRequest, candidateVars, VC
  <2>11. HandleAppendEntriesResponse(m.mdest, m.msource, m) => VC  BY DEF HandleAppendEntriesResponse, candidateVars, VC
  <2>12. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => VC  BY DEF HandleAppendStageEntriesRequest, candidateVars, VC
  <2>13. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => VC  BY DEF HandleAppendStageEntriesResponse, candidateVars, VC
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13


C1 == \A i, j \in Server : \A e \in voterStageEntries[i][j] : \A n \in 1..e.seq :
         \E e2 \in voterStageEntries[i][j] : e2.term = e.term /\ e2.seq = n
C2 == \A m \in DOMAIN messages : m.mtype = RequestVoteResponse =>
         \A e \in m.mstageEntries : \A n \in 1..e.seq :
            \E e2 \in m.mstageEntries : e2.term = e.term /\ e2.seq = n
CB == C1 /\ C2

THEOREM CInit == PInit => CB
<1> SUFFICES ASSUME PInit PROVE CB  OBVIOUS
<1>1. voterStageEntries = [i \in Server |-> [j \in Server |-> {}]] /\ DOMAIN messages = {}
  BY DEF PInit, Init, InitCandidateVars
<1> QED BY <1>1 DEF CB, C1, C2

THEOREM CStep ==
  ASSUME TypeOK, Inv, IT, KB, CB, PNext
  PROVE  CB'
<1>1. NewRV  BY NewRVThm
<1>2. VC  BY VCls
<1>3. C2'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = RequestVoteResponse,
                      NEW e \in m.mstageEntries, NEW n \in 1..e.seq
               PROVE  \E e2 \in m.mstageEntries : e2.term = e.term /\ e2.seq = n
    BY DEF C2
  <2>1. CASE m \in DOMAIN messages  BY <2>1 DEF CB, C2
  <2>2. CASE RVCreate(m)
    <3>1. PICK i \in Server : \E w : m.mstageEntries = PastStageEntries(i, w)  BY <2>2 DEF RVCreate
    <3>2. PICK w : m.mstageEntries = PastStageEntries(i, w)  BY <3>1
    <3>3. e \in stageEntries[i] /\ e.term < w /\ ProleptorOf(e.term) # i  BY <3>2 DEF PastStageEntries
    <3>4. PICK e2 \in stageEntries[i] : e2.term = e.term /\ e2.seq = n  BY <3>3 DEF KB, K3
    <3>5. e2 \in PastStageEntries(i, w)  BY <3>3, <3>4 DEF PastStageEntries
    <3> QED BY <3>2, <3>4, <3>5
  <2> QED BY <1>1, <2>1, <2>2 DEF NewRV
<1>4. C1'
  <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server, NEW e \in voterStageEntries'[i][j], NEW n \in 1..e.seq
               PROVE  \E e2 \in voterStageEntries'[i][j] : e2.term = e.term /\ e2.seq = n
    BY DEF C1
  <2>1. CASE voterStageEntries'[i][j] = voterStageEntries[i][j]
    <3>1. PICK e2 \in voterStageEntries[i][j] : e2.term = e.term /\ e2.seq = n  BY <2>1 DEF CB, C1
    <3> QED BY <3>1, <2>1
  <2>2. CASE voterStageEntries'[i][j] = {}  BY <2>2
  <2>3. CASE \E m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ m.msource = j
               /\ voterStageEntries'[i][j] = voterStageEntries[i][j] \cup m.mstageEntries
    <3>1. PICK m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ m.msource = j
               /\ voterStageEntries'[i][j] = voterStageEntries[i][j] \cup m.mstageEntries  BY <2>3
    <3>2. CASE e \in voterStageEntries[i][j]
      <4>1. PICK e2 \in voterStageEntries[i][j] : e2.term = e.term /\ e2.seq = n  BY <3>2 DEF CB, C1
      <4> QED BY <4>1, <3>1
    <3>3. CASE e \in m.mstageEntries
      <4>1. PICK e2 \in m.mstageEntries : e2.term = e.term /\ e2.seq = n  BY <3>3, <3>1 DEF CB, C2
      <4> QED BY <4>1, <3>1
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <1>2, <2>1, <2>2, <2>3 DEF VC
<1> QED BY <1>3, <1>4 DEF CB

THEOREM FactCanonC == QSpec => [](B7 /\ HB /\ CB)
<1>1. QSpec => [](B7 /\ HB)  BY FactProl
<1>2. QInit => CB  BY CInit DEF QInit
<1>3. B7 /\ HB /\ CB /\ [QNext]_<<vars, vh, hb>> => CB'
  <2> SUFFICES ASSUME B7, HB, CB, [QNext]_<<vars, vh, hb>> PROVE CB'  OBVIOUS
  <2>1. CASE QNext  BY <2>1, CStep DEF QNext, B7
  <2>2. CASE UNCHANGED <<vars, vh, hb>>
    <3>1. UNCHANGED <<voterStageEntries, messages>>  BY <2>2 DEF vars, candidateVars
    <3> QED BY <3>1 DEF CB, C1, C2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF QSpec

\* every voter-reported entry is a stage entry of some server
LEMMA VoterIsStage ==
  ASSUME IT, NEW i \in Server, NEW j \in Server, NEW e \in voterStageEntries[i][j]
  PROVE  \E k \in Server : e \in stageEntries[k]
BY DEF IT, ITb, I5

\* Z = CanonicalizableStageEntries(i) is closed under smaller seq of the same term.
THEOREM ZClosed ==
  ASSUME B7, CB, NEW i \in Server, NEW e \in CanonicalizableStageEntries(i), NEW n \in 1..e.seq
  PROVE  \E e2 \in CanonicalizableStageEntries(i) : e2.term = e.term /\ e2.seq = n
<1> DEFINE Z == CanonicalizableStageEntries(i)
<1>1. e \in UNION {voterStageEntries[i][j] : j \in Server} /\ StageEntryHolders(i, e) \in Quorum
  BY DEF CanonicalizableStageEntries
<1>2. PICK j0 \in Server : e \in voterStageEntries[i][j0]  BY <1>1
<1>3. PICK e2 \in voterStageEntries[i][j0] : e2.term = e.term /\ e2.seq = n  BY <1>2 DEF CB, C1
<1>4. PICK k0 \in Server : e \in stageEntries[k0]  BY <1>2, VoterIsStage DEF B7
<1>5. PICK k2 \in Server : e2 \in stageEntries[k2]  BY <1>3, VoterIsStage DEF B7
<1> DEFINE P == ProleptorOf(e.term)
<1>6. P \in Server  BY <1>4 DEF B7, KB, K2
<1>7. ProleptorOf(e2.term) = P  BY <1>3
<1>8. \A j \in Server : e \in voterStageEntries[i][j] => e2 \in voterStageEntries[i][j]
  <2> SUFFICES ASSUME NEW j \in Server, e \in voterStageEntries[i][j] PROVE e2 \in voterStageEntries[i][j]  OBVIOUS
  <2>1. PICK ej \in voterStageEntries[i][j] : ej.term = e.term /\ ej.seq = n  BY DEF CB, C1
  <2>2. PICK kj \in Server : ej \in stageEntries[kj]  BY <2>1, VoterIsStage DEF B7
  <2>3. ej = e2  BY <2>1, <2>2, <1>3, <1>5, StageUnique DEF B7
  <2> QED BY <2>1, <2>3
<1>9. StageEntryHolders(i, e) \subseteq StageEntryHolders(i, e2)
  BY <1>7, <1>8 DEF StageEntryHolders
<1>10. StageEntryHolders(i, e2) \subseteq Server
  BY <1>7, <1>6 DEF StageEntryHolders
<1>11. StageEntryHolders(i, e2) \in Quorum  BY <1>1, <1>9, <1>10, QuorumSuperset
<1>12. e2 \in Z  BY <1>3, <1>11 DEF CanonicalizableStageEntries
<1> QED BY <1>3, <1>12

\* The canonical entries of Z are the global run_u(k): value of the unique stage entry <k,u>.
THEOREM ZRunValue ==
  ASSUME B7, CB, NEW i \in Server, NEW u, NEW k \in Nat, NEW x, NEW kk \in Server,
         x \in stageEntries[kk], x.term = u, x.seq = k,
         k \in 1..MaxStageEntrySeq(CanonicalizableStageEntries(i), u)
  PROVE  CanonicalLogEntries(CanonicalizableStageEntries(i), u)[k]
           = [term |-> u, value |-> x.value, canonicalized |-> TRUE]
<1> DEFINE Z == CanonicalizableStageEntries(i)
<1>1. CanonicalLogEntries(Z, u)[k] =
        [term |-> u, value |-> (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k).value,
         canonicalized |-> TRUE]
  BY DEF CanonicalLogEntries
<1>2. \E entry \in StageEntriesOfTerm(Z, u) : entry.seq = k
  <2>1. StgSet(Z) /\ BoundOK(Z)
    <3>1. PICK B \in Nat : \A kx \in Server : \A ex \in stageEntries[kx] : ex.term <= B /\ ex.seq <= B /\ ex.baseIndex <= B
      BY DEF B7, IT, ITb, I4
    <3>2. \A ex \in Z : \E j \in Server : \E kx \in Server : ex \in voterStageEntries[i][j] /\ ex \in stageEntries[kx]
      BY VoterIsStage DEF CanonicalizableStageEntries, B7, IT, ITb, I0
    <3> QED BY <3>1, <3>2 DEF B7, IT, ITb, I3, StgSet, BoundOK
  <2>2. u \in Nat  BY DEF B7, IT, ITb, I3, StgOK
  <2>3. MaxStageEntrySeq(Z, u) \in Nat /\ (\A ex \in StageEntriesOfTerm(Z, u) : ex.seq <= MaxStageEntrySeq(Z, u))
        /\ (StageEntriesOfTerm(Z, u) # {} =>
              (MaxStageEntrySeq(Z, u) >= 1 /\ (\E ex \in StageEntriesOfTerm(Z, u) : ex.seq = MaxStageEntrySeq(Z, u))))
    BY <2>1, <2>2, MaxSeqProps
  <2>4. StageEntriesOfTerm(Z, u) # {}
    <3> SUFFICES ASSUME StageEntriesOfTerm(Z, u) = {} PROVE FALSE  OBVIOUS
    <3>1. MaxStageEntrySeq(Z, u) = 0  BY MaxSeqEmpty
    <3> QED BY <3>1, <2>3
  <2>5. PICK emax \in StageEntriesOfTerm(Z, u) : emax.seq = MaxStageEntrySeq(Z, u)  BY <2>3, <2>4
  <2>6. emax \in Z /\ emax.term = u  BY <2>5 DEF StageEntriesOfTerm
  <2>7. k \in 1..emax.seq  BY <2>5
  <2>8. PICK e2 \in Z : e2.term = emax.term /\ e2.seq = k  BY <2>6, <2>7, ZClosed
  <2> QED BY <2>8, <2>6 DEF StageEntriesOfTerm
<1>3. PICK ch \in StageEntriesOfTerm(Z, u) : ch.seq = k  BY <1>2
<1>4. ch \in Z  BY <1>3 DEF StageEntriesOfTerm
<1>5. PICK j \in Server : ch \in voterStageEntries[i][j]
  BY <1>4 DEF CanonicalizableStageEntries
<1>6. PICK kc \in Server : ch \in stageEntries[kc]  BY <1>5, VoterIsStage DEF B7
<1>7. ch = x  BY <1>3, <1>6, StageUnique DEF StageEntriesOfTerm, B7
<1>8. (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) \in StageEntriesOfTerm(Z, u)
      /\ (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k).seq = k
  BY <1>2
<1>9. (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) \in Z
  BY <1>8 DEF StageEntriesOfTerm
<1>10. PICK jc \in Server : (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) \in voterStageEntries[i][jc]
  BY <1>9 DEF CanonicalizableStageEntries
<1>11. PICK kd \in Server : (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) \in stageEntries[kd]
  BY <1>10, VoterIsStage DEF B7
<1>12. (CHOOSE entry \in StageEntriesOfTerm(Z, u) : entry.seq = k) = x
  BY <1>8, <1>11, StageUnique DEF StageEntriesOfTerm, B7
<1> QED BY <1>1, <1>12

=============================================================================
