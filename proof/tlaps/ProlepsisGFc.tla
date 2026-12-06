------------------------------ MODULE ProlepsisGFc ------------------------------
(***************************************************************************)
(* GFB1, GFB2: AppendStageEntriesResponse provenance and acceptance records.*)
(***************************************************************************)
EXTENDS ProlepsisGF

Sh2(m) ==
  m.mtype = AppendStageEntriesResponse =>
    \E i \in Server : \E req \in DOMAIN messages :
       /\ req.mtype = AppendStageEntriesRequest /\ req.mdest = i /\ m.msource = i /\ m.mdest = req.msource
       /\ m.mterm = currentTerm[i] /\ m.mmatchSeq = req.mentry.seq
       /\ ASEAcc(i, req.msource, req) /\ req.mterm <= currentTerm[i]
       /\ req.mentry \in stageEntries'[i]

NewSh2 == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ Sh2(m)

LEMMA NTPres ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : Sh2(m)
  PROVE  NewSh2
BY DEF NewSh2

LEMMA NTRestart == ASSUME NEW i \in Server, Restart(i) PROVE NewSh2
BY NTPres DEF Restart

LEMMA NTTimeout == ASSUME NEW i \in Server, Timeout(i) PROVE NewSh2
BY NTPres DEF Timeout

LEMMA NTAppendStageEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j) PROVE NewSh2
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest  BY DEF AppendStageEntries
<1> QED BY <1>1, SendDomain, NTPres, MsgDistinct DEF Sh2

LEMMA NTAdvance == ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE NewSh2
BY NTPres DEF AdvanceCommitIndex

LEMMA NTBecomeLeader == ASSUME NEW i \in Server, BecomeLeader(i) PROVE NewSh2
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, NTPres DEF StartLeadership
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, NTPres DEF StartLeadership
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA NTClientRequest == ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE NewSh2
BY NTPres DEF ClientRequest

LEMMA NTDuplicate == ASSUME NEW m \in DOMAIN messages, DuplicateMessage(m) PROVE NewSh2
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1> QED BY <1>1 DEF NewSh2

LEMMA NTDrop == ASSUME NEW m \in DOMAIN messages, DropMessage(m) PROVE NewSh2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, NTPres

LEMMA NTDropStale == ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m) PROVE NewSh2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, NTPres

LEMMA NTUpdateTerm == ASSUME NEW i, NEW j, NEW m, UpdateTerm(i, j, m) PROVE NewSh2
BY NTPres DEF UpdateTerm

LEMMA NTHandleRVResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m) PROVE NewSh2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1> QED BY <1>1, NTPres

LEMMA NTHandleRLResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m) PROVE NewSh2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, NTPres

LEMMA NTHandleAEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m) PROVE NewSh2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, NTPres

LEMMA NTHandleASEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m) PROVE NewSh2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, NTPres


LEMMA NTAppendEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j) PROVE NewSh2
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest  BY DEF AppendEntries
<1> QED BY <1>1, SendDomain, NTPres, MsgDistinct DEF Sh2

LEMMA NTRequestVote == ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j) PROVE NewSh2
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest /\ m.msource = i /\ m.mterm = currentTerm[i]
              /\ m.mlastLogTerm = LastTerm(log[i]) /\ m.mlastLogIndex = Len(log[i])
  BY DEF RequestVote
<1>2. Sh2(m)  BY <1>1, MsgDistinct DEF Sh2, RequestVote
<1> QED BY <1>1, <1>2, SendDomain, NTPres

LEMMA NTRequestLeadership == ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j) PROVE NewSh2
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest /\ m.msource = i /\ m.mterm = currentTerm[i]
              /\ m.mlastLog = LastLog(log[i])
  BY DEF RequestLeadership
<1>2. Sh2(m)  BY <1>1, MsgDistinct DEF Sh2, RequestLeadership
<1> QED BY <1>1, <1>2, SendDomain, NTPres

LEMMA NTHandleRVReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = RequestVoteRequest,
         m.mdest = i, m.msource = j, HandleRequestVoteRequest(i, j, m)
  PROVE  NewSh2
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse /\ r.msource = i /\ r.mdest = j
       /\ r.mterm = currentTerm[i] /\ r.mlog = log[i] /\ r.mstageEntries = PastStageEntries(i, m.mterm)
       /\ (r.mvoteGranted => m.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j} /\ LogOkRV(m, i))
  BY DEF HandleRequestVoteRequest, LogOkRV
<1>2. Sh2(r)
  <2> SUFFICES ASSUME r.mvoteGranted PROVE Sh2(r)  BY <1>1, MsgDistinct DEF Sh2
  <2>1. m.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j} /\ LogOkRV(m, i)  BY <1>1
  <2>2. r.mtype # RequestLeadershipResponse  BY <1>1, MsgTypeAssm
  <2> QED BY <1>1, <2>1, <2>2, MsgDistinct DEF Sh2
<1> QED BY <1>1, <1>2, ReplyDomain, NTPres

LEMMA NTHandleRLReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = RequestLeadershipRequest,
         m.mdest = i, m.msource = j, HandleRequestLeadershipRequest(i, j, m)
  PROVE  NewSh2
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse /\ r.msource = i /\ r.mdest = j
       /\ r.mterm = currentTerm[i]
       /\ (r.mvoteGranted => m.mterm = currentTerm[i] /\ votedFor[i] \in {Nil, j} /\ ProleptorOf(m.mterm) = j
              /\ LogOkRL(m, i) /\ IsLastLogReadyForNewStage(m.mlastLog, PastStageEntries(i, m.mterm)))
  BY DEF HandleRequestLeadershipRequest, CanVoteForProleptor, LogOkRL
<1>2. Sh2(r)
  <2> SUFFICES ASSUME r.mvoteGranted PROVE Sh2(r)  BY <1>1, MsgDistinct DEF Sh2
  <2>1. r.mtype # RequestVoteResponse  BY <1>1, MsgTypeAssm
  <2> QED BY <1>1, <2>1, MsgDistinct DEF Sh2
<1> QED BY <1>1, <1>2, ReplyDomain, NTPres

LEMMA NTHandleASEReq ==
  ASSUME IT, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = AppendStageEntriesRequest,
         m.mdest = i, m.msource = j, HandleAppendStageEntriesRequest(i, j, m)
  PROVE  NewSh2
<1>1. \/ Discard(m)
      \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i /\ r.mdest = j
             /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = m.mentry.seq /\ ASEAcc(i, j, m) /\ m.mterm <= currentTerm[i]
             /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
  BY DEF HandleAppendStageEntriesRequest, ASEAcc
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, NTPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i /\ r.mdest = j
             /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = m.mentry.seq /\ ASEAcc(i, j, m) /\ m.mterm <= currentTerm[i]
             /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i /\ r.mdest = j
             /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = m.mentry.seq /\ ASEAcc(i, j, m) /\ m.mterm <= currentTerm[i]
             /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]  BY <1>3
  <2>1a. m.mentry \in stageEntries'[i]  BY <2>1 DEF IT, ITb, I0
  <2>2. Sh2(r)
    <3> SUFFICES ASSUME r.mtype = AppendStageEntriesResponse PROVE \E ii \in Server : \E req \in DOMAIN messages :
       /\ req.mtype = AppendStageEntriesRequest /\ req.mdest = ii /\ r.msource = ii /\ r.mdest = req.msource
       /\ r.mterm = currentTerm[ii] /\ r.mmatchSeq = req.mentry.seq
       /\ ASEAcc(ii, req.msource, req) /\ req.mterm <= currentTerm[ii] /\ req.mentry \in stageEntries'[ii]
      BY DEF Sh2
    <3> USE <2>1, <2>1a
    <3> WITNESS i \in Server, m \in DOMAIN messages
    <3> QED OBVIOUS
  <2> QED BY <2>1, <2>2, ReplyDomain, NTPres
<1> QED BY <1>1, <1>2, <1>3

LEMMA NTHandleAEReq ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
         m.mdest = i, m.msource = j, HandleAppendEntriesRequest(i, j, m)
  PROVE  NewSh2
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
  <2>2. Sh2(r)  BY <2>1, MsgDistinct DEF Sh2
  <2> QED BY <2>1, <2>2, <1>2, ReplyDomain, NTPres
<1>3. CASE /\ Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                     mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j], m)
           /\ m.mterm = currentTerm[i] /\ state[i] = Follower /\ AELogOk(i, m)
           /\ (m.mentries # << >> =>
                 /\ Len(log[i]) >= m.mprevLogIndex + 1
                 /\ log[i][m.mprevLogIndex + 1].term = m.mentries[1].term)
  <2>1. PICK r : r = [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                      mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]  OBVIOUS
  <2>2. Sh2(r)  BY <2>1, <1>3, MsgDistinct DEF Sh2
  <2> QED BY <2>1, <2>2, <1>3, ReplyDomain, NTPres
<1>4. CASE UNCHANGED messages  BY <1>4, NTPres
<1> QED BY <1>1, <1>2, <1>3, <1>4

THEOREM NewSh2Thm == TypeOK /\ IT /\ PNext => NewSh2
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE NewSh2  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, NTRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, NTTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, NTRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, NTRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, NTBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, NTClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, NTAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, NTAdvance
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, NTAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, NTDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, NTDrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => NewSh2  BY <2>2, NTUpdateTerm
  <2>6. m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m) => NewSh2  BY <2>1, <2>2, NTHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => NewSh2  BY <2>2, NTHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => NewSh2  BY <2>2, NTDropStale
  <2>9. m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m) => NewSh2  BY <2>1, <2>2, NTHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => NewSh2  BY <2>2, NTHandleRLResp
  <2>11. m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) => NewSh2  BY <2>1, <2>2, NTHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => NewSh2  BY <2>2, NTHandleAEResp
  <2>13. m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => NewSh2  BY <2>1, <2>2, NTHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => NewSh2  BY <2>2, NTHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

LEMMA SEMono ==
  ASSUME TypeOK, IT, PNext
  PROVE  \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]
<1>1. SStepCases  BY SStep
<1>2. DOMAIN stageEntries = Server  BY DEF IT, ITb, I0
<1>3. CASE stageEntries' = stageEntries  BY <1>3
<1>4. CASE \E i \in Server, v \in Value :
       /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
  <2>1. PICK i \in Server, v \in Value : stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <1>4
  <2> QED BY <2>1, <1>2
<1>5. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>
  <2>1. PICK i \in Server, m \in DOMAIN messages : stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]  BY <1>5
  <2> QED BY <2>1, <1>2
<1> QED BY <1>1, <1>3, <1>4, <1>5 DEF SStepCases

THEOREM GFB1Init == UInit => GFB1
<1> SUFFICES ASSUME UInit PROVE GFB1  OBVIOUS
<1>1. hm = DOMAIN messages /\ DOMAIN messages = {}
  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init
<1> QED BY <1>1 DEF GFB1

THEOREM GFB1Step ==
  ASSUME R16, GFB1, UNext
  PROVE  GFB1'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>0a. TypeOK'  BY <1>P, <1>0, StepInv
<1>1. \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]  BY <1>P, <1>0, SEMono
<1>2. NewSh2  BY <1>P, <1>0, NewSh2Thm
<1>3. \A m : m \in hm' <=> (m \in hm \/ m \in DOMAIN messages')  BY <1>T DEF TNext, SNext
<1>4. DOMAIN messages \subseteq hm  BY DEF R16, R15, R14, R13, R12, GA, G1a
<1>5. JB2  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, JB
<1> SUFFICES ASSUME NEW r \in hm', r.mtype = AppendStageEntriesResponse
             PROVE  /\ r.msource \in Server /\ r.mdest \in Server
                    /\ \E s \in stageEntries'[r.msource] : s.term = r.mterm /\ s.seq = r.mmatchSeq
                    /\ ProleptorOf(r.mterm) = r.mdest /\ ProleptorOf(r.mterm) # r.msource
  BY DEF GFB1
<1>6. CASE r \in hm
  <2>1. r.msource \in Server /\ r.mdest \in Server /\ (\E s \in stageEntries[r.msource] : s.term = r.mterm /\ s.seq = r.mmatchSeq)
        /\ ProleptorOf(r.mterm) = r.mdest /\ ProleptorOf(r.mterm) # r.msource
    BY <1>6 DEF GFB1
  <2> QED BY <2>1, <1>1
<1>7. CASE r \notin hm
  <2>1. r \in DOMAIN messages' /\ r \notin DOMAIN messages  BY <1>7, <1>3, <1>4
  <2>2. Sh2(r)  BY <2>1, <1>2 DEF NewSh2
  <2>3. PICK i \in Server : \E req \in DOMAIN messages :
       /\ req.mtype = AppendStageEntriesRequest /\ req.mdest = i /\ r.msource = i /\ r.mdest = req.msource
       /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = req.mentry.seq
       /\ ASEAcc(i, req.msource, req) /\ req.mterm <= currentTerm[i] /\ req.mentry \in stageEntries'[i]
    BY <2>2 DEF Sh2
  <2>4. PICK req \in DOMAIN messages :
       /\ req.mtype = AppendStageEntriesRequest /\ req.mdest = i /\ r.msource = i /\ r.mdest = req.msource
       /\ r.mterm = currentTerm[i] /\ r.mmatchSeq = req.mentry.seq
       /\ ASEAcc(i, req.msource, req) /\ req.mterm <= currentTerm[i] /\ req.mentry \in stageEntries'[i]
    BY <2>3
  <2>5. req.mterm = currentTerm[i] /\ ProleptorOf(req.mterm) = req.msource  BY <2>4 DEF ASEAcc, CanVoteForProleptor
  <2>6. req.mentry.term = req.mterm /\ req.msource # req.mdest /\ ProleptorOf(req.mterm) = req.msource
    BY <2>4, <1>5 DEF JB2, JB2one
  <2>7. req.msource \in Server  BY <2>4, <1>0 DEF TypeOK, MsgOK
  <2> QED BY <2>4, <2>5, <2>6, <2>7
<1> QED BY <1>6, <1>7

LEMMA ALMono ==
  ASSUME allLogs' = allLogs \cup {log[i] : i \in Server}, NEW l, l \in allLogs \cup {log[i] : i \in Server}
  PROVE  l \in allLogs'
OBVIOUS

LEMMA ALMono2 ==
  ASSUME NEW l, l \in allLogs'
  PROVE  l \in AL'
BY DEF AL

LEMMA ALMono0 ==
  ASSUME NEW l, l \in AL
  PROVE  l \in allLogs \cup {log[i] : i \in Server}
BY DEF AL

THEOREM GFB2Init == UInit => GFB2
<1> SUFFICES ASSUME UInit PROVE GFB2  OBVIOUS
<1>1. stageEntries = [i \in Server |-> {}]  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitStageVars
<1> QED BY <1>1 DEF GFB2

THEOREM GFB2Step ==
  ASSUME R16, GFB2, UNext
  PROVE  GFB2'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>R. R13  BY DEF R16, R15, R14
<1>0. TypeOK /\ Inv /\ IT /\ JB /\ KB  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>1. SStepCases  BY <1>P, <1>0, SStep
<1>2. hk \subseteq hk' /\ hacc \subseteq hacc'  BY <1>T DEF UNext, TNext
<1>3a. allLogs' = allLogs \cup {log[i] : i \in Server}  BY <1>P DEF PNext, Next
<1>3. \A l \in AL : l \in AL'
  <2> SUFFICES ASSUME NEW l \in AL PROVE l \in AL'  OBVIOUS
  <2>0. l \in allLogs \cup {log[i] : i \in Server}  BY ALMono0
  <2>1. l \in allLogs'  BY <1>3a, <2>0, ALMono
  <2> QED BY <2>1, ALMono2
<1>4. DOMAIN stageEntries = Server  BY <1>0 DEF IT, ITb, I0
<1>5. \A k \in Server : \A e \in stageEntries[k] : e.term \in Nat /\ e.term <= currentTerm[k]
  BY <1>0 DEF IT, ITb, I3, StgOK, KB, K1
<1>6. \A k \in Server : currentTerm[k] \in Nat  BY <1>0 DEF TypeOK
<1> SUFFICES ASSUME NEW k \in Server, NEW s \in stageEntries'[k], ProleptorOf(s.term) # k
             PROVE  \E c \in hacc' : \E h \in hk' :
                /\ c[1] = k /\ c[2] = s /\ h[1] = k /\ h[2] = s.term /\ h[3] = c[3]
                /\ Typed(c[3]) /\ c[3] \in AL'
                /\ Len(c[3]) = s.baseIndex /\ LastTerm(c[3]) = s.baseTerm
                /\ \A s2 \in PastStageEntries(k, s.term)' : LastLog(c[3]) \succeq LastLogIfCanonicalized(s2)
  BY DEF GFB2
<1>7. CASE s \in stageEntries[k]
  <2>1. PICK c \in hacc, h \in hk :
          /\ c[1] = k /\ c[2] = s /\ h[1] = k /\ h[2] = s.term /\ h[3] = c[3]
          /\ Typed(c[3]) /\ c[3] \in AL
          /\ Len(c[3]) = s.baseIndex /\ LastTerm(c[3]) = s.baseTerm
          /\ \A s2 \in PastStageEntries(k, s.term) : LastLog(c[3]) \succeq LastLogIfCanonicalized(s2)
    BY <1>7 DEF GFB2
  <2>2. s.term \in Nat /\ s.term <= currentTerm[k]  BY <1>7, <1>5
  <2>3. PastStageEntries(k, s.term)' = PastStageEntries(k, s.term)  BY <1>P, <1>R, <2>2, <1>6, PastStable
  <2> QED BY <2>1, <2>3, <1>2, <1>3
<1>8. CASE s \notin stageEntries[k]
  <2>1. CASE stageEntries' = stageEntries  BY <2>1, <1>8
  <2>2. CASE \E i \in Server, v \in Value :
         /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
    <3>1. PICK i \in Server, v \in Value : state[i] = Proleptor /\
            stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <2>2
    <3>2. ProleptorOf(currentTerm[i]) = i  BY <3>1, <1>0 DEF JB, JB4
    <3>3. CASE k = i
      <4>1. s = [term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]
        BY <3>1, <3>3, <1>8, <1>4
      <4> QED BY <4>1, <3>2, <3>3
    <3>4. CASE k # i  BY <3>1, <3>4, <1>8, <1>4
    <3> QED BY <3>3, <3>4
  <2>3. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>
    <3>1. PICK i \in Server, j \in Server, m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>
      BY <2>3
    <3>2. k = i /\ s = m.mentry
      BY <3>1, <1>8, <1>4
    <3>3. m.mentry.term = m.mterm  BY <3>1 DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, JB, JB2, JB2one
    <3>4. m.mterm = currentTerm[i]  BY <3>1 DEF ASEAcc, CanVoteForProleptor
    <3>5. <<i, m.mentry>> \in NewAcc
      <4>1. m.mentry \in stageEntries'[i] /\ m.mentry \notin stageEntries[i]  BY <3>1, <3>2, <1>8, <1>4
      <4>2. m.mentry \in AllStageP  BY <4>1 DEF AllStageP
      <4> QED BY <4>1, <4>2, <3>2, <3>1 DEF NewAcc
    <3>6. <<i, m.mentry, log[i]>> \in hacc'  BY <3>5, <1>T DEF TNext
    <3>7. <<i, currentTerm[i], log[i], htl, elections>> \in hk  BY <3>1 DEF R16, HKB, HK4
    <3>8. Typed(log[i]) /\ log[i] \in AL  BY <3>1, <1>0 DEF IT, ITb, I1, AL
    <3>9. PastStageEntries(i, s.term)' = PastStageEntries(i, s.term)
      BY <1>P, <1>R, <3>2, <3>3, <3>4, <1>6, PastStable
    <3>10. \A s2 \in PastStageEntries(i, m.mterm) : LastLog(log[i]) \succeq LastLogIfCanonicalized(s2)
      BY <3>1 DEF ASEAcc, IsLastLogReadyForNewStage
    <3>11. <<i, currentTerm[i], log[i], htl, elections>> \in hk'  BY <3>7, <1>2
    <3>12. log[i] \in AL'  BY <3>8, <1>3
    <3>13. Len(log[i]) = m.mentry.baseIndex /\ LastTerm(log[i]) = m.mentry.baseTerm  BY <3>1 DEF ASEAcc
    <3>13a. PastStageEntries(i, m.mterm) = PastStageEntries(i, s.term)  BY <3>2, <3>3
    <3>14a. \A s2 \in PastStageEntries(i, s.term) : LastLog(log[i]) \succeq LastLogIfCanonicalized(s2)  BY <3>10, <3>13a
    <3>14. \A s2 \in PastStageEntries(i, s.term)' : LastLog(log[i]) \succeq LastLogIfCanonicalized(s2)
      BY <3>9, <3>14a
    <3> USE <3>2, <3>3, <3>4, <3>6, <3>8, <3>11, <3>12, <3>13, <3>14
    <3> WITNESS <<i, m.mentry, log[i]>> \in hacc', <<i, currentTerm[i], log[i], htl, elections>> \in hk'
    <3> QED BY <3>2, <3>3, <3>4
  <2>4. stageEntries' = stageEntries \/ (\E i \in Server, v \in Value :
         /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}])
       \/ (\E i \in Server, j \in Server : \E m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>)
    BY <1>1 DEF SStepCases
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1> QED BY <1>7, <1>8

THEOREM FactGFc12 == USpec => [](R16 /\ GFB1 /\ GFB2)
<1>1. USpec => [](R16)  BY FactHK DEF R16
<1>2. UInit => GFB1 /\ GFB2  BY GFB1Init, GFB2Init
<1>3. R16 /\ GFB1 /\ GFB2 /\ [UNext]_UVars => GFB1' /\ GFB2'
  <2> SUFFICES ASSUME R16, GFB1, GFB2, [UNext]_UVars PROVE GFB1' /\ GFB2'  OBVIOUS
  <2>1. CASE UNext  BY <2>1, GFB1Step, GFB2Step
  <2>2. CASE UNCHANGED UVars
    <3>1. UNCHANGED <<hm, stageEntries, hacc, hk, currentTerm, log, htl, elections, allLogs>>
      BY <2>2 DEF UVars, vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF GFB1, GFB2, AL, PastStageEntries
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF USpec, UVars

VFC == \/ votedFor' = votedFor
       \/ \E i \in Server : Timeout(i)
       \/ \E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m)
       \/ \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = RequestVoteRequest /\ m.mdest = i /\ m.msource = j /\ HandleRequestVoteRequest(i, j, m)
       \/ \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = RequestLeadershipRequest /\ m.mdest = i /\ m.msource = j /\ HandleRequestLeadershipRequest(i, j, m)
       \/ \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j /\ HandleAppendStageEntriesRequest(i, j, m)

THEOREM VFCls == TypeOK /\ IT /\ PNext => VFC
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE VFC  OBVIOUS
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
  <2> QED BY <2>1 DEF Restart, VFC
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3 DEF VFC
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, serverVars, VFC
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, serverVars, VFC
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF StartLeadership, VFC
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF StartLeadership, VFC
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2> QED BY <2>1 DEF ClientRequest, serverVars, VFC
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, serverVars, VFC
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, serverVars, VFC
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, serverVars, VFC
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, serverVars, VFC
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, serverVars, VFC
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => VFC
    <3> SUFFICES ASSUME UpdateTerm(m.mdest, m.msource, m) PROVE VFC  OBVIOUS
    <3>1. \E i, j \in Server : \E mm \in DOMAIN messages : UpdateTerm(i, j, mm)
      <4> USE <2>1, <2>2
      <4> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
      <4> QED OBVIOUS
    <3> QED BY <3>1 DEF VFC
  <2>5. m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(m.mdest, m.msource, m) => VFC
    <3> SUFFICES ASSUME m.mtype = RequestVoteRequest, HandleRequestVoteRequest(m.mdest, m.msource, m) PROVE VFC  OBVIOUS
    <3>1. \E i, j \in Server : \E mm \in DOMAIN messages : mm.mtype = RequestVoteRequest /\ mm.mdest = i /\ mm.msource = j /\ HandleRequestVoteRequest(i, j, mm)
      <4> USE <2>1, <2>2
      <4> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
      <4> QED OBVIOUS
    <3> QED BY <3>1 DEF VFC
  <2>6. m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(m.mdest, m.msource, m) => VFC
    <3> SUFFICES ASSUME m.mtype = RequestLeadershipRequest, HandleRequestLeadershipRequest(m.mdest, m.msource, m) PROVE VFC  OBVIOUS
    <3>1. \E i, j \in Server : \E mm \in DOMAIN messages : mm.mtype = RequestLeadershipRequest /\ mm.mdest = i /\ mm.msource = j /\ HandleRequestLeadershipRequest(i, j, mm)
      <4> USE <2>1, <2>2
      <4> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
      <4> QED OBVIOUS
    <3> QED BY <3>1 DEF VFC
  <2>7. m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => VFC
    <3> SUFFICES ASSUME m.mtype = AppendStageEntriesRequest, HandleAppendStageEntriesRequest(m.mdest, m.msource, m) PROVE VFC  OBVIOUS
    <3>1. \E i, j \in Server : \E mm \in DOMAIN messages : mm.mtype = AppendStageEntriesRequest /\ mm.mdest = i /\ mm.msource = j /\ HandleAppendStageEntriesRequest(i, j, mm)
      <4> USE <2>1, <2>2
      <4> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
      <4> QED OBVIOUS
    <3> QED BY <3>1 DEF VFC
  <2>8. HandleRequestVoteResponse(m.mdest, m.msource, m) => votedFor' = votedFor  BY DEF HandleRequestVoteResponse
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => votedFor' = votedFor  BY DEF HandleRequestLeadershipResponse, serverVars
  <2>10. HandleAppendEntriesResponse(m.mdest, m.msource, m) => votedFor' = votedFor  BY DEF HandleAppendEntriesResponse, serverVars
  <2>11. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => votedFor' = votedFor  BY DEF HandleAppendStageEntriesResponse, serverVars
  <2>12. DropStaleResponse(m.mdest, m.msource, m) => votedFor' = votedFor  BY DEF DropStaleResponse, serverVars
  <2>13. HandleAppendEntriesRequest(m.mdest, m.msource, m) => votedFor' = votedFor  BY DEF HandleAppendEntriesRequest, serverVars
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13 DEF VFC
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

AUX == \A p \in Server : (state[p] = Proleptor /\ votedFor[p] = p) =>
         \A s2 \in PastStageEntries(p, currentTerm[p]) : LastLog(log[p]) \succeq LastLogIfCanonicalized(s2)

THEOREM AUXInit == UInit => AUX
<1> SUFFICES ASSUME UInit PROVE AUX  OBVIOUS
<1>1. state = [i \in Server |-> Follower]  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitServerVars
<1> QED BY <1>1, StateAssm DEF AUX

THEOREM AUXStep ==
  ASSUME R16, AUX, UNext
  PROVE  AUX'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>R. R13  BY DEF R16, R15, R14
<1>0. TypeOK /\ Inv /\ IT /\ JB  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>0a. TypeOK'  BY <1>P, <1>0, StepInv
<1>1. KSFacts  BY <1>P, <1>0, KSF
<1>2. VFC  BY <1>P, <1>0, VFCls
<1>3. currentTerm' = currentTerm \/ (\E i \in Server : Timeout(i)) \/ (\E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m))
  BY <1>P, <1>0, TermCls
<1>4. hb \subseteq hb'  BY <1>T DEF TNext, SNext, RNext, QNext
<1>5. \A k \in Server : currentTerm[k] \in Nat /\ votedFor[k] \in Server \cup {Nil}  BY <1>0 DEF TypeOK
<1> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor, votedFor'[p] = p
             PROVE  \A s2 \in PastStageEntries(p, currentTerm[p])' : LastLog(log'[p]) \succeq LastLogIfCanonicalized(s2)
  BY DEF AUX
<1>6. p \in Server /\ p # Nil  BY NilAssm
<1>7. state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
  <2>1. state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p] \/ currentTerm'[p] > currentTerm[p]
    BY <1>1 DEF KSFacts
  <2>2. ~(currentTerm'[p] > currentTerm[p])
    <3> SUFFICES ASSUME currentTerm'[p] > currentTerm[p] PROVE FALSE  OBVIOUS
    <3>1. CASE currentTerm' = currentTerm  BY <3>1, <1>5, <1>0a DEF TypeOK
    <3>2. CASE \E i \in Server : Timeout(i)
      <4>1. PICK i \in Server : Timeout(i)  BY <3>2
      <4>2. currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1] /\ votedFor' = [votedFor EXCEPT ![i] = Nil]  BY <4>1 DEF Timeout
      <4>3. i = p  BY <4>2, <1>5, <1>0 DEF TypeOK
      <4> QED BY <4>2, <4>3, <1>6, <1>0 DEF TypeOK
    <3>3. CASE \E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m)
      <4>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : UpdateTerm(i, j, m)  BY <3>3
      <4>2. currentTerm' = [currentTerm EXCEPT ![i] = m.mterm] /\ state' = [state EXCEPT ![i] = Follower]  BY <4>1 DEF UpdateTerm
      <4>3. i = p  BY <4>2, <1>5, <1>0 DEF TypeOK
      <4> QED BY <4>2, <4>3, StateAssm, <1>0 DEF TypeOK
    <3> QED BY <1>3, <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2, <1>5, <1>0a DEF TypeOK
<1>8a. currentTerm[p] \in Nat  BY <1>5
<1>8b. currentTerm[p] <= currentTerm[p]  BY <1>8a, SMT
<1>8c. PICK v : v = currentTerm[p]  OBVIOUS
<1>8d. v \in Nat /\ v <= currentTerm[p]  BY <1>8a, <1>8b, <1>8c
<1>8e. PastStageEntries(p, v)' = PastStageEntries(p, v)  BY <1>P, <1>R, <1>8d, PastStable
<1>8. PastStageEntries(p, currentTerm[p])' = PastStageEntries(p, currentTerm[p])  BY <1>7, <1>8c, <1>8e DEF PastStageEntries
<1>9. <<p, currentTerm[p], log[p]>> \in hb  BY <1>7, <1>0 DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, H2
<1>10. CASE votedFor[p] = p  BY <1>10, <1>7, <1>8 DEF AUX
<1>11. CASE votedFor[p] # p
  <2>1. votedFor' # votedFor  BY <1>11
  <2>2. CASE \E i \in Server : Timeout(i)
    <3>1. PICK i \in Server : Timeout(i)  BY <2>2
    <3>2. currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1] /\ votedFor' = [votedFor EXCEPT ![i] = Nil]  BY <3>1 DEF Timeout
    <3>3. i = p  BY <3>2, <1>11, <1>0 DEF TypeOK
    <3> QED BY <3>2, <3>3, <1>7, <1>5, <1>0 DEF TypeOK
  <2>3. CASE \E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m)
    <3>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : UpdateTerm(i, j, m)  BY <2>3
    <3>2. votedFor' = [votedFor EXCEPT ![i] = Nil] /\ state' = [state EXCEPT ![i] = Follower]  BY <3>1 DEF UpdateTerm
    <3>3. i = p  BY <3>2, <1>11, <1>0 DEF TypeOK
    <3> QED BY <3>2, <3>3, StateAssm, <1>0 DEF TypeOK
  <2>4. CASE \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = RequestVoteRequest /\ m.mdest = i /\ m.msource = j /\ HandleRequestVoteRequest(i, j, m)
    <3>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : m.mtype = RequestVoteRequest /\ m.mdest = i /\ m.msource = j /\ HandleRequestVoteRequest(i, j, m)  BY <2>4
    <3>2. \/ (m.mterm = currentTerm[i] /\ votedFor' = [votedFor EXCEPT ![i] = j])
          \/ UNCHANGED votedFor
      BY <3>1 DEF HandleRequestVoteRequest
    <3>3. i = p /\ j = p /\ m.mterm = currentTerm[i]
      <4>1. votedFor' = [votedFor EXCEPT ![i] = j] /\ m.mterm = currentTerm[i]  BY <3>2, <2>1
      <4> QED BY <4>1, <1>11, <1>0, <1>6 DEF TypeOK
    <3>4. PICK a \in hc : a[1] = m.msource /\ a[2] = m.mterm  BY <3>1 DEF R16, R15, R14, RQB, RQ1
    <3> QED BY <3>3, <3>1, <3>4, <1>7, <1>9 DEF R16, R15, R14, R13, HCB, HC5
  <2>5. CASE \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = RequestLeadershipRequest /\ m.mdest = i /\ m.msource = j /\ HandleRequestLeadershipRequest(i, j, m)
    <3>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : m.mtype = RequestLeadershipRequest /\ m.mdest = i /\ m.msource = j /\ HandleRequestLeadershipRequest(i, j, m)  BY <2>5
    <3>2. \/ (CanVoteForProleptor(i, j, m.mterm) /\ IsLastLogReadyForNewStage(m.mlastLog, PastStageEntries(i, m.mterm)) /\ votedFor' = [votedFor EXCEPT ![i] = j])
          \/ UNCHANGED votedFor
      BY <3>1 DEF HandleRequestLeadershipRequest
    <3>3. CanVoteForProleptor(i, j, m.mterm) /\ IsLastLogReadyForNewStage(m.mlastLog, PastStageEntries(i, m.mterm)) /\ votedFor' = [votedFor EXCEPT ![i] = j]
      BY <3>2, <2>1
    <3>4. i = p /\ j = p  BY <3>3, <1>11, <1>0, <1>6 DEF TypeOK
    <3>5. m.mterm = currentTerm[p]  BY <3>3, <3>4 DEF CanVoteForProleptor
    <3>6. PICK a \in hb : a[1] = m.msource /\ a[2] = m.mterm /\ m.mlastLog = LastLog(a[3])  BY <3>1 DEF R16, R15, R14, RQB, RQ2
    <3>7. a = <<p, currentTerm[p], log[p]>>
      BY <3>6, <3>4, <3>5, <3>1, <1>9, <1>0 DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, H3
    <3>8. \A s2 \in PastStageEntries(p, currentTerm[p]) : LastLog(log[p]) \succeq LastLogIfCanonicalized(s2)
      BY <3>3, <3>4, <3>5, <3>6, <3>7 DEF IsLastLogReadyForNewStage
    <3> QED BY <3>8, <1>7, <1>8
  <2>6. CASE \E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j /\ HandleAppendStageEntriesRequest(i, j, m)
    <3>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j /\ HandleAppendStageEntriesRequest(i, j, m)  BY <2>6
    <3>2. \/ (votedFor' = [votedFor EXCEPT ![i] = j] /\ ASEAcc(i, j, m))
          \/ UNCHANGED votedFor
      BY <3>1 DEF HandleAppendStageEntriesRequest, ASEAcc
    <3>3. votedFor' = [votedFor EXCEPT ![i] = j] /\ ASEAcc(i, j, m)  BY <3>2, <2>1
    <3>4. i = p /\ j = p  BY <3>3, <1>11, <1>0, <1>6 DEF TypeOK
    <3>5. m.msource # m.mdest  BY <3>1 DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, JB, JB2, JB2one
    <3> QED BY <3>1, <3>4, <3>5
  <2> QED BY <1>2, <2>1, <2>2, <2>3, <2>4, <2>5, <2>6 DEF VFC
<1> QED BY <1>10, <1>11

THEOREM GFB3Init == UInit => GFB3
<1> SUFFICES ASSUME UInit PROVE GFB3  OBVIOUS
<1>1. stageEntries = [i \in Server |-> {}]  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitStageVars
<1> QED BY <1>1 DEF GFB3

THEOREM GFB3Step ==
  ASSUME R16, GFB3, AUX, UNext
  PROVE  GFB3'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>R. R13  BY DEF R16, R15, R14
<1>0. TypeOK /\ Inv /\ IT /\ JB /\ KB  BY DEF R16, R15, R14, R13, R12, R11, R10, R9, B7
<1>1. SStepCases  BY <1>P, <1>0, SStep
<1>4. hb \subseteq hb'  BY <1>T DEF TNext, SNext, RNext, QNext
<1>5. DOMAIN stageEntries = Server  BY <1>0 DEF IT, ITb, I0
<1>6. \A k \in Server : \A e \in stageEntries[k] : e.term \in Nat /\ e.term <= currentTerm[k]
  BY <1>0 DEF IT, ITb, I3, StgOK, KB, K1
<1>7. \A k \in Server : currentTerm[k] \in Nat  BY <1>0 DEF TypeOK
<1> SUFFICES ASSUME NEW p \in Server, NEW s \in stageEntries'[p], ProleptorOf(s.term) = p
             PROVE  \E b \in hb' : /\ b[1] = p /\ b[2] = s.term
                     /\ \A s2 \in PastStageEntries(p, s.term)' : LastLog(b[3]) \succeq LastLogIfCanonicalized(s2)
  BY DEF GFB3
<1>8. CASE s \in stageEntries[p]
  <2>1. PICK b \in hb : b[1] = p /\ b[2] = s.term /\ \A s2 \in PastStageEntries(p, s.term) : LastLog(b[3]) \succeq LastLogIfCanonicalized(s2)
    BY <1>8 DEF GFB3
  <2>2. s.term \in Nat /\ s.term <= currentTerm[p]  BY <1>8, <1>6
  <2>3. PastStageEntries(p, s.term)' = PastStageEntries(p, s.term)  BY <1>P, <1>R, <2>2, <1>7, PastStable
  <2> QED BY <2>1, <2>3, <1>4
<1>9. CASE s \notin stageEntries[p]
  <2>1. CASE stageEntries' = stageEntries  BY <2>1, <1>9
  <2>2. CASE \E i \in Server, v \in Value :
         /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
    <3>1. PICK i \in Server, v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\
            stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <2>2
    <3>2. p = i /\ s.term = currentTerm[i]
      <4>1. CASE p # i  BY <4>1, <3>1, <1>9, <1>5
      <4>2. CASE p = i
        <5>1. s = [term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]
          BY <3>1, <4>2, <1>9, <1>5
        <5> QED BY <5>1, <4>2
      <4> QED BY <4>1, <4>2
    <3>3. <<i, currentTerm[i], log[i]>> \in hb  BY <3>1 DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, HB, H2
    <3>4. \A s2 \in PastStageEntries(i, currentTerm[i]) : LastLog(log[i]) \succeq LastLogIfCanonicalized(s2)
      BY <3>1 DEF AUX
    <3>5. currentTerm[i] \in Nat /\ currentTerm[i] <= currentTerm[i]  BY <1>7, SMT
    <3>6. PICK t0 : t0 = currentTerm[i]  OBVIOUS
    <3>7. PastStageEntries(i, t0)' = PastStageEntries(i, t0)  BY <1>P, <1>R, <3>5, <3>6, PastStable
    <3>8. PastStageEntries(p, s.term)' = PastStageEntries(i, currentTerm[i])
      BY <3>2, <3>6, <3>7
    <3>9. <<i, currentTerm[i], log[i]>> \in hb'  BY <3>3, <1>4
    <3> QED BY <3>2, <3>4, <3>8, <3>9
  <2>3. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>
    <3>1. PICK i \in Server, j \in Server, m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
      BY <2>3
    <3>2. p = i /\ s = m.mentry  BY <3>1, <1>9, <1>5
    <3>3. m.mentry.term = m.mterm /\ m.msource # m.mdest
      BY <3>1 DEF R16, R15, R14, R13, R12, R11, R10, R9, B7, JB, JB2, JB2one
    <3>4. ProleptorOf(m.mterm) = j  BY <3>1 DEF ASEAcc, CanVoteForProleptor
    <3> QED BY <3>1, <3>2, <3>3, <3>4
  <2>4. stageEntries' = stageEntries \/ (\E i \in Server, v \in Value :
         /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
                {[term |-> currentTerm[i], seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                  baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}])
       \/ (\E i \in Server, j \in Server : \E m \in DOMAIN messages :
         /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
         /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
         /\ votedFor' = [votedFor EXCEPT ![i] = j]
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
         /\ UNCHANGED <<state, currentTerm, log>>)
    BY <1>1 DEF SStepCases
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1> QED BY <1>8, <1>9

THEOREM FactGFc == USpec => [](R16 /\ GFB1 /\ GFB2 /\ GFB3)
<1>1. USpec => [](R16 /\ GFB1 /\ GFB2)  BY FactGFc12
<1>2. UInit => AUX /\ GFB3  BY AUXInit, GFB3Init
<1>3. R16 /\ AUX /\ GFB3 /\ [UNext]_UVars => AUX' /\ GFB3'
  <2> SUFFICES ASSUME R16, AUX, GFB3, [UNext]_UVars PROVE AUX' /\ GFB3'  OBVIOUS
  <2>1. CASE UNext  BY <2>1, AUXStep, GFB3Step
  <2>2. CASE UNCHANGED UVars
    <3>1. UNCHANGED <<state, votedFor, log, currentTerm, stageEntries, hb>>
      BY <2>2 DEF UVars, vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF AUX, GFB3, PastStageEntries
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF USpec, UVars

=============================================================================
