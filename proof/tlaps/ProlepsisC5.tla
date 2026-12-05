------------------------------ MODULE ProlepsisC5 ------------------------------
(***************************************************************************)
(* Commit part, step 5: AppendEntries requests (prevLogIndex <= Len(mlog), *)
(* at most one entry), leader nextIndex bound, and acknowledgements:       *)
(* every successful response is backed by a leader log and the sender's    *)
(* log agrees with it up to mmatchIndex.                                   *)
(***************************************************************************)
EXTENDS ProlepsisC4

AEC4(m) == \E i \in Server, j \in Server :
     /\ state[i] = Leader /\ m.msource = i /\ m.mterm = currentTerm[i] /\ m.mlog = log[i]
     /\ m.mprevLogIndex = nextIndex[i][j] - 1
     /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
     /\ m.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0
NewAE4 == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ m.mtype # AppendEntriesRequest \/ AEC4(m)

LEMMA NCPres ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : m.mtype # AppendEntriesRequest
  PROVE  NewAE4
BY DEF NewAE4

LEMMA NCRestart == ASSUME NEW i \in Server, Restart(i) PROVE NewAE4
BY NCPres DEF Restart

LEMMA NCTimeout == ASSUME NEW i \in Server, Timeout(i) PROVE NewAE4
BY NCPres DEF Timeout

LEMMA NCRequestVote == ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j) PROVE NewAE4
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest  BY DEF RequestVote
<1> QED BY <1>1, SendDomain, NCPres, MsgDistinct

LEMMA NCRequestLeadership == ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j) PROVE NewAE4
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest  BY DEF RequestLeadership
<1> QED BY <1>1, SendDomain, NCPres, MsgDistinct

LEMMA NCAppendStageEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j) PROVE NewAE4
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest  BY DEF AppendStageEntries
<1> QED BY <1>1, SendDomain, NCPres, MsgDistinct

LEMMA NCAppendEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j) PROVE NewAE4
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ AEC4(m)
  <2>1. PICK mm : Send(mm) /\ mm.mtype = AppendEntriesRequest /\ mm.mlog = log[i]
         /\ mm.mterm = currentTerm[i] /\ mm.msource = i /\ state[i] = Leader
         /\ mm.mprevLogIndex = nextIndex[i][j] - 1
         /\ mm.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
         /\ mm.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0
    BY DEF AppendEntries
  <2>2. AEC4(mm)  BY <2>1 DEF AEC4
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, SendDomain DEF NewAE4

LEMMA NCAdvance == ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE NewAE4
BY NCPres DEF AdvanceCommitIndex

LEMMA NCBecomeLeader == ASSUME NEW i \in Server, BecomeLeader(i) PROVE NewAE4
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, NCPres DEF StartLeadership
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, NCPres DEF StartLeadership
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA NCClientRequest == ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE NewAE4
BY NCPres DEF ClientRequest

LEMMA NCDuplicate == ASSUME NEW m \in DOMAIN messages, DuplicateMessage(m) PROVE NewAE4
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1> QED BY <1>1 DEF NewAE4

LEMMA NCDrop == ASSUME NEW m \in DOMAIN messages, DropMessage(m) PROVE NewAE4
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, NCPres

LEMMA NCDropStale == ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m) PROVE NewAE4
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, NCPres

LEMMA NCUpdateTerm == ASSUME NEW i, NEW j, NEW m, UpdateTerm(i, j, m) PROVE NewAE4
BY NCPres DEF UpdateTerm

LEMMA NCHandleRVReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m) PROVE NewAE4
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse  BY DEF HandleRequestVoteRequest
<1> QED BY <1>1, ReplyDomain, NCPres, MsgDistinct

LEMMA NCHandleRVResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m) PROVE NewAE4
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1> QED BY <1>1, NCPres

LEMMA NCHandleRLReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m) PROVE NewAE4
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
<1> QED BY <1>1, ReplyDomain, NCPres, MsgDistinct

LEMMA NCHandleRLResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m) PROVE NewAE4
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, NCPres

LEMMA NCHandleAEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m) PROVE NewAE4
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, NCPres

LEMMA NCHandleASEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m) PROVE NewAE4
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, NCPres

LEMMA NCHandleASEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m) PROVE NewAE4
<1>1. \/ Discard(m) \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  BY DEF HandleAppendStageEntriesRequest
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, NCPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NCPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3

LEMMA NCHandleAEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m) PROVE NewAE4
<1>1. \/ UNCHANGED messages
      \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2> DEFINE r1 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                    mmatchIndex |-> 0, msource |-> i, mdest |-> j]
  <2> DEFINE r2 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
  <2>1. \/ Reply(r1, m) \/ Reply(r2, m) \/ UNCHANGED messages
    BY DEF HandleAppendEntriesRequest
  <2> QED BY <2>1 DEF r1, r2
<1>2. CASE UNCHANGED messages  BY <1>2, NCPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NCPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3


THEOREM NewAE4Thm == TypeOK /\ IT /\ PNext => NewAE4
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE NewAE4  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, NCRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, NCTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, NCRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, NCRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, NCBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, NCClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, NCAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, NCAdvance
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, NCAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, NCDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, NCDrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleRLResp
  <2>11. HandleAppendEntriesRequest(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleAEResp
  <2>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => NewAE4  BY <2>2, NCHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13





THEOREM NICls == TypeOK /\ IT /\ PNext => (nextIndex' = nextIndex \/ (\E i \in Server : Restart(i)) \/ (\E i \in Server : BecomeLeader(i)) \/ (\E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesResponse(i, j, m)))
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE nextIndex' = nextIndex \/ (\E i \in Server : Restart(i)) \/ (\E i \in Server : BecomeLeader(i)) \/ (\E i, j \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j /\ HandleAppendEntriesResponse(i, j, m))  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2
<1>3. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>3
  <2> QED BY <2>1 DEF Timeout, leaderVars
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, leaderVars
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, leaderVars
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2> QED BY <2>1 DEF ClientRequest, leaderVars
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, leaderVars
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, leaderVars
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, leaderVars
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, leaderVars
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, leaderVars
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF UpdateTerm, leaderVars
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF HandleRequestVoteRequest, leaderVars
  <2>6. HandleRequestVoteResponse(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF HandleRequestVoteResponse, leaderVars
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF DropStaleResponse, leaderVars
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF HandleRequestLeadershipRequest, leaderVars
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF HandleRequestLeadershipResponse, leaderVars
  <2>10. HandleAppendEntriesRequest(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF HandleAppendEntriesRequest, leaderVars
  <2>11. m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(m.mdest, m.msource, m) => (\E i, j \in Server : \E mm \in DOMAIN messages : mm.mtype = AppendEntriesResponse /\ mm.mdest = i /\ mm.msource = j /\ HandleAppendEntriesResponse(i, j, mm))
    <3> SUFFICES ASSUME m.mtype = AppendEntriesResponse, HandleAppendEntriesResponse(m.mdest, m.msource, m) PROVE \E i, j \in Server : \E mm \in DOMAIN messages : mm.mtype = AppendEntriesResponse /\ mm.mdest = i /\ mm.msource = j /\ HandleAppendEntriesResponse(i, j, mm)  OBVIOUS
    <3> USE <2>1, <2>2
    <3> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
    <3> QED OBVIOUS
  <2>12. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF HandleAppendStageEntriesRequest, leaderVars
  <2>13. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => nextIndex' = nextIndex  BY DEF HandleAppendStageEntriesResponse, leaderVars
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13



R14 == R13 /\ RQB

NI == \A i \in Server : state[i] = Leader => \A j \in Server : nextIndex[i][j] <= Len(log[i]) + 1
AE2 == \A m \in DOMAIN messages : m.mtype = AppendEntriesRequest =>
         /\ m.mprevLogIndex \in Nat /\ m.mprevLogIndex <= Len(m.mlog) /\ Len(m.mentries) <= 1
         /\ (m.mentries # << >> => m.mprevLogIndex + 1 <= Len(m.mlog))
         /\ (m.mprevLogIndex > 0 => m.mprevLogTerm = m.mlog[m.mprevLogIndex].term)
AK == \A r \in hm : (r.mtype = AppendEntriesResponse /\ r.msuccess) =>
        /\ r.msource \in Server /\ r.mmatchIndex \in Nat
        /\ \E Lr : /\ <<r.mterm, Lr>> \in hl /\ r.mmatchIndex <= Len(Lr)
                   /\ \E l : <<r.msource, r.mterm, l>> \in htl /\ PreP(Lr, r.mmatchIndex, l)
        /\ \E e \in elections : e.eterm = r.mterm /\ e.eleader = r.mdest
AB5 == NI /\ AE2 /\ AK

THEOREM AB5Init == TInit => AB5
<1> SUFFICES ASSUME TInit PROVE AB5  OBVIOUS
<1>1. DOMAIN messages = {} /\ hm = {}  BY DEF TInit, SInit, RInit, QInit, PInit, Init
<1>2. state = [i \in Server |-> Follower]  BY DEF TInit, SInit, RInit, QInit, PInit, Init, InitServerVars
<1> QED BY <1>1, <1>2, StateAssm DEF AB5, NI, AE2, AK


LEMMA SubE ==
  ASSUME NEW l, NEW a \in Nat, NEW b \in Nat, Typed(l), a >= 1, b <= Len(l)
  PROVE  /\ Typed(SubSeq(l, a, b))
         /\ Len(SubSeq(l, a, b)) = (IF a <= b THEN b - a + 1 ELSE 0)
         /\ \A k \in 1..(b - a + 1) : SubSeq(l, a, b)[k] = l[a + k - 1]
BY TypedSubSeq

THEOREM AB5Step ==
  ASSUME R14, AB5, TNext
  PROVE  AB5'
<1>P. RNext /\ PNext  BY DEF TNext, SNext, RNext, QNext
<1>PN. PNext  BY <1>P
<1>0. TypeOK' /\ Inv'  BY <1>P, StepInv DEF R14, R13, R12, R11, R10, R9, B7
<1>0a. IT'  BY <1>P, ITStep DEF R14, R13, R12, R11, R10, R9, B7
<1>0b. NewAE4 /\ NewSh  BY <1>PN, NewAE4Thm, NewShThm DEF R14, R13, R12, R11, R10, R9, B7
<1>0c. hl \subseteq hl' /\ htl \subseteq htl' /\ hm \subseteq hm'  BY <1>P DEF TNext, SNext, RNext
<1>0d. elections \subseteq elections'  BY <1>P, ElecMono DEF R14, R13, R12, R11, R10, R9, B7
<1>0e. \A m : m \in hm' <=> (m \in hm \/ m \in DOMAIN messages')  BY DEF TNext, SNext
<1>1. AE2'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesRequest
               PROVE  /\ m.mprevLogIndex \in Nat /\ m.mprevLogIndex <= Len(m.mlog) /\ Len(m.mentries) <= 1
                      /\ (m.mentries # << >> => m.mprevLogIndex + 1 <= Len(m.mlog))
                      /\ (m.mprevLogIndex > 0 => m.mprevLogTerm = m.mlog[m.mprevLogIndex].term)
    BY DEF AE2
  <2>1. CASE m \in DOMAIN messages  BY <2>1 DEF AB5, AE2
  <2>2. CASE m \notin DOMAIN messages
    <3>1. AEC4(m)  BY <2>2, <1>0b DEF NewAE4
    <3>2. PICK i \in Server, j \in Server : /\ state[i] = Leader /\ m.msource = i /\ m.mterm = currentTerm[i] /\ m.mlog = log[i]
              /\ m.mprevLogIndex = nextIndex[i][j] - 1
              /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
              /\ m.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0
      BY <3>1 DEF AEC4
    <3>3. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1 /\ nextIndex[i][j] <= Len(log[i]) + 1 /\ Typed(log[i])
      BY <3>2 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I0, I1, I2, AB5, NI
    <3>4. Len(log[i]) \in Nat  BY <3>3, TypedLen
    <3>5. Min({Len(log[i]), nextIndex[i][j]}) \in Nat /\ Min({Len(log[i]), nextIndex[i][j]}) <= Len(log[i])
          /\ Min({Len(log[i]), nextIndex[i][j]}) <= nextIndex[i][j]
      BY <3>3, <3>4, MinTwo
    <3>5a. PICK ll0, a0, b0 : ll0 = log[i] /\ a0 = nextIndex[i][j] /\ b0 = Min({Len(log[i]), nextIndex[i][j]})  OBVIOUS
    <3>5b. m.mentries = SubSeq(ll0, a0, b0) /\ a0 \in Nat /\ b0 \in Nat /\ a0 >= 1 /\ b0 <= Len(ll0) /\ Typed(ll0)
      BY <3>2, <3>3, <3>5, <3>5a
    <3>5c1. a0 \in Nat  BY <3>5b
    <3>5c2. b0 \in Nat  BY <3>5b
    <3>5c3. a0 >= 1  BY <3>5b
    <3>5c4. b0 <= Len(ll0)  BY <3>5b
    <3>5c5. Typed(ll0)  BY <3>5b
    <3>6x. Typed(SubSeq(ll0, a0, b0)) /\ Len(SubSeq(ll0, a0, b0)) = (IF a0 <= b0 THEN b0 - a0 + 1 ELSE 0)
      /\ \A k \in 1..(b0 - a0 + 1) : SubSeq(ll0, a0, b0)[k] = ll0[a0 + k - 1]
      BY <3>5c1, <3>5c2, <3>5c3, <3>5c4, <3>5c5, SubE
    <3>6. Typed(m.mentries) /\ Len(m.mentries) = (IF a0 <= b0 THEN b0 - a0 + 1 ELSE 0)
      /\ \A k \in 1..(b0 - a0 + 1) : m.mentries[k] = ll0[a0 + k - 1]
      <4>1. PICK me : me = m.mentries  OBVIOUS
      <4>2. me = SubSeq(ll0, a0, b0)  BY <3>5b, <4>1
      <4>3. Typed(me) /\ Len(me) = (IF a0 <= b0 THEN b0 - a0 + 1 ELSE 0)
            /\ \A k \in 1..(b0 - a0 + 1) : me[k] = ll0[a0 + k - 1]
        BY <4>2, <3>6x
      <4>4. Typed(m.mentries) /\ Len(m.mentries) = (IF a0 <= b0 THEN b0 - a0 + 1 ELSE 0)
            /\ \A k \in 1..(b0 - a0 + 1) : m.mentries[k] = ll0[a0 + k - 1]
        BY <4>1, <4>3
      <4> QED BY <4>4
    <3>7. Len(m.mentries) <= 1 /\ (m.mentries # << >> => a0 <= b0)
      <4>1. Len(m.mentries) \in Nat  BY <3>6, TypedLen
      <4>2. PICK S : m.mentries \in Seq(S)  BY <3>6 DEF Typed, IsSeq
      <4>3. a0 <= Len(ll0) + 1 /\ b0 <= a0  BY <3>5a, <3>3, <3>5, MinTwo
      <4> QED BY <3>6, <3>5b, <4>1, <4>2, <4>3, EmptySeq, SMT
    <3>8. m.mprevLogIndex + 1 = nextIndex[i][j] /\ m.mprevLogIndex \in Nat  BY <3>2, <3>3, SMT
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>5a, <3>5b, <3>6, <3>7, <3>8, SMT
  <2> QED BY <2>1, <2>2
<1>2. AK'
  <2> SUFFICES ASSUME NEW r \in hm', r.mtype = AppendEntriesResponse, r.msuccess
               PROVE  /\ r.msource \in Server /\ r.mmatchIndex \in Nat
                      /\ \E Lr : /\ <<r.mterm, Lr>> \in hl' /\ r.mmatchIndex <= Len(Lr)
                                 /\ \E l : <<r.msource, r.mterm, l>> \in htl' /\ PreP(Lr, r.mmatchIndex, l)
                      /\ \E e \in elections' : e.eterm = r.mterm /\ e.eleader = r.mdest
    BY DEF AK
  <2>1. CASE r \in hm
    <3>1. r.msource \in Server /\ r.mmatchIndex \in Nat /\ (\E Lr : /\ <<r.mterm, Lr>> \in hl /\ r.mmatchIndex <= Len(Lr)
              /\ \E l : <<r.msource, r.mterm, l>> \in htl /\ PreP(Lr, r.mmatchIndex, l))
          /\ \E e \in elections : e.eterm = r.mterm /\ e.eleader = r.mdest
      BY <2>1 DEF AB5, AK
    <3>2. PICK Lr : <<r.mterm, Lr>> \in hl /\ r.mmatchIndex <= Len(Lr)
                    /\ \E l : <<r.msource, r.mterm, l>> \in htl /\ PreP(Lr, r.mmatchIndex, l)  BY <3>1
    <3>3. PICK l : <<r.msource, r.mterm, l>> \in htl /\ PreP(Lr, r.mmatchIndex, l)  BY <3>2
    <3> QED BY <3>1, <3>2, <3>3, <1>0c, <1>0d
  <2>2. CASE r \notin hm
    <3>1. r \in DOMAIN messages' /\ r \notin DOMAIN messages  BY <2>2, <1>0e DEF R14, R13, R12, GA, G1a
    <3>2. Sh(r)  BY <3>1, <1>0b DEF NewSh
    <3>3. PICK i \in Server : \E req \in DOMAIN messages :
            /\ req.mtype = AppendEntriesRequest /\ r.msource = i /\ r.mdest = req.msource
            /\ r.mterm = currentTerm[i] /\ req.mterm = currentTerm[i] /\ state[i] = Follower
            /\ AELogOk(i, req) /\ r.mmatchIndex = req.mprevLogIndex + Len(req.mentries)
            /\ (req.mentries # << >> =>
                  /\ Len(log[i]) >= req.mprevLogIndex + 1
                  /\ log[i][req.mprevLogIndex + 1].term = req.mentries[1].term)
      BY <3>2 DEF Sh
    <3>4. PICK req \in DOMAIN messages :
            /\ req.mtype = AppendEntriesRequest /\ r.msource = i /\ r.mdest = req.msource
            /\ r.mterm = currentTerm[i] /\ req.mterm = currentTerm[i] /\ state[i] = Follower
            /\ AELogOk(i, req) /\ r.mmatchIndex = req.mprevLogIndex + Len(req.mentries)
            /\ (req.mentries # << >> =>
                  /\ Len(log[i]) >= req.mprevLogIndex + 1
                  /\ log[i][req.mprevLogIndex + 1].term = req.mentries[1].term)
      BY <3>3
    <3>5. <<req.mterm, req.mlog>> \in hl /\ (\E e \in elections : e.eterm = req.mterm /\ e.eleader = req.msource)
      BY <3>4 DEF R14, R13, R12, GA, G2
    <3>6. req.mprevLogIndex \in Nat /\ req.mprevLogIndex <= Len(req.mlog) /\ Len(req.mentries) <= 1
          /\ (req.mentries # << >> => req.mprevLogIndex + 1 <= Len(req.mlog))
          /\ (req.mprevLogIndex > 0 => req.mprevLogTerm = req.mlog[req.mprevLogIndex].term)
      BY <3>4 DEF AB5, AE2
    <3>7. PICK ll : ll = log[i]  OBVIOUS
    <3>8. PICK Lr : Lr = req.mlog  OBVIOUS
    <3>9. ll \in AL /\ Lr \in AL /\ Typed(ll) /\ Typed(Lr)
      BY <3>4, <3>7, <3>8 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I1, I6, MTy, AL, X1, X1d
    <3>9a. Typed(req.mentries)  BY <3>4 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I6, MTy
    <3>10. Len(req.mentries) \in Nat /\ Len(ll) \in Nat /\ Len(Lr) \in Nat
      BY <3>9, <3>9a, TypedLen
    <3>10a. req.mentries # << >> => Len(req.mentries) = 1
      <4> SUFFICES ASSUME req.mentries # << >> PROVE Len(req.mentries) = 1  OBVIOUS
      <4>1. PICK S : req.mentries \in Seq(S)  BY <3>9a DEF Typed, IsSeq
      <4>2. Len(req.mentries) >= 1  BY <4>1, EmptySeq, <3>10
      <4> QED BY <4>2, <3>6, <3>10, SMT
    <3>10b. req.mentries = << >> => Len(req.mentries) = 0  BY EmptySeq
    <3>11. r.mmatchIndex \in Nat /\ r.mmatchIndex <= Len(Lr)
      <4>1. CASE req.mentries = << >>  BY <4>1, <3>4, <3>6, <3>8, <3>10b, SMT
      <4>2. CASE req.mentries # << >>
        <5>1. PICK S : req.mentries \in Seq(S)  BY <3>4 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I6, MTy, Typed, IsSeq
        <5>2. Len(req.mentries) >= 1  BY <5>1, <4>2, EmptySeq, <3>10
        <5> QED BY <5>2, <3>6, <3>8, <3>4, <3>10, <4>2, SMT
      <4> QED BY <4>1, <4>2
    <3>12. PreP(Lr, r.mmatchIndex, ll)
      <4>1. r.mmatchIndex <= Len(ll)
        <5>1. CASE req.mentries = << >>
          <6>1. req.mprevLogIndex = 0 \/ (req.mprevLogIndex > 0 /\ req.mprevLogIndex <= Len(log[i]))  BY <3>4 DEF AELogOk
          <6> QED BY <6>1, <5>1, <3>4, <3>7, <3>10, <3>6 DEF R14, R13, R12, R11, R10, R9, B7, TypeOK
        <5>2. CASE req.mentries # << >>
          <6>1. Len(req.mentries) = 1  BY <5>2, <3>10a
          <6> QED BY <5>2, <6>1, <3>4, <3>7, <3>6, SMT
        <5> QED BY <5>1, <5>2
      <4>2. \A k \in 1..r.mmatchIndex : Lr[k] = ll[k]
        <5>1. CASE r.mmatchIndex = 0  BY <5>1
        <5>2. CASE r.mmatchIndex # 0
          <6>1. PICK xx \in Nat : xx = r.mmatchIndex /\ xx >= 1  BY <5>2, <3>11, SMT
          <6>2. Lr[xx].term = ll[xx].term
            <7>1. CASE req.mentries = << >>
              <8>1. xx = req.mprevLogIndex  BY <7>1, <6>1, <3>4, <3>6, <3>10b, SMT
              <8>2. req.mprevLogIndex > 0 /\ req.mprevLogIndex <= Len(log[i]) /\ req.mprevLogTerm = log[i][req.mprevLogIndex].term
                BY <8>1, <6>1, <3>4 DEF AELogOk
              <8>3. req.mprevLogTerm = req.mlog[req.mprevLogIndex].term  BY <8>1, <8>2, <3>6
              <8> QED BY <8>1, <8>2, <8>3, <3>7, <3>8
            <7>2. CASE req.mentries # << >>
              <8>1. Len(req.mentries) = 1  BY <7>2, <3>10a
              <8>2. xx = req.mprevLogIndex + 1  BY <8>1, <6>1, <3>4
              <8>3. req.mentries[1] = req.mlog[req.mprevLogIndex + 1]
                BY <7>2, <3>4 DEF R14, R13, R12, R11, R10, R9, B7, MB, M2, M2one
              <8>4. log[i][req.mprevLogIndex + 1].term = req.mentries[1].term  BY <7>2, <3>4
              <8> QED BY <8>2, <8>3, <8>4, <3>7, <3>8
            <7> QED BY <7>1, <7>2
          <6>3. xx <= Len(ll) /\ xx <= Len(Lr)  BY <6>1, <3>11, <4>1, SMT
          <6>4. \A k \in 1..xx : ll[k] = Lr[k]  BY <3>9, <6>1, <6>2, <6>3, LMCor DEF R14, R13, R12, R11
          <6> QED BY <6>1, <6>4
        <5> QED BY <5>1, <5>2
      <4> QED BY <4>1, <4>2 DEF PreP
    <3>13. <<r.msource, r.mterm, ll>> \in htl'  BY <3>4, <3>7 DEF R14, R13, R12, GA, G1b, TNext, SNext
    <3>14. <<r.mterm, Lr>> \in hl'  BY <3>4, <3>5, <3>8, <1>0c
    <3>15. \E e \in elections' : e.eterm = r.mterm /\ e.eleader = r.mdest  BY <3>5, <3>4, <1>0d
    <3> QED BY <3>4, <3>11, <3>12, <3>13, <3>14, <3>15, <3>7 DEF R14, R13, R12, R11, R10, R9, B7, TypeOK
  <2> QED BY <2>1, <2>2
<1>3. NI'
  <2> SUFFICES ASSUME NEW k \in Server, state'[k] = Leader, NEW j \in Server
               PROVE  nextIndex'[k][j] <= Len(log'[k]) + 1
    BY DEF NI
  <2>0. TypeOK /\ IT  BY DEF R14, R13, R12, R11, R10, R9, B7
  <2>1. LCases  BY <2>0, <1>PN, LCasesThm
  <2>2. StepL  BY <2>0, <1>PN, LeaderAppendOnlyStep
  <2>3. nextIndex \in [Server -> [Server -> Nat]] /\ \A a, b \in Server : nextIndex[a][b] >= 1 /\ Typed(log[k])
    BY <2>0 DEF IT, ITb, I0, I1, I2
  <2>3a. Typed(log'[k])  BY <1>0a DEF IT, ITb, I0, I1, I2
  <2>3b. DOMAIN state = Server /\ DOMAIN log = Server /\ DOMAIN nextIndex = Server  BY <2>0 DEF IT, ITb, I0, TypeOK
  <2>4. CASE state[k] = Leader
    <3>1. Pre(log[k], log'[k])
      <4>1. state[k] = Leader /\ Pre(log[k], log'[k]) \/ (state[k] \in {Candidate, Proleptor})  BY <2>2, <2>4 DEF StepL
      <4> QED BY <4>1, <2>4, StateAssm
    <3>2. Len(log[k]) <= Len(log'[k])  BY <3>1 DEF Pre
    <3>3. nextIndex[k][j] <= Len(log[k]) + 1  BY <2>4 DEF R14, AB5, NI
    <3>4. CASE nextIndex'[k][j] = nextIndex[k][j]
      <4>1. Len(log[k]) \in Nat /\ Len(log'[k]) \in Nat  BY <2>3, <2>3a, TypedLen
      <4> QED BY <3>2, <3>3, <3>4, <4>1, <2>3, SMT
    <3>5. CASE nextIndex'[k][j] # nextIndex[k][j]
      <4>1. nextIndex' = nextIndex \/ (\E i \in Server : Restart(i)) \/ (\E i \in Server : BecomeLeader(i)) \/ (\E i, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j0 /\ HandleAppendEntriesResponse(i, j0, m))
        BY <2>0, <1>PN, NICls
      <4>2. CASE \E i \in Server : Restart(i)
        <5>1. PICK i \in Server : Restart(i)  BY <4>2
        <5>2. state' = [state EXCEPT ![i] = Follower] /\ nextIndex' = [nextIndex EXCEPT ![i] = [jj \in Server |-> 1]]
          BY <5>1 DEF Restart
        <5>3. k # i  BY <5>2, <2>4, <2>3b, StateAssm
        <5> QED BY <5>2, <5>3, <3>5, <2>3, <2>3b
      <4>3. CASE \E i \in Server : BecomeLeader(i)
        <5>1. PICK i \in Server : BecomeLeader(i)  BY <4>3
        <5>2. state[i] \in {Candidate, Proleptor} /\ (\E xlog : StartLeadership(i, xlog))  BY <5>1 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
        <5>3. PICK xlog : StartLeadership(i, xlog)  BY <5>2
        <5>4. nextIndex' = [nextIndex EXCEPT ![i] = [jj \in Server |-> Len(xlog) + 1]]  BY <5>3 DEF StartLeadership
        <5>5. k # i  BY <5>2, <2>4, StateAssm
        <5> QED BY <5>4, <5>5, <3>5, <2>3, <2>3b
      <4>4. CASE \E i, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j0 /\ HandleAppendEntriesResponse(i, j0, m)
        <5>1. PICK i \in Server, j0 \in Server : \E m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j0 /\ HandleAppendEntriesResponse(i, j0, m)  BY <4>4
        <5>2. PICK m \in DOMAIN messages : m.mtype = AppendEntriesResponse /\ m.mdest = i /\ m.msource = j0 /\ HandleAppendEntriesResponse(i, j0, m)  BY <5>1
        <5>3. m.mterm = currentTerm[i] /\ UNCHANGED <<serverVars, logVars>>  BY <5>2 DEF HandleAppendEntriesResponse
        <5>3a. state' = state /\ currentTerm' = currentTerm /\ log' = log  BY <5>3 DEF serverVars, logVars
        <5>4. ~(i = k /\ j0 = j) => nextIndex'[k][j] = nextIndex[k][j]
          <6> SUFFICES ASSUME ~(i = k /\ j0 = j) PROVE nextIndex'[k][j] = nextIndex[k][j]  OBVIOUS
          <6>1. nextIndex' = [nextIndex EXCEPT ![i][j0] = nextIndex'[i][j0]]  BY <5>2 DEF HandleAppendEntriesResponse
          <6> QED BY <6>1, <2>3, <2>3b
        <5>5. CASE i = k /\ j0 = j
          <6>1. CASE m.msuccess
            <7>1. nextIndex' = [nextIndex EXCEPT ![i][j0] = m.mmatchIndex + 1]  BY <5>2, <6>1 DEF HandleAppendEntriesResponse
            <7>2. m \in hm  BY <5>2 DEF R14, R13, R12, GA, G1a
            <7>3. PICK Lr : <<m.mterm, Lr>> \in hl /\ m.mmatchIndex <= Len(Lr) /\ m.mmatchIndex \in Nat
              BY <7>2, <5>2, <6>1 DEF R14, AB5, AK
            <7>4. Pre(Lr, log[k])  BY <7>3, <5>3, <5>5, <2>4 DEF R14, R13, R12, R11, R10, R9, HLB, L2
            <7>5. Len(Lr) <= Len(log[k])  BY <7>4 DEF Pre
            <7>6. nextIndex'[k][j] = m.mmatchIndex + 1  BY <7>1, <5>5, <2>3, <2>3b
            <7>6a. Typed(Lr)  BY <7>3 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I1, I6, AL, X1, X1b
            <7>7. Len(log[k]) \in Nat /\ Len(log'[k]) \in Nat /\ Len(Lr) \in Nat  BY <2>3, <2>3a, <7>6a, TypedLen
            <7> QED BY <7>3, <7>5, <7>6, <7>7, <3>2, SMT
          <6>2. CASE ~m.msuccess
            <7>1. nextIndex' = [nextIndex EXCEPT ![i][j0] = Max({nextIndex[i][j0] - 1, 1})]  BY <5>2, <6>2 DEF HandleAppendEntriesResponse
            <7>2. nextIndex[k][j] \in Nat /\ nextIndex[k][j] >= 1  BY <2>3
            <7>3. Max({nextIndex[k][j] - 1, 1}) <= nextIndex[k][j]  BY <7>2, MaxTwo
            <7>4. nextIndex'[k][j] = Max({nextIndex[k][j] - 1, 1})  BY <7>1, <5>5, <2>3, <2>3b
            <7>5. Len(log[k]) \in Nat /\ Len(log'[k]) \in Nat  BY <2>3, <2>3a, TypedLen
            <7>6. PICK mx : mx = Max({nextIndex[k][j] - 1, 1})  OBVIOUS
            <7>8. nextIndex'[k][j] <= nextIndex[k][j]  BY <7>3, <7>4, <7>6, <7>2, SMT
            <7>9. PICK a1, a0, l0, l1 : a1 = nextIndex'[k][j] /\ a0 = nextIndex[k][j] /\ l0 = Len(log[k]) /\ l1 = Len(log'[k])  OBVIOUS
            <7>9a. a1 \in Nat  BY <7>9, <1>0a DEF IT, ITb, I0
            <7>10. a0 \in Nat /\ l0 \in Nat /\ l1 \in Nat /\ a1 <= a0 /\ l0 <= l1 /\ a0 <= l0 + 1
              BY <7>9, <7>8, <3>2, <3>3, <7>5, <7>2, <7>4, <7>6, <2>3a, SMT
            <7> QED BY <7>9, <7>9a, <7>10, SMT
          <6> QED BY <6>1, <6>2
        <5> QED BY <5>4, <5>5, <3>5
      <4> QED BY <4>1, <4>2, <4>3, <4>4, <3>5
    <3> QED BY <3>4, <3>5
  <2>5. CASE state[k] # Leader
    <3>1. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
      <4>1. ~LFr  BY <2>5 DEF LFr
      <4>2. ~(\E ii \in Server, v \in Value : ClientRequest(ii, v))
        <5> SUFFICES ASSUME NEW ii \in Server, NEW v \in Value, ClientRequest(ii, v) PROVE FALSE  OBVIOUS
        <5>1. UNCHANGED <<serverVars>>  BY DEF ClientRequest
        <5> QED BY <5>1, <2>5 DEF serverVars
      <4> QED BY <2>1, <4>1, <4>2 DEF LCases
    <3>2. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <3>1
    <3>3. state' = [state EXCEPT ![i] = Leader] /\ log' = [log EXCEPT ![i] = xlog]
          /\ nextIndex' = [nextIndex EXCEPT ![i] = [jj \in Server |-> Len(xlog) + 1]]
      BY <3>2 DEF StartLeadership
    <3>4. k = i  BY <3>3, <2>5, <2>3b
    <3>5. nextIndex'[k][j] = Len(xlog) + 1 /\ log'[k] = xlog  BY <3>3, <3>4, <2>3b
    <3>6. Len(log'[k]) \in Nat  BY <2>3a, TypedLen
    <3> QED BY <3>5, <3>6, SMT
  <2> QED BY <2>4, <2>5
<1> QED BY <1>1, <1>2, <1>3 DEF AB5

THEOREM FactAB5 == TSpec => [](R14 /\ AB5)
<1>1. TSpec => [](R14)  BY FactRQ DEF R14
<1>2. TInit => AB5  BY AB5Init
<1>3. R14 /\ AB5 /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> => AB5'
  <2> SUFFICES ASSUME R14, AB5, [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> PROVE AB5'  OBVIOUS
  <2>1. CASE TNext  BY <2>1, AB5Step
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
    <3>1. UNCHANGED <<messages, state, log, nextIndex, elections, hm, hl, htl>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF AB5, NI, AE2, AK
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF TSpec

=============================================================================
