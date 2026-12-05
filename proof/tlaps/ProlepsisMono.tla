------------------------------ MODULE ProlepsisMono ------------------------------
(***************************************************************************)
(* Fact 7 (Ongaro Lemma 7, repaired): in every log the terms of the entries *)
(* never decrease.  Needs the AppendEntries message invariant (a request   *)
(* carries the entry right after its prevLogIndex, from a monotone mlog).  *)
(***************************************************************************)
EXTENDS ProlepsisStage

Mono(l) == \A a, b \in 1..Len(l) : a <= b => l[a].term <= l[b].term

\* A new AppendEntries request is created by AppendEntries(i, j) from the leader's log.
AECreate(m) ==
  \E i \in Server, j \in Server :
     /\ m.mlog = log[i] /\ m.mprevLogIndex = nextIndex[i][j] - 1
     /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
     /\ m.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0

NewAE == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ m.mtype # AppendEntriesRequest \/ AECreate(m)

LEMMA NAPres ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : m.mtype # AppendEntriesRequest
  PROVE  NewAE
BY DEF NewAE

LEMMA NARestart == ASSUME NEW i \in Server, Restart(i) PROVE NewAE
BY NAPres DEF Restart

LEMMA NATimeout == ASSUME NEW i \in Server, Timeout(i) PROVE NewAE
BY NAPres DEF Timeout

LEMMA NARequestVote == ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j) PROVE NewAE
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest  BY DEF RequestVote
<1> QED BY <1>1, SendDomain, NAPres, MsgDistinct

LEMMA NARequestLeadership == ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j) PROVE NewAE
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest  BY DEF RequestLeadership
<1> QED BY <1>1, SendDomain, NAPres, MsgDistinct

LEMMA NAAppendStageEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j) PROVE NewAE
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest  BY DEF AppendStageEntries
<1> QED BY <1>1, SendDomain, NAPres, MsgDistinct

LEMMA NAAppendEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j) PROVE NewAE
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ AECreate(m)
  <2>1. PICK mm : Send(mm) /\ mm.mtype = AppendEntriesRequest /\ mm.mlog = log[i]
         /\ mm.mprevLogIndex = nextIndex[i][j] - 1
         /\ mm.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
         /\ mm.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0
    BY DEF AppendEntries
  <2>2. AECreate(mm)  BY <2>1, <2>1 DEF AECreate
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, SendDomain DEF NewAE

LEMMA NAAdvance == ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE NewAE
BY NAPres DEF AdvanceCommitIndex

LEMMA NABecomeLeader == ASSUME NEW i \in Server, BecomeLeader(i) PROVE NewAE
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, NAPres DEF StartLeadership
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, NAPres DEF StartLeadership
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA NAClientRequest == ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE NewAE
BY NAPres DEF ClientRequest

LEMMA NADuplicate == ASSUME NEW m \in DOMAIN messages, DuplicateMessage(m) PROVE NewAE
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1> QED BY <1>1 DEF NewAE

LEMMA NADrop == ASSUME NEW m \in DOMAIN messages, DropMessage(m) PROVE NewAE
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, NAPres

LEMMA NADropStale == ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m) PROVE NewAE
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, NAPres

LEMMA NAUpdateTerm == ASSUME NEW i, NEW j, NEW m, UpdateTerm(i, j, m) PROVE NewAE
BY NAPres DEF UpdateTerm

LEMMA NAHandleRVReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m) PROVE NewAE
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse  BY DEF HandleRequestVoteRequest
<1> QED BY <1>1, ReplyDomain, NAPres, MsgDistinct

LEMMA NAHandleRVResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m) PROVE NewAE
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1> QED BY <1>1, NAPres

LEMMA NAHandleRLReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m) PROVE NewAE
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
<1> QED BY <1>1, ReplyDomain, NAPres, MsgDistinct

LEMMA NAHandleRLResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m) PROVE NewAE
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, NAPres

LEMMA NAHandleAEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m) PROVE NewAE
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, NAPres

LEMMA NAHandleASEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m) PROVE NewAE
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, NAPres

LEMMA NAHandleASEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m) PROVE NewAE
<1>1. \/ Discard(m) \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  BY DEF HandleAppendStageEntriesRequest
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, NAPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NAPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3

LEMMA NAHandleAEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m) PROVE NewAE
<1>1. \/ UNCHANGED messages
      \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2> DEFINE r1 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                    mmatchIndex |-> 0, msource |-> i, mdest |-> j]
  <2> DEFINE r2 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
  <2>1. \/ Reply(r1, m) \/ Reply(r2, m) \/ UNCHANGED messages
    BY DEF HandleAppendEntriesRequest
  <2> QED BY <2>1 DEF r1, r2
<1>2. CASE UNCHANGED messages  BY <1>2, NAPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NAPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3


THEOREM NewAEThm == TypeOK /\ IT /\ PNext => NewAE
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE NewAE  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, NARestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, NATimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, NARequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, NARequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, NABecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, NAClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, NAAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, NAAdvance
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, NAAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, NADuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, NADrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => NewAE  BY <2>2, NAUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => NewAE  BY <2>2, NADropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleRLResp
  <2>11. HandleAppendEntriesRequest(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleAEResp
  <2>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => NewAE  BY <2>2, NAHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

-----------------------------------------------------------------------------
(* Monotone logs *)

LEMMA MonoAppend ==
  ASSUME NEW l, NEW x, Typed(l), Ent(x), Mono(l), Len(l) >= 1 => l[Len(l)].term <= x.term
  PROVE  Mono(Append(l, x))
<1>1. Len(Append(l, x)) = Len(l) + 1 /\ Len(l) \in Nat  BY TypedAppend, TypedLen
<1>2. \A k \in 1..Len(l) : Append(l, x)[k] = l[k]  BY TypedAppend
<1>3. Append(l, x)[Len(l) + 1] = x  BY TypedAppend
<1> SUFFICES ASSUME NEW a \in 1..Len(Append(l, x)), NEW b \in 1..Len(Append(l, x)), a <= b
             PROVE  Append(l, x)[a].term <= Append(l, x)[b].term
  BY DEF Mono
<1>4. CASE b <= Len(l)  BY <1>4, <1>1, <1>2 DEF Mono
<1>5. CASE ~(b <= Len(l))
  <2>1. b = Len(l) + 1  BY <1>5, <1>1
  <2>2. CASE a <= Len(l)
    <3>1. Len(l) >= 1  BY <2>2, <1>1, SMT
    <3>2a. Len(l) \in 1..Len(l) /\ a \in 1..Len(l)  BY <3>1, <2>2, <1>1
    <3>2. l[a].term <= l[Len(l)].term  BY <3>2a, <2>2 DEF Mono
    <3> QED BY <2>1, <2>2, <3>1, <3>2, <1>2, <1>3, <1>1 DEF Typed, Ent
  <2>3. CASE ~(a <= Len(l))  BY <2>3, <2>1, <1>3, <1>1 DEF Typed, Ent
  <2> QED BY <2>2, <2>3
<1> QED BY <1>4, <1>5

LEMMA MonoPrefix ==
  ASSUME NEW l, NEW n \in Nat, Typed(l), Mono(l), n <= Len(l)
  PROVE  Mono([k \in 1..n |-> l[k]])
<1>1. Typed([k \in 1..n |-> l[k]]) /\ Len([k \in 1..n |-> l[k]]) = n
      /\ \A k \in 1..n : [k2 \in 1..n |-> l[k2]][k] = l[k]
  BY TypedPrefix
<1> QED BY <1>1, TypedLen DEF Mono

LEMMA MonoConcat ==
  ASSUME NEW a, NEW b, Typed(a), Typed(b), Mono(a), Mono(b),
         \A x \in 1..Len(a) : \A y \in 1..Len(b) : a[x].term <= b[y].term
  PROVE  Mono(a \o b)
<1>1. Len(a \o b) = Len(a) + Len(b) /\ Len(a) \in Nat /\ Len(b) \in Nat  BY TypedConcat, TypedLen
<1>2. \A k \in 1..Len(a) : (a \o b)[k] = a[k]  BY TypedConcat
<1>3. \A k \in 1..Len(b) : (a \o b)[Len(a) + k] = b[k]  BY TypedConcat
<1> SUFFICES ASSUME NEW x \in 1..Len(a \o b), NEW y \in 1..Len(a \o b), x <= y
             PROVE  (a \o b)[x].term <= (a \o b)[y].term
  BY DEF Mono
<1>4. CASE y <= Len(a)
  <2>1. x \in 1..Len(a) /\ y \in 1..Len(a)  BY <1>4, <1>1
  <2> QED BY <2>1, <1>2 DEF Mono
<1>5. CASE ~(y <= Len(a))
  <2>1. y - Len(a) \in 1..Len(b)  BY <1>5, <1>1
  <2>2a. (a \o b)[Len(a) + (y - Len(a))] = b[y - Len(a)]  BY <2>1, <1>3
  <2>2b. Len(a) + (y - Len(a)) = y  BY <1>1, SMT
  <2>2. (a \o b)[y] = b[y - Len(a)]  BY <2>2a, <2>2b
  <2>3. CASE x <= Len(a)  BY <2>3, <2>1, <2>2, <1>2
  <2>4. CASE ~(x <= Len(a))
    <3>1. x - Len(a) \in 1..Len(b)  BY <2>4, <1>1
    <3>2a. (a \o b)[Len(a) + (x - Len(a))] = b[x - Len(a)]  BY <3>1, <1>3
    <3>2b. Len(a) + (x - Len(a)) = x  BY <1>1, SMT
    <3>2. (a \o b)[x] = b[x - Len(a)]  BY <3>2a, <3>2b
    <3> QED BY <3>1, <3>2, <2>1, <2>2, <1>1 DEF Mono
  <2> QED BY <2>3, <2>4
<1> QED BY <1>4, <1>5


-----------------------------------------------------------------------------
M1 == \A i \in Server : Mono(log[i])

M2one(m) ==
  m.mtype = AppendEntriesRequest =>
    /\ Mono(m.mlog)
    /\ (m.mentries # << >> =>
          /\ m.mprevLogIndex + 1 <= Len(m.mlog)
          /\ m.mentries[1] = m.mlog[m.mprevLogIndex + 1]
          /\ (m.mprevLogIndex > 0 => m.mprevLogTerm = m.mlog[m.mprevLogIndex].term))

M2 == \A m \in DOMAIN messages : M2one(m)

MB == M1 /\ M2

THEOREM MInit == PInit => MB
<1> SUFFICES ASSUME PInit PROVE MB  OBVIOUS
<1>1. log = [i \in Server |-> << >>] /\ DOMAIN messages = {}
  BY DEF PInit, Init, InitHistoryVars, InitLogVars
<1> QED BY <1>1 DEF MB, M1, M2, Mono

AELogOk(i, m) ==
  \/ m.mprevLogIndex = 0
  \/ /\ m.mprevLogIndex > 0 /\ m.mprevLogIndex <= Len(log[i])
     /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term

LEMMA HAERLog ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m)
  PROVE  \/ UNCHANGED log
         \/ /\ m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
            /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
         \/ /\ m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex /\ AELogOk(i, m)
            /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
BY DEF HandleAppendEntriesRequest, serverVars, logVars, AELogOk

LogCases ==
  \/ log' = log
  \/ \E i \in Server, v \in Value : state[i] = Leader /\ ClientRequest(i, v)
  \/ \E i \in Server, j \in Server : \E m \in DOMAIN messages :
       m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)
  \/ \E i \in Server : BecomeLeader(i)

THEOREM LogStep == TypeOK /\ IT /\ PNext => LogCases
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE LogCases  OBVIOUS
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
  <2> QED BY <2>1 DEF Restart, LogCases
<1>3. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>3
  <2> QED BY <2>1 DEF Timeout, LogCases, logVars
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, LogCases, logVars
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, LogCases, logVars
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2> QED BY <2>1 DEF LogCases
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2>2. CASE state[i] = Leader  BY <2>1, <2>2 DEF LogCases
  <2>3. CASE state[i] # Leader
    <3>1. UNCHANGED log  BY <2>1, <2>3, StateAssm DEF ClientRequest, logVars
    <3> QED BY <3>1 DEF LogCases
  <2> QED BY <2>2, <2>3
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, LogCases, logVars
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, LogCases
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, LogCases, logVars
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, LogCases, logVars
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, LogCases, logVars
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => log' = log  BY DEF UpdateTerm, logVars
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => log' = log  BY DEF HandleRequestVoteRequest, logVars
  <2>6. HandleRequestVoteResponse(m.mdest, m.msource, m) => log' = log  BY DEF HandleRequestVoteResponse, logVars
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => log' = log  BY DEF DropStaleResponse, logVars
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => log' = log  BY DEF HandleRequestLeadershipRequest, logVars
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => log' = log  BY DEF HandleRequestLeadershipResponse, logVars
  <2>10. HandleAppendEntriesResponse(m.mdest, m.msource, m) => log' = log  BY DEF HandleAppendEntriesResponse, logVars
  <2>11. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => log' = log  BY DEF HandleAppendStageEntriesRequest, logVars
  <2>12. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => log' = log  BY DEF HandleAppendStageEntriesResponse, logVars
  <2>13. m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) => LogCases
    <3> SUFFICES ASSUME m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(m.mdest, m.msource, m)
                 PROVE  LogCases  OBVIOUS
    <3>1. \E i \in Server, j \in Server : \E mm \in DOMAIN messages :
            mm.mtype = AppendEntriesRequest /\ mm.mdest = i /\ HandleAppendEntriesRequest(i, j, mm)
      <4> USE <2>1, <2>2
      <4> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
      <4> QED OBVIOUS
    <3> QED BY <3>1 DEF LogCases
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13 DEF LogCases
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13


LEMMA M1CR ==
  ASSUME TypeOK, IT, JB, M1, NEW i \in Server, NEW v \in Value, state[i] = Leader, ClientRequest(i, v)
  PROVE  M1'
<1> DEFINE entry == [term |-> currentTerm[i], value |-> v, canonicalized |-> FALSE]
<1>1. log' = [log EXCEPT ![i] = Append(log[i], entry)]  BY StateAssm DEF ClientRequest
<1>2. Typed(log[i]) /\ Ent(entry)  BY DEF IT, ITb, I1, TypeOK, Ent
<1>3. Len(log[i]) >= 1 => log[i][Len(log[i])].term <= entry.term
  <2> SUFFICES ASSUME Len(log[i]) >= 1 PROVE log[i][Len(log[i])].term <= currentTerm[i]  BY DEF entry
  <2>1. Len(log[i]) \in 1..Len(log[i])  BY <1>2, TypedLen
  <2> QED BY <2>1 DEF JB, JB1
<1>4. Mono(Append(log[i], entry))  BY <1>2, <1>3, MonoAppend DEF M1
<1>5. DOMAIN log = Server  BY DEF IT, ITb, I0
<1> QED BY <1>1, <1>4, <1>5 DEF M1

LEMMA M1HAER ==
  ASSUME TypeOK, IT, M1, M2, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(i, j, m)
  PROVE  M1'
<1>1. Typed(log[i]) /\ Typed(m.mentries) /\ Typed(m.mlog)  BY DEF IT, ITb, I1, I6, MTy
<1>2. DOMAIN log = Server  BY DEF IT, ITb, I0
<1>3. CASE UNCHANGED log  BY <1>3 DEF M1
<1>4. CASE /\ m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
           /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
  <2>0. m.mprevLogIndex \in Nat  BY DEF IT, ITb, I6, MTy
  <2>1. Len(log[i]) \in Nat /\ Len(log[i]) >= 1  BY <1>1, <1>4, <2>0, TypedLen
  <2>2. Mono([k \in 1..(Len(log[i]) - 1) |-> log[i][k]])  BY <1>1, <2>1, MonoPrefix DEF M1
  <2> QED BY <1>4, <2>2, <1>2 DEF M1
<1>5. CASE /\ m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex /\ AELogOk(i, m)
           /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
  <2>1. M2one(m)  BY DEF M2
  <2>2. Len(m.mentries) \in Nat /\ Len(m.mentries) >= 1
    <3>1. PICK S : m.mentries \in Seq(S)  BY <1>1 DEF Typed, IsSeq
    <3> QED BY <3>1, <1>5, EmptySeq, <1>1, TypedLen
  <2>3. Ent(m.mentries[1])  BY <2>2, <1>1 DEF Typed
  <2>4. m.mprevLogIndex + 1 <= Len(m.mlog) /\ m.mentries[1] = m.mlog[m.mprevLogIndex + 1]
        /\ (m.mprevLogIndex > 0 => m.mprevLogTerm = m.mlog[m.mprevLogIndex].term)
    BY <2>1, <1>5 DEF M2one
  <2>5. Mono(m.mlog)  BY <2>1 DEF M2one
  <2>6. Len(log[i]) >= 1 => log[i][Len(log[i])].term <= m.mentries[1].term
    <3> SUFFICES ASSUME Len(log[i]) >= 1 PROVE log[i][Len(log[i])].term <= m.mentries[1].term  OBVIOUS
    <3>1. m.mprevLogIndex > 0 /\ m.mprevLogIndex <= Len(log[i]) /\ m.mprevLogTerm = log[i][m.mprevLogIndex].term
      BY <1>5 DEF AELogOk
    <3>2a. m.mprevLogIndex \in Nat /\ Len(m.mlog) \in Nat  BY <1>1, TypedLen DEF IT, ITb, I6, MTy
    <3>2. m.mprevLogIndex \in 1..Len(m.mlog) /\ m.mprevLogIndex + 1 \in 1..Len(m.mlog)
      BY <3>1, <2>4, <3>2a, SMT
    <3>3. m.mlog[m.mprevLogIndex].term <= m.mlog[m.mprevLogIndex + 1].term  BY <3>2, <2>5 DEF Mono
    <3> QED BY <3>1, <3>3, <2>4, <1>5
  <2>7. Mono(Append(log[i], m.mentries[1]))  BY <1>1, <2>3, <2>6, MonoAppend DEF M1
  <2> QED BY <1>5, <2>7, <1>2 DEF M1
<1> QED BY HAERLog, <1>3, <1>4, <1>5

LEMMA M1BecomeLeaderP ==
  ASSUME TypeOK, IT, JB, M1, NEW i \in Server, BecomeLeaderFromProleptor(i)  PROVE M1'
<1>1. PICK xlog : xlog = log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i])
                  /\ StartLeadership(i, xlog) /\ state[i] = Proleptor
  BY DEF BecomeLeaderFromProleptor
<1>2. StgSet(stageEntries[i]) /\ BoundOK(stageEntries[i])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF IT, ITb, I4
  <2> QED BY <2>1 DEF IT, ITb, I3, StgSet, BoundOK
<1>3. currentTerm[i] \in Nat  BY DEF TypeOK
<1> DEFINE CL == CanonicalLogEntries(stageEntries[i], currentTerm[i])
<1>4. Typed(CL) /\ Len(CL) = MaxStageEntrySeq(stageEntries[i], currentTerm[i])
      /\ (\A k \in 1..MaxStageEntrySeq(stageEntries[i], currentTerm[i]) : CL[k].term = currentTerm[i])
  BY <1>2, <1>3, CLETyped
<1>5. Typed(log[i])  BY DEF IT, ITb, I1
<1>6. Mono(CL)
  <2> SUFFICES ASSUME NEW a \in 1..Len(CL), NEW b \in 1..Len(CL), a <= b PROVE CL[a].term <= CL[b].term
    BY DEF Mono
  <2>1. a \in 1..MaxStageEntrySeq(stageEntries[i], currentTerm[i]) /\ b \in 1..MaxStageEntrySeq(stageEntries[i], currentTerm[i])
    BY <1>4
  <2>2. CL[a].term = currentTerm[i] /\ CL[b].term = currentTerm[i]  BY <2>1, <1>4
  <2> QED BY <2>2, <1>3, SMT
<1>7. \A x \in 1..Len(log[i]) : \A y \in 1..Len(CL) : log[i][x].term <= CL[y].term
  <2> SUFFICES ASSUME NEW x \in 1..Len(log[i]), NEW y \in 1..Len(CL) PROVE log[i][x].term <= CL[y].term  OBVIOUS
  <2>1. log[i][x].term < currentTerm[i]  BY <1>1 DEF JB, JB1
  <2>2. CL[y].term = currentTerm[i]  BY <1>4
  <2>3. log[i][x].term \in Nat  BY <1>5 DEF Typed, Ent
  <2> QED BY <2>1, <2>2, <2>3, <1>3, SMT
<1>8. Mono(xlog)  BY <1>1, <1>4, <1>5, <1>6, <1>7, MonoConcat DEF M1
<1>9. log' = [log EXCEPT ![i] = xlog]  BY <1>1 DEF StartLeadership
<1>10. DOMAIN log = Server  BY DEF IT, ITb, I0
<1> QED BY <1>8, <1>9, <1>10 DEF M1


LEMMA M1BecomeLeaderC ==
  ASSUME TypeOK, IT, JB, KB, M1, NEW i \in Server, BecomeLeaderFromCandidate(i)  PROVE M1'
<1> DEFINE Z == CanonicalizableStageEntries(i)
<1>1. PICK xlog : xlog = Canonicalize(log[i], Z) /\ IsLogReadyForLeadership(log[i], Z)
                  /\ StartLeadership(i, xlog) /\ state[i] = Candidate
  BY DEF BecomeLeaderFromCandidate
<1>2. StgSet(Z) /\ BoundOK(Z)
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF IT, ITb, I4
  <2>2. \A e \in Z : \E j \in Server : \E k \in Server : e \in voterStageEntries[i][j] /\ e \in stageEntries[k]
    BY DEF CanonicalizableStageEntries, IT, ITb, I0, I5
  <2>3. StgSet(Z)  BY <2>2 DEF IT, ITb, I3, StgSet
  <2>4. BoundOK(Z)  BY <2>1, <2>2 DEF BoundOK
  <2> QED BY <2>3, <2>4
<1>3a. Typed(log[i])  BY DEF IT, ITb, I1
<1>3. Typed(log[i]) /\ Len(log[i]) \in Nat  BY <1>3a, TypedLen
<1>4. Mono(xlog)
  <2>1. CASE ~IsLogBehindStages(log[i], Z)
    <3>1. xlog = log[i]  BY <2>1, <1>1 DEF Canonicalize
    <3> QED BY <3>1 DEF M1
  <2>2. CASE IsLogBehindStages(log[i], Z)
    <3>1. Z # {}  BY <2>2 DEF IsLogBehindStages
    <3> DEFINE lat == LatestStageEntry(Z)
    <3>2. lat \in Z /\ MaxStageEntrySeq(Z, lat.term) = lat.seq  BY <3>1, <1>2, LatestProps
    <3>3. StgOK(lat)  BY <3>2, <1>2 DEF StgSet
    <3>4. lat.baseIndex \in Nat /\ lat.term \in Nat /\ lat.baseTerm \in Nat  BY <3>3 DEF StgOK
    <3>5. lat.baseTerm < lat.term
      <4>1. PICK j \in Server, k \in Server : lat \in voterStageEntries[i][j] /\ lat \in stageEntries[k]
        BY <3>2 DEF CanonicalizableStageEntries, IT, ITb, I0, I5
      <4> QED BY <4>1 DEF KB, K1
    <3>6. lat.baseIndex <= Len(log[i])
      <4>1. lat.baseIndex = 0 \/ (lat.baseIndex > 0 /\ lat.baseIndex <= Len(log[i]))
        BY <2>2, <1>1 DEF IsLogReadyForLeadership
      <4> QED BY <4>1, <1>3
    <3>7. xlog = SubSeq(log[i], 1, lat.baseIndex) \o CanonicalLogEntries(Z, lat.term)
      BY <2>2, <1>1 DEF Canonicalize
    <3>8s. Typed(SubSeq(log[i], 1, lat.baseIndex))
           /\ Len(SubSeq(log[i], 1, lat.baseIndex)) = IF 1 <= lat.baseIndex THEN lat.baseIndex - 1 + 1 ELSE 0
      BY <3>4, <3>6, <1>3a, TypedSubSeq
    <3>8. Typed(SubSeq(log[i], 1, lat.baseIndex)) /\ Len(SubSeq(log[i], 1, lat.baseIndex)) = lat.baseIndex
      BY <3>8s, <3>4, SMT
    <3>8a. \A n \in 1..lat.baseIndex : SubSeq(log[i], 1, lat.baseIndex)[n] = log[i][n]
      BY <3>4, <3>6, <1>3a, TypedSubSeq
    <3>9. Typed(CanonicalLogEntries(Z, lat.term)) /\ Len(CanonicalLogEntries(Z, lat.term)) = MaxStageEntrySeq(Z, lat.term)
      BY <3>2, <3>4, <1>2, CLETyped
    <3>9a. \A n \in 1..MaxStageEntrySeq(Z, lat.term) : CanonicalLogEntries(Z, lat.term)[n].term = lat.term
      BY <3>2, <3>4, <1>2, CLETyped
    <3>10. Mono(SubSeq(log[i], 1, lat.baseIndex))
      <4> SUFFICES ASSUME NEW a \in 1..Len(SubSeq(log[i], 1, lat.baseIndex)),
                          NEW b \in 1..Len(SubSeq(log[i], 1, lat.baseIndex)), a <= b
                   PROVE  SubSeq(log[i], 1, lat.baseIndex)[a].term <= SubSeq(log[i], 1, lat.baseIndex)[b].term
        BY DEF Mono
      <4>1. a \in 1..lat.baseIndex /\ b \in 1..lat.baseIndex /\ a \in 1..Len(log[i]) /\ b \in 1..Len(log[i])
        BY <3>8, <3>6, <3>4, <1>3, SMT
      <4> QED BY <4>1, <3>8a DEF M1, Mono
    <3>11. Mono(CanonicalLogEntries(Z, lat.term))
      <4> SUFFICES ASSUME NEW a \in 1..Len(CanonicalLogEntries(Z, lat.term)),
                          NEW b \in 1..Len(CanonicalLogEntries(Z, lat.term)), a <= b
                   PROVE  CanonicalLogEntries(Z, lat.term)[a].term <= CanonicalLogEntries(Z, lat.term)[b].term
        BY DEF Mono
      <4>1. CanonicalLogEntries(Z, lat.term)[a].term = lat.term /\ CanonicalLogEntries(Z, lat.term)[b].term = lat.term
        BY <3>9, <3>9a
      <4> QED BY <4>1, <3>4, SMT
    <3>12. \A x \in 1..Len(SubSeq(log[i], 1, lat.baseIndex)) : \A y \in 1..Len(CanonicalLogEntries(Z, lat.term)) :
              SubSeq(log[i], 1, lat.baseIndex)[x].term <= CanonicalLogEntries(Z, lat.term)[y].term
      <4> SUFFICES ASSUME NEW x \in 1..Len(SubSeq(log[i], 1, lat.baseIndex)),
                          NEW y \in 1..Len(CanonicalLogEntries(Z, lat.term))
                   PROVE  SubSeq(log[i], 1, lat.baseIndex)[x].term <= CanonicalLogEntries(Z, lat.term)[y].term
        OBVIOUS
      <4>1. x \in 1..lat.baseIndex /\ lat.baseIndex > 0  BY <3>8, <3>4, SMT
      <4>2. log[i][lat.baseIndex].term = lat.baseTerm
        BY <2>2, <1>1, <4>1 DEF IsLogReadyForLeadership
      <4>3. x \in 1..Len(log[i]) /\ lat.baseIndex \in 1..Len(log[i])  BY <4>1, <3>6, <3>4, <1>3, SMT
      <4>4. log[i][x].term <= log[i][lat.baseIndex].term  BY <4>1, <4>3 DEF M1, Mono
      <4>5. SubSeq(log[i], 1, lat.baseIndex)[x] = log[i][x]  BY <4>1, <3>8a
      <4>6. CanonicalLogEntries(Z, lat.term)[y].term = lat.term  BY <3>9, <3>9a
      <4>7. log[i][x].term \in Nat /\ log[i][lat.baseIndex].term \in Nat
        BY <4>3, <1>3 DEF Typed, Ent, IT, ITb, I1
      <4> QED BY <4>2, <4>4, <4>5, <4>6, <3>5, <3>4, <4>7, SMT
    <3> QED BY <3>7, <3>8, <3>9, <3>10, <3>11, <3>12, MonoConcat
  <2> QED BY <2>1, <2>2
<1>5. log' = [log EXCEPT ![i] = xlog]  BY <1>1 DEF StartLeadership
<1>6. DOMAIN log = Server  BY DEF IT, ITb, I0
<1> QED BY <1>4, <1>5, <1>6 DEF M1

LEMMA M2Create ==
  ASSUME TypeOK, IT, M1, NEW m, m.mtype = AppendEntriesRequest, AECreate(m)
  PROVE  M2one(m)
<1>1. PICK i \in Server, j \in Server :
        /\ m.mlog = log[i] /\ m.mprevLogIndex = nextIndex[i][j] - 1
        /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
        /\ m.mprevLogTerm = IF nextIndex[i][j] - 1 > 0 THEN log[i][nextIndex[i][j] - 1].term ELSE 0
  BY DEF AECreate
<1>2. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1 /\ Typed(log[i])  BY DEF IT, ITb, I0, I1, I2
<1>3. Len(log[i]) \in Nat  BY <1>2, TypedLen
<1>4. Min({Len(log[i]), nextIndex[i][j]}) \in Nat /\ Min({Len(log[i]), nextIndex[i][j]}) <= Len(log[i])
      /\ Min({Len(log[i]), nextIndex[i][j]}) <= nextIndex[i][j]
  BY <1>2, <1>3, MinTwo
<1>5. Typed(m.mentries)
      /\ Len(m.mentries) = IF nextIndex[i][j] <= Min({Len(log[i]), nextIndex[i][j]})
                           THEN Min({Len(log[i]), nextIndex[i][j]}) - nextIndex[i][j] + 1 ELSE 0
  BY <1>1, <1>2, <1>4, TypedSubSeq
<1>5a. \A k \in 1..(Min({Len(log[i]), nextIndex[i][j]}) - nextIndex[i][j] + 1) :
         m.mentries[k] = log[i][nextIndex[i][j] + k - 1]
  BY <1>1, <1>2, <1>4, TypedSubSeq
<1>6. Mono(m.mlog)  BY <1>1 DEF M1
<1> SUFFICES ASSUME m.mentries # << >>
             PROVE  /\ m.mprevLogIndex + 1 <= Len(m.mlog)
                    /\ m.mentries[1] = m.mlog[m.mprevLogIndex + 1]
                    /\ (m.mprevLogIndex > 0 => m.mprevLogTerm = m.mlog[m.mprevLogIndex].term)
  BY <1>6 DEF M2one
<1>7. Len(m.mentries) >= 1
  <2>1. PICK S : m.mentries \in Seq(S)  BY <1>5 DEF Typed, IsSeq
  <2> QED BY <2>1, EmptySeq, <1>5, TypedLen
<1>8. nextIndex[i][j] <= Min({Len(log[i]), nextIndex[i][j]})  BY <1>5, <1>7, <1>4
<1>9. m.mprevLogIndex + 1 = nextIndex[i][j] /\ nextIndex[i][j] <= Len(log[i])  BY <1>1, <1>8, <1>4, <1>2, SMT
<1>10. m.mentries[1] = log[i][nextIndex[i][j]]
  <2>1. 1 \in 1..(Min({Len(log[i]), nextIndex[i][j]}) - nextIndex[i][j] + 1)  BY <1>8, <1>4, <1>2, SMT
  <2>2. m.mentries[1] = log[i][nextIndex[i][j] + 1 - 1]  BY <2>1, <1>5a
  <2>3. nextIndex[i][j] + 1 - 1 = nextIndex[i][j]  BY <1>2, SMT
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>9, <1>10, <1>2

THEOREM MStep ==
  ASSUME TypeOK, Inv, IT, JB, KB, MB, PNext
  PROVE  MB'
<1>0. LogCases  BY LogStep
<1>1. NewAE  BY NewAEThm
<1>2. M2'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE M2one(m)'  BY DEF M2
  <2>1. M2one(m)' <=> M2one(m)  BY DEF M2one
  <2>2. CASE m \in DOMAIN messages  BY <2>2, <2>1 DEF MB, M2
  <2>3. CASE m.mtype # AppendEntriesRequest  BY <2>3, <2>1 DEF M2one
  <2>4. CASE AECreate(m) /\ m.mtype = AppendEntriesRequest  BY <2>4, <2>1, M2Create DEF MB
  <2> QED BY <1>1, <2>2, <2>3, <2>4 DEF NewAE
<1>3. M1'
  <2>1. CASE log' = log  BY <2>1 DEF MB, M1
  <2>2. CASE \E i \in Server, v \in Value : state[i] = Leader /\ ClientRequest(i, v)
    <3>1. PICK i \in Server : \E v \in Value : state[i] = Leader /\ ClientRequest(i, v)  BY <2>2
    <3>2. PICK v \in Value : state[i] = Leader /\ ClientRequest(i, v)  BY <3>1
    <3> QED BY <3>2, M1CR DEF MB
  <2>3. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)
    <3>1. PICK i \in Server : \E j \in Server : \E m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)  BY <2>3
    <3>2. PICK j \in Server : \E m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)  BY <3>1
    <3>3. PICK m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)  BY <3>2
    <3> QED BY <3>3, M1HAER DEF MB
  <2>4. CASE \E i \in Server : BecomeLeader(i)
    <3>1. PICK i \in Server : BecomeLeader(i)  BY <2>4
    <3> QED BY <3>1, M1BecomeLeaderP, M1BecomeLeaderC DEF BecomeLeader, MB
  <2> QED BY <1>0, <2>1, <2>2, <2>3, <2>4 DEF LogCases
<1> QED BY <1>2, <1>3 DEF MB

THEOREM Fact7 == PSpec => [](TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB /\ MB)
<1>1. PSpec => [](TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB)  BY FactB
<1>2. PInit => MB  BY MInit
<1>3. TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB /\ MB /\ [PNext]_<<vars, vh>> => MB'
  <2> SUFFICES ASSUME TypeOK, Inv, IT, LInv, JB, KB, MB, [PNext]_<<vars, vh>> PROVE MB'  OBVIOUS
  <2>1. CASE PNext  BY <2>1, MStep
  <2>2. CASE UNCHANGED <<vars, vh>>
    <3>1. UNCHANGED <<log, messages>>  BY <2>2 DEF vars, logVars
    <3> QED BY <3>1 DEF MB, M1, M2, M2one, Mono
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF PSpec

=============================================================================
