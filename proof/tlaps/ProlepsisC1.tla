------------------------------ MODULE ProlepsisC1 ------------------------------
(***************************************************************************)
(* Commit part, step 1: ghost variables hm (all messages ever sent) and    *)
(* htl (all (server, term, log) snapshots), and AppendEntries provenance.  *)
(***************************************************************************)
EXTENDS ProlepsisLM7

AEC2(m) == \E i \in Server : state[i] = Leader /\ m.msource = i /\ m.mterm = currentTerm[i] /\ m.mlog = log[i]
NewAE2 == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ m.mtype # AppendEntriesRequest \/ AEC2(m)

LEMMA NBPres ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : m.mtype # AppendEntriesRequest
  PROVE  NewAE2
BY DEF NewAE2

LEMMA NBRestart == ASSUME NEW i \in Server, Restart(i) PROVE NewAE2
BY NBPres DEF Restart

LEMMA NBTimeout == ASSUME NEW i \in Server, Timeout(i) PROVE NewAE2
BY NBPres DEF Timeout

LEMMA NBRequestVote == ASSUME NEW i \in Server, NEW j \in Server, RequestVote(i, j) PROVE NewAE2
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest  BY DEF RequestVote
<1> QED BY <1>1, SendDomain, NBPres, MsgDistinct

LEMMA NBRequestLeadership == ASSUME NEW i \in Server, NEW j \in Server, RequestLeadership(i, j) PROVE NewAE2
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest  BY DEF RequestLeadership
<1> QED BY <1>1, SendDomain, NBPres, MsgDistinct

LEMMA NBAppendStageEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j) PROVE NewAE2
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest  BY DEF AppendStageEntries
<1> QED BY <1>1, SendDomain, NBPres, MsgDistinct

LEMMA NBAppendEntries == ASSUME NEW i \in Server, NEW j \in Server, AppendEntries(i, j) PROVE NewAE2
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ AEC2(m)
  <2>1. PICK mm : Send(mm) /\ mm.mtype = AppendEntriesRequest /\ mm.mlog = log[i]
         /\ mm.mterm = currentTerm[i] /\ mm.msource = i /\ state[i] = Leader
    BY DEF AppendEntries
  <2>2. AEC2(mm)  BY <2>1 DEF AEC2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, SendDomain DEF NewAE2

LEMMA NBAdvance == ASSUME NEW i \in Server, AdvanceCommitIndex(i) PROVE NewAE2
BY NBPres DEF AdvanceCommitIndex

LEMMA NBBecomeLeader == ASSUME NEW i \in Server, BecomeLeader(i) PROVE NewAE2
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <2>1, NBPres DEF StartLeadership
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)  BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <2>1, NBPres DEF StartLeadership
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA NBClientRequest == ASSUME NEW i \in Server, NEW v \in Value, ClientRequest(i, v) PROVE NewAE2
BY NBPres DEF ClientRequest

LEMMA NBDuplicate == ASSUME NEW m \in DOMAIN messages, DuplicateMessage(m) PROVE NewAE2
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain DEF DuplicateMessage
<1> QED BY <1>1 DEF NewAE2

LEMMA NBDrop == ASSUME NEW m \in DOMAIN messages, DropMessage(m) PROVE NewAE2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropMessage
<1> QED BY <1>1, NBPres

LEMMA NBDropStale == ASSUME NEW i, NEW j, NEW m, DropStaleResponse(i, j, m) PROVE NewAE2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
<1> QED BY <1>1, NBPres

LEMMA NBUpdateTerm == ASSUME NEW i, NEW j, NEW m, UpdateTerm(i, j, m) PROVE NewAE2
BY NBPres DEF UpdateTerm

LEMMA NBHandleRVReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m) PROVE NewAE2
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse  BY DEF HandleRequestVoteRequest
<1> QED BY <1>1, ReplyDomain, NBPres, MsgDistinct

LEMMA NBHandleRVResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteResponse(i, j, m) PROVE NewAE2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
<1> QED BY <1>1, NBPres

LEMMA NBHandleRLReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m) PROVE NewAE2
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
<1> QED BY <1>1, ReplyDomain, NBPres, MsgDistinct

LEMMA NBHandleRLResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m) PROVE NewAE2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
<1> QED BY <1>1, NBPres

LEMMA NBHandleAEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m) PROVE NewAE2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
<1> QED BY <1>1, NBPres

LEMMA NBHandleASEResp == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m) PROVE NewAE2
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
<1> QED BY <1>1, NBPres

LEMMA NBHandleASEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m) PROVE NewAE2
<1>1. \/ Discard(m) \/ \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  BY DEF HandleAppendStageEntriesRequest
<1>2. CASE Discard(m)
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>2, DiscardDomain
  <2> QED BY <2>1, NBPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NBPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3

LEMMA NBHandleAEReq == ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m) PROVE NewAE2
<1>1. \/ UNCHANGED messages
      \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2> DEFINE r1 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                    mmatchIndex |-> 0, msource |-> i, mdest |-> j]
  <2> DEFINE r2 == [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
  <2>1. \/ Reply(r1, m) \/ Reply(r2, m) \/ UNCHANGED messages
    BY DEF HandleAppendEntriesRequest
  <2> QED BY <2>1 DEF r1, r2
<1>2. CASE UNCHANGED messages  BY <1>2, NBPres
<1>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <1>3
  <2> QED BY <2>1, ReplyDomain, NBPres, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3


THEOREM NewAE2Thm == TypeOK /\ IT /\ PNext => NewAE2
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE NewAE2  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, NBRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, NBTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, NBRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, NBRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, NBBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, NBClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, NBAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, NBAdvance
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, NBAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, NBDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, NBDrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleRVReq
  <2>7. HandleRequestVoteResponse(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleRLResp
  <2>11. HandleAppendEntriesRequest(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleAEResp
  <2>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => NewAE2  BY <2>2, NBHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13



-----------------------------------------------------------------------------
VARIABLES hm, htl

SInit == RInit /\ hm = DOMAIN messages /\ htl = {<<k, currentTerm[k], log[k]>> : k \in Server}
SNext == RNext /\ hm' = hm \cup DOMAIN messages'
              /\ htl' = htl \cup {<<k, currentTerm'[k], log'[k]>> : k \in Server}
SSpec == SInit /\ [][SNext]_<<vars, vh, hb, hl, hm, htl>>

THEOREM SImpliesR == SSpec => RSpec
<1>1. SInit => RInit  BY DEF SInit
<1>2. [SNext]_<<vars, vh, hb, hl, hm, htl>> => [RNext]_<<vars, vh, hb, hl>>  BY DEF SNext
<1> QED BY <1>1, <1>2, PTL DEF SSpec, RSpec

R11 == R10 /\ LB

G1a == DOMAIN messages \subseteq hm
G1b == \A k \in Server : <<k, currentTerm[k], log[k]>> \in htl
G1c == \A a \in htl : a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3])
G2 == \A m \in DOMAIN messages : m.mtype = AppendEntriesRequest =>
         /\ <<m.mterm, m.mlog>> \in hl
         /\ \E e \in elections : e.eterm = m.mterm /\ e.eleader = m.msource
GA == G1a /\ G1b /\ G1c /\ G2

THEOREM GAInit == SInit => GA
<1> SUFFICES ASSUME SInit PROVE GA  OBVIOUS
<1>1. DOMAIN messages = {} /\ hm = {}  BY DEF SInit, RInit, QInit, PInit, Init
<1>2. log = [k \in Server |-> << >>]  BY DEF SInit, RInit, QInit, PInit, Init, InitLogVars
<1>3. currentTerm = [k \in Server |-> 1]  BY DEF SInit, RInit, QInit, PInit, Init, InitServerVars
<1> QED BY <1>1, <1>2, <1>3, TypedEmpty DEF GA, G1a, G1b, G1c, G2, SInit

THEOREM GAStep ==
  ASSUME R11, GA, SNext
  PROVE  GA'
<1>P. RNext /\ PNext  BY DEF SNext, RNext, QNext
<1>0. hl \subseteq hl'  BY <1>P DEF RNext
<1>1. elections \subseteq elections'  BY <1>P, ElecMono DEF R11, R10, R9, B7
<1>2. IT'  BY <1>P, ITStep DEF R11, R10, R9, B7
<1>3. G1a'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE m \in hm'  BY DEF G1a
  <2> QED BY DEF SNext
<1>4. G1b'
  <2> SUFFICES ASSUME NEW k \in Server PROVE <<k, currentTerm'[k], log'[k]>> \in htl'  BY DEF G1b
  <2> QED BY DEF SNext
<1>5. G1c'
  <2> SUFFICES ASSUME NEW a \in htl' PROVE a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3])  BY DEF G1c
  <2>1. CASE a \in htl  BY <2>1 DEF GA, G1c
  <2>2. CASE a \notin htl
    <3>1. PICK k \in Server : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2 DEF SNext
    <3>2. TypeOK' /\ Typed(log'[k])  BY <1>P, <1>2, StepInv DEF R11, R10, R9, B7, IT, ITb, I1
    <3> QED BY <3>1, <3>2 DEF TypeOK
  <2> QED BY <2>1, <2>2
<1>6. G2'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesRequest
               PROVE  /\ <<m.mterm, m.mlog>> \in hl'
                      /\ \E e \in elections' : e.eterm = m.mterm /\ e.eleader = m.msource
    BY DEF G2
  <2>1. CASE m \in DOMAIN messages  BY <2>1, <1>0, <1>1 DEF GA, G2
  <2>2. CASE m \notin DOMAIN messages
    <3>1. AEC2(m)  BY <2>2, <1>P, NewAE2Thm DEF NewAE2, R11, R10, R9, B7
    <3>2. PICK i \in Server : state[i] = Leader /\ m.msource = i /\ m.mterm = currentTerm[i] /\ m.mlog = log[i]  BY <3>1 DEF AEC2
    <3>3. <<currentTerm[i], log[i]>> \in hl  BY <3>2 DEF R11, R10, R9, HLB, L2
    <3>4. \E e \in elections : e.eleader = i /\ e.eterm = currentTerm[i]  BY <3>2 DEF R11, R10, R9, B7, LInv, LInv1
    <3> QED BY <3>2, <3>3, <3>4, <1>0, <1>1
  <2> QED BY <2>1, <2>2
<1> QED BY <1>3, <1>4, <1>5, <1>6 DEF GA

THEOREM FactGA == SSpec => [](R11 /\ GA)
<1>1. SSpec => [](R11)  BY SImpliesR, FactLB DEF R11, R10
<1>2. SInit => GA  BY GAInit
<1>3. R11 /\ GA /\ [SNext]_<<vars, vh, hb, hl, hm, htl>> => GA'
  <2> SUFFICES ASSUME R11, GA, [SNext]_<<vars, vh, hb, hl, hm, htl>> PROVE GA'  OBVIOUS
  <2>1. CASE SNext  BY <2>1, GAStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl>>
    <3>1. UNCHANGED <<messages, state, currentTerm, log, hl, elections, hm, htl>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars
    <3> QED BY <3>1 DEF GA, G1a, G1b, G1c, G2
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF SSpec

=============================================================================
