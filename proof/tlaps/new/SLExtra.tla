------------------------------ MODULE SLExtra ------------------------------
(***************************************************************************)
(* The auxiliary invariant EX that SLIT's PF lacks:            *)
(*   an empty sequence is normalized to EmptyStage (stageLog, voterStageLog, *)
(*   and the sequences in RequestVote responses), the shape of RequestVote response records, *)
(*   and the type of mlastLog in RequestLeadership.                     *)
(* Used to show that the refinement mapping is injective and that order comparisons are on numbers. *)
(***************************************************************************)
EXTENDS SLIT

NormS(a) == Len(a.values) = 0 => a = EmptyStage
RLTy(m) == m.mlastLog.term \in Nat /\ m.mlastLog.index \in Nat
RVShape(m) == m = [mtype |-> m.mtype, mterm |-> m.mterm, mvoteGranted |-> m.mvoteGranted, mlog |-> m.mlog,
                   mstageLog |-> m.mstageLog, msource |-> m.msource, mdest |-> m.mdest]
EXm(m) == /\ m.mtype = RequestVoteResponse => RVShape(m) /\ (\A u \in Nat : NormS(m.mstageLog[u]))
          /\ m.mtype = RequestLeadershipRequest => RLTy(m)

EX == /\ \A i \in Server : \A u \in Nat : NormS(stageLog[i][u])
      /\ \A i \in Server : \A j \in Server : \A u \in Nat : NormS(voterStageLog[i][j][u])
      /\ \A m \in DOMAIN messages : EXm(m)

NM == \A m \in DOMAIN messages' : m \in DOMAIN messages \/ EXm(m)

LEMMA EXInit == PInit => EX
<1> SUFFICES ASSUME PInit PROVE EX  OBVIOUS
<1>1. stageLog = [i \in Server |-> [u \in Nat |-> EmptyStage]]
      /\ voterStageLog = [i \in Server |-> [j \in Server |-> [u \in Nat |-> EmptyStage]]]
      /\ DOMAIN messages = {}
  BY DEF PInit, Init, InitStageVars, InitCandidateVars, Term
<1> QED BY <1>1 DEF EX, NormS

LEMMA NMFrom ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A x \in S : EXm(x)
  PROVE  NM
BY DEF NM

\* If the type is neither RequestVoteResponse nor RequestLeadershipRequest, EXm is trivial
LEMMA EXmOther ==
  ASSUME NEW x, x.mtype # RequestVoteResponse, x.mtype # RequestLeadershipRequest
  PROVE  EXm(x)
BY DEF EXm

LEMMA EXGen ==
  ASSUME EX,
         \A i \in Server : \A u \in Nat : NormS(stageLog'[i][u]),
         \A i \in Server : \A j \in Server : \A u \in Nat : NormS(voterStageLog'[i][j][u]),
         NM
  PROVE  EX'
<1>1. \A m \in DOMAIN messages' : EXm(m)'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE EXm(m)'  OBVIOUS
  <2>1. CASE m \in DOMAIN messages  BY <2>1 DEF EX, EXm, RVShape, RLTy, NormS
  <2>2. CASE EXm(m)  BY <2>2 DEF EXm, RVShape, RLTy, NormS
  <2> QED BY <2>1, <2>2 DEF NM
<1> QED BY <1>1 DEF EX

\* Actions that leave the stage variables unchanged
LEMMA EXStatic ==
  ASSUME EX, stageLog' = stageLog, voterStageLog' = voterStageLog, NM
  PROVE  EX'
BY EXGen DEF EX

LEMMA EXRestartTimeout ==
  ASSUME EX, PFa, NEW i \in Server, stageLog' = stageLog,
         voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]], NM
  PROVE  EX'
<1>1. \A a \in Server : \A b \in Server : \A u \in Nat :
        voterStageLog'[a][b][u] = IF a = i THEN EmptyStage ELSE voterStageLog[a][b][u]
  BY DEF PFa
<1>2. \A a \in Server : \A b \in Server : \A u \in Nat : NormS(voterStageLog'[a][b][u])
  BY <1>1 DEF EX, NormS, EmptyStage
<1> QED BY <1>2, EXGen DEF EX

\* General form of the actions that extend a sequence (Proleptor in ClientRequest, acceptance)
LEMMA EXGrow ==
  ASSUME EX, PFa, NEW i \in Server, NEW u \in Nat, NEW new \in SetS,
         Len(new.values) > 0 \/ new = stageLog[i][u],
         stageLog' = [stageLog EXCEPT ![i][u] = new], voterStageLog' = voterStageLog, NM
  PROVE  EX'
<1>1. \A a \in Server : \A w \in Nat : stageLog'[a][w] = IF a = i /\ w = u THEN new ELSE stageLog[a][w]
  BY DEF PFa
<1>2. \A a \in Server : \A w \in Nat : NormS(stageLog'[a][w])
  <2> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat PROVE NormS(stageLog'[a][w])  OBVIOUS
  <2>1. CASE a = i /\ w = u
    <3>1. CASE Len(new.values) > 0
      <4>1. Len(new.values) \in Nat  BY SetSFacts
      <4> QED BY <3>1, <4>1, <2>1, <1>1 DEF NormS
    <3>2. CASE new = stageLog[i][u]  BY <3>2, <2>1, <1>1 DEF EX
    <3> QED BY <3>1, <3>2
  <2>2. CASE ~(a = i /\ w = u)  BY <2>2, <1>1 DEF EX
  <2> QED BY <2>1, <2>2
<1> QED BY <1>2, EXGen DEF EX

LEMMA EXMerge ==
  ASSUME EX, PFa, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = RequestVoteResponse,
         stageLog' = stageLog,
         voterStageLog' = [voterStageLog EXCEPT ![i][j] =
                              [w \in Nat |-> LongerStage(voterStageLog[i][j][w], m.mstageLog[w])]], NM
  PROVE  EX'
<1>1. \A a \in Server : \A b \in Server : \A w \in Nat :
        voterStageLog'[a][b][w] = IF a = i /\ b = j THEN LongerStage(voterStageLog[i][j][w], m.mstageLog[w])
                                  ELSE voterStageLog[a][b][w]
  BY DEF PFa
<1>2. \A w \in Nat : NormS(m.mstageLog[w])  BY DEF EX, EXm
<1>3. \A a \in Server : \A b \in Server : \A w \in Nat : NormS(voterStageLog'[a][b][w])
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW w \in Nat PROVE NormS(voterStageLog'[a][b][w])  OBVIOUS
  <2>1. CASE a = i /\ b = j
    <3>1. voterStageLog'[a][b][w] = voterStageLog[i][j][w] \/ voterStageLog'[a][b][w] = m.mstageLog[w]
      BY <2>1, <1>1 DEF LongerStage
    <3> QED BY <3>1, <1>2 DEF EX
  <2>2. CASE ~(a = i /\ b = j)  BY <2>2, <1>1 DEF EX
  <2> QED BY <2>1, <2>2
<1> QED BY <1>3, EXGen DEF EX

LEMMA EXStaticS ==
  ASSUME EX, UNCHANGED <<stageLog, voterStageLog>>,
         NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A x \in S : EXm(x)
  PROVE  EX'
<1>1. NM  BY NMFrom
<1> QED BY <1>1, EXStatic

LEMMA EXStep ==
  ASSUME TypeOK, TypeOK', ITN, EX, PNext
  PROVE  EX'
<1>0. PFa /\ PFf /\ PFh  BY DEF ITN, PF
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
  <2>2. voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]]
        /\ stageLog' = stageLog /\ messages' = messages
    BY <2>1 DEF Restart, Term
  <2>3. NM  BY <2>2 DEF NM
  <2> QED BY <2>2, <2>3, <1>0, EXRestartTimeout
<1>3. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>3
  <2>2. voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]]
        /\ stageLog' = stageLog /\ messages' = messages
    BY <2>1 DEF Timeout, Term, stageVars
  <2>3. NM  BY <2>2 DEF NM
  <2> QED BY <2>2, <2>3, <1>0, EXRestartTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>0. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest /\ RequestVote(i, j)  BY <2>0 DEF RequestVote
  <2>2. UNCHANGED <<stageLog, voterStageLog>>  BY <2>1 DEF RequestVote, candidateVars, stageVars
  <2>3. EXm(m)  BY <2>1, MsgDistinct, EXmOther
  <2>4. DOMAIN messages' \subseteq DOMAIN messages \cup {m}  BY <2>1, SendDomain
  <2> QED BY <2>2, <2>3, <2>4, EXStaticS
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2>2. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest /\ m.mlastLog = LastLog(log[i])  BY <2>1 DEF RequestLeadership
  <2>3. UNCHANGED <<stageLog, voterStageLog>>  BY <2>1 DEF RequestLeadership, candidateVars, stageVars
  <2>4. Typed(log[i])  BY DEF ITN, LP, L1
  <2>5. RLTy(m)  BY <2>2, <2>4, TypedLen, TypedLastTerm DEF LastLog, RLTy
  <2>6. EXm(m)  BY <2>2, <2>5, MsgDistinct DEF EXm
  <2> QED BY <2>2, <2>3, <2>6, SendDomain, EXStaticS
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>0. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2>1. PICK xlog : StartLeadership(i, xlog)
    BY <2>0 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
  <2>2. UNCHANGED <<stageLog, voterStageLog, messages>>  BY <2>1 DEF StartLeadership, candidateVars, stageVars
  <2> QED BY <2>2, EXStaticS
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2>2. CASE state[i] = Leader
    <3>1. UNCHANGED <<stageLog, voterStageLog, messages>>
      BY <2>1, <2>2, StateAssm DEF ClientRequest, candidateVars, stageVars
    <3> QED BY <3>1, EXStaticS
  <2>3. CASE state[i] = Proleptor
    <3> DEFINE u == currentTerm[i]
    <3> DEFINE s == stageLog[i][u]
    <3> DEFINE new == IF s.values = << >>
                      THEN [baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), values |-> << v >>]
                      ELSE [s EXCEPT !.values = Append(s.values, v)]
    <3>1. stageLog' = [stageLog EXCEPT ![i][u] = new] /\ UNCHANGED <<messages, voterStageLog>>
      BY <2>1, <2>3, StateAssm DEF ClientRequest, candidateVars
    <3>2. u \in Nat /\ s \in SetS /\ Typed(log[i])  BY DEF TypeOK, PFa, ITN, PF, LP, L1
    <3>3. Len(log[i]) \in Nat /\ LastTerm(log[i]) \in Nat /\ Len(s.values) \in Nat
      BY <3>2, TypedLen, TypedLastTerm, SetSFacts
    <3>4. new \in SetS /\ Len(new.values) > 0
      <4>1. CASE s.values = << >>
        <5>1. << v >> \in Seq(Value) /\ Len(<< v >>) = 1  BY SingleSeq
        <5> QED BY <4>1, <5>1, <3>3 DEF SetS
      <4>2. CASE s.values # << >>
        <5>1. Len(s.values) > 0  BY <4>2, <3>3, <3>2, EmptySeq, SetSFacts
        <5>2. s.baseIndex \in Nat /\ s.baseTerm \in Nat  BY <3>2 DEF SetS
        <5>3. new = [baseIndex |-> s.baseIndex, baseTerm |-> s.baseTerm, values |-> Append(s.values, v)]
          BY <4>2, <3>2 DEF SetS
        <5>4. Append(s.values, v) \in Seq(Value) /\ Len(Append(s.values, v)) = Len(s.values) + 1
          BY <3>2, <3>3, SetSFacts, AppendProperties
        <5> QED BY <5>1, <5>2, <5>3, <5>4, <3>3 DEF SetS
      <4> QED BY <4>1, <4>2
    <3>5. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <3>1
    <3>6. NM  BY <3>5, NMFrom
    <3> QED BY <3>1, <3>2, <3>4, <3>6, <1>0, EXGrow
  <2> QED BY <2>1, <2>2, <2>3 DEF ClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>0. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest /\ AppendStageEntries(i, j)  BY <2>0 DEF AppendStageEntries
  <2>2. UNCHANGED <<stageLog, voterStageLog>>  BY <2>1 DEF AppendStageEntries, candidateVars, stageVars
  <2> QED BY <2>1, <2>2, MsgDistinct, EXmOther, SendDomain, EXStaticS
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1, EXStaticS DEF AdvanceCommitIndex, candidateVars, stageVars
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>0. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ AppendEntries(i, j)  BY <2>0 DEF AppendEntries
  <2>2. UNCHANGED <<stageLog, voterStageLog>>  BY <2>1 DEF AppendEntries, candidateVars, stageVars
  <2> QED BY <2>1, <2>2, MsgDistinct, EXmOther, SendDomain, EXStaticS
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2>2. UNCHANGED <<stageLog, voterStageLog>>  BY <2>1 DEF DuplicateMessage, candidateVars, stageVars
  <2>3. EXm(m)  BY DEF EX
  <2> QED BY <2>1, <2>2, <2>3, SendDomain, EXStaticS DEF DuplicateMessage
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2>2. UNCHANGED <<stageLog, voterStageLog>>  BY <2>1 DEF DropMessage, candidateVars, stageVars
  <2>3. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <2>1, DiscardDomain DEF DropMessage
  <2> QED BY <2>2, <2>3, EXStaticS
<1>13. CASE \E m \in DOMAIN messages : Receive(m)
  <2>1. PICK m \in DOMAIN messages : Receive(m)  BY <1>13
  <2> DEFINE i == m.mdest
  <2> DEFINE j == m.msource
  <2>2. i \in Server /\ j \in Server  BY <2>1 DEF TypeOK, MsgOK
  <2>3. Receive(m) <=> (
          \/ UpdateTerm(i, j, m)
          \/ m.mtype = RequestVoteRequest /\ HandleRequestVoteRequest(i, j, m)
          \/ m.mtype = RequestVoteResponse /\ (DropStaleResponse(i, j, m) \/ HandleRequestVoteResponse(i, j, m))
          \/ m.mtype = RequestLeadershipRequest /\ HandleRequestLeadershipRequest(i, j, m)
          \/ m.mtype = RequestLeadershipResponse /\ (DropStaleResponse(i, j, m) \/ HandleRequestLeadershipResponse(i, j, m))
          \/ m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(i, j, m)
          \/ m.mtype = AppendEntriesResponse /\ (DropStaleResponse(i, j, m) \/ HandleAppendEntriesResponse(i, j, m))
          \/ m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(i, j, m)
          \/ m.mtype = AppendStageEntriesResponse /\ (DropStaleResponse(i, j, m) \/ HandleAppendStageEntriesResponse(i, j, m)))
    BY DEF Receive
  \* Skeleton-only actions (the stage variables are unchanged, and messages only decrease or one message satisfying the type EXm is added)
  <2>4. UpdateTerm(i, j, m) => EX'
    <3> SUFFICES ASSUME UpdateTerm(i, j, m) PROVE EX'  OBVIOUS
    <3>1. UNCHANGED <<stageLog, voterStageLog, messages>>  BY DEF UpdateTerm, candidateVars, stageVars
    <3> QED BY <3>1, EXStaticS
  <2>5. DropStaleResponse(i, j, m) => EX'
    <3> SUFFICES ASSUME DropStaleResponse(i, j, m) PROVE EX'  OBVIOUS
    <3>1. UNCHANGED <<stageLog, voterStageLog>>  BY DEF DropStaleResponse, candidateVars, stageVars
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF DropStaleResponse
    <3> QED BY <3>1, <3>2, EXStaticS
  <2>6. HandleRequestVoteRequest(i, j, m) => EX'
    <3> SUFFICES ASSUME HandleRequestVoteRequest(i, j, m) PROVE EX'  OBVIOUS
    <3>1. PICK r : Reply(r, m) /\ r = [mtype |-> RequestVoteResponse, mterm |-> currentTerm[i],
                    mvoteGranted |-> r.mvoteGranted, mlog |-> log[i],
                    mstageLog |-> PastStageLog(i, m.mterm), msource |-> i, mdest |-> j]
      BY DEF HandleRequestVoteRequest
    <3>2. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleRequestVoteRequest, candidateVars, stageVars
    <3>3. r.mtype = RequestVoteResponse /\ r.mstageLog = PastStageLog(i, m.mterm)  BY <3>1
    <3>4. \A u \in Nat : NormS(r.mstageLog[u])
      <4> SUFFICES ASSUME NEW u \in Nat PROVE NormS(r.mstageLog[u])  OBVIOUS
      <4>1. r.mstageLog[u] = IF u < m.mterm /\ ProleptorOf(u) # i THEN stageLog[i][u] ELSE EmptyStage
        BY <3>3 DEF PastStageLog, Term
      <4> QED BY <4>1, <2>2 DEF EX, NormS, EmptyStage
    <3>5. EXm(r)  BY <3>1, <3>3, <3>4, MsgDistinct DEF EXm, RVShape
    <3> QED BY <3>1, <3>2, <3>5, ReplyDomain, EXStaticS
  <2>7. m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(i, j, m) => EX'
    <3> SUFFICES ASSUME m.mtype = RequestVoteResponse, HandleRequestVoteResponse(i, j, m) PROVE EX'  OBVIOUS
    <3>1. stageLog' = stageLog
          /\ voterStageLog' = [voterStageLog EXCEPT ![i][j] =
                [w \in Nat |-> LongerStage(voterStageLog[i][j][w], m.mstageLog[w])]]
      BY DEF HandleRequestVoteResponse, stageVars, Term
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestVoteResponse
    <3>3. NM  BY <3>2, NMFrom
    <3> QED BY <3>1, <3>3, <2>2, <1>0, EXMerge
  <2>8. HandleRequestLeadershipRequest(i, j, m) => EX'
    <3> SUFFICES ASSUME HandleRequestLeadershipRequest(i, j, m) PROVE EX'  OBVIOUS
    <3>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
    <3>2. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleRequestLeadershipRequest, candidateVars, stageVars
    <3> QED BY <3>1, <3>2, MsgDistinct, EXmOther, ReplyDomain, EXStaticS
  <2>9. HandleRequestLeadershipResponse(i, j, m) => EX'
    <3> SUFFICES ASSUME HandleRequestLeadershipResponse(i, j, m) PROVE EX'  OBVIOUS
    <3>1. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleRequestLeadershipResponse, stageVars
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleRequestLeadershipResponse
    <3> QED BY <3>1, <3>2, EXStaticS
  <2>10. HandleAppendEntriesRequest(i, j, m) => EX'
    <3> SUFFICES ASSUME HandleAppendEntriesRequest(i, j, m) PROVE EX'  OBVIOUS
    <3>1. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleAppendEntriesRequest, candidateVars, stageVars
    <3>2. \/ UNCHANGED messages \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
      BY DEF HandleAppendEntriesRequest
    <3>3. CASE UNCHANGED messages  BY <3>1, <3>3, EXStaticS
    <3>4. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
      <4>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <3>4
      <4>2. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <4>1, ReplyDomain
      <4>3. EXm(r)  BY <4>1, MsgDistinct, EXmOther
      <4> QED BY <3>1, <4>2, <4>3, EXStaticS
    <3> QED BY <3>2, <3>3, <3>4
  <2>11. HandleAppendEntriesResponse(i, j, m) => EX'
    <3> SUFFICES ASSUME HandleAppendEntriesResponse(i, j, m) PROVE EX'  OBVIOUS
    <3>1. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleAppendEntriesResponse, candidateVars, stageVars
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
    <3> QED BY <3>1, <3>2, EXStaticS
  <2>12. m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(i, j, m) => EX'
    <3> SUFFICES ASSUME m.mtype = AppendStageEntriesRequest, HandleAppendStageEntriesRequest(i, j, m) PROVE EX'  OBVIOUS
    <3> DEFINE u == m.mterm
    <3> DEFINE e == m.mentry
    <3> DEFINE s == stageLog[i][u]
    <3> DEFINE new == IF Len(s.values) = e.seq - 1
                      THEN [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)]
                      ELSE s
    <3>1. CASE ~(/\ CanVoteForProleptor(i, j, m.mterm)
                 /\ Len(s.values) >= e.seq - 1
                 /\ Len(log[i]) = e.baseIndex
                 /\ LastTerm(log[i]) = e.baseTerm
                 /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, m.mterm)))
      <4>1. UNCHANGED <<stageLog, voterStageLog>> /\ Discard(m)
        BY <3>1 DEF HandleAppendStageEntriesRequest, candidateVars, stageVars
      <4>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <4>1, DiscardDomain
      <4> QED BY <4>1, <4>2, EXStaticS
    <3>2. CASE /\ CanVoteForProleptor(i, j, m.mterm)
               /\ Len(s.values) >= e.seq - 1
               /\ Len(log[i]) = e.baseIndex
               /\ LastTerm(log[i]) = e.baseTerm
               /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, m.mterm))
      <4>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse
                     /\ stageLog' = [stageLog EXCEPT ![i][u] = new] /\ UNCHANGED voterStageLog
        BY <3>2 DEF HandleAppendStageEntriesRequest, candidateVars, stageVars
      <4>2. ASEMsg(m)  BY <1>0 DEF PFf
      <4>3. e \in [term : Nat, seq : Nat, baseIndex : Nat, baseTerm : Nat, value : Value] /\ 1 <= e.seq
        BY <4>2 DEF ASEMsg
      <4>4. s \in SetS /\ u \in Nat  BY <4>2, <1>0 DEF PFa, ASEMsg, TypeOK, MsgOK
      <4>5. Len(s.values) \in Nat  BY <4>4, SetSFacts
      <4>6. new \in SetS /\ (Len(new.values) > 0 \/ new = s)
        <5>1. CASE Len(s.values) = e.seq - 1
          <6>1. Append(s.values, e.value) \in Seq(Value) /\ Len(Append(s.values, e.value)) = Len(s.values) + 1
            BY <4>3, <4>4, <4>5, SetSFacts, AppendProperties
          <6> QED BY <5>1, <6>1, <4>3, <4>5 DEF SetS
        <5>2. CASE ~(Len(s.values) = e.seq - 1)  BY <5>2, <4>4
        <5> QED BY <5>1, <5>2
      <4>7. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <4>1, ReplyDomain
      <4>8. EXm(r)  BY <4>1, MsgDistinct, EXmOther
      <4>9. NM  BY <4>7, <4>8, NMFrom
      <4>10. voterStageLog' = voterStageLog  BY <4>1
      <4>11. i \in Server  BY <2>2
      <4> QED BY <4>1, <4>4, <4>6, <4>9, <4>10, <4>11, <1>0, EXGrow
    <3> QED BY <3>1, <3>2
  <2>13. HandleAppendStageEntriesResponse(i, j, m) => EX'
    <3> SUFFICES ASSUME HandleAppendStageEntriesResponse(i, j, m) PROVE EX'  OBVIOUS
    <3>1. UNCHANGED <<stageLog, voterStageLog>>  BY DEF HandleAppendStageEntriesResponse, candidateVars, stageVars
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
    <3> QED BY <3>1, <3>2, EXStaticS
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

THEOREM EXThm == PSpec => [](TypeOK /\ Inv /\ ITNa /\ EX)
<1>1. PSpec => [](TypeOK /\ Inv /\ ITNa)  BY ITNThm
<1>2. PInit => EX  BY EXInit
<1>3. TypeOK /\ Inv /\ ITNa /\ EX /\ [PNext]_<<vars, vh>> => EX'
  <2> SUFFICES ASSUME TypeOK, Inv, ITNa, EX, [PNext]_<<vars, vh>> PROVE EX'  OBVIOUS
  <2>1. CASE PNext
    <3>1. TypeOK'  BY <2>1, StepInv
    <3> QED BY <2>1, <3>1, EXStep DEF ITNa
  <2>2. CASE UNCHANGED <<vars, vh>>
    BY <2>2 DEF EX, EXm, RVShape, RLTy, NormS, vars, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF PSpec
=============================================================================
