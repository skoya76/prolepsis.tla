------------------------------ MODULE ProlepsisIT ------------------------------
(***************************************************************************)
(* Typing invariant IT of the full state (logs, stage entries, messages,   *)
(* election records), proved inductive for the history-extended spec       *)
(* PInit / PNext.  Later modules assume IT to reason about sequences.      *)
(***************************************************************************)
EXTENDS ProlepsisTypes

\* All eight message types are pairwise distinct (the spec dispatches on mtype).
ASSUME MsgDistinct ==
  /\ RequestVoteRequest # RequestVoteResponse
  /\ RequestVoteRequest # RequestLeadershipRequest
  /\ RequestVoteRequest # RequestLeadershipResponse
  /\ RequestVoteRequest # AppendEntriesRequest
  /\ RequestVoteRequest # AppendEntriesResponse
  /\ RequestVoteRequest # AppendStageEntriesRequest
  /\ RequestVoteRequest # AppendStageEntriesResponse
  /\ RequestVoteResponse # RequestLeadershipRequest
  /\ RequestVoteResponse # RequestLeadershipResponse
  /\ RequestVoteResponse # AppendEntriesRequest
  /\ RequestVoteResponse # AppendEntriesResponse
  /\ RequestVoteResponse # AppendStageEntriesRequest
  /\ RequestVoteResponse # AppendStageEntriesResponse
  /\ RequestLeadershipRequest # RequestLeadershipResponse
  /\ RequestLeadershipRequest # AppendEntriesRequest
  /\ RequestLeadershipRequest # AppendEntriesResponse
  /\ RequestLeadershipRequest # AppendStageEntriesRequest
  /\ RequestLeadershipRequest # AppendStageEntriesResponse
  /\ RequestLeadershipResponse # AppendEntriesRequest
  /\ RequestLeadershipResponse # AppendEntriesResponse
  /\ RequestLeadershipResponse # AppendStageEntriesRequest
  /\ RequestLeadershipResponse # AppendStageEntriesResponse
  /\ AppendEntriesRequest # AppendEntriesResponse
  /\ AppendEntriesRequest # AppendStageEntriesRequest
  /\ AppendEntriesRequest # AppendStageEntriesResponse
  /\ AppendEntriesResponse # AppendStageEntriesRequest
  /\ AppendEntriesResponse # AppendStageEntriesResponse
  /\ AppendStageEntriesRequest # AppendStageEntriesResponse

StgOK(e) == /\ e.term \in Nat /\ e.seq \in Nat /\ e.seq >= 1
            /\ e.baseIndex \in Nat /\ e.baseTerm \in Nat

MTy(m) ==
  /\ m.msource \in Server
  /\ m.mtype = AppendEntriesRequest =>
       Typed(m.mentries) /\ Typed(m.mlog) /\ m.mprevLogIndex \in Nat
  /\ m.mtype = AppendEntriesResponse => m.mmatchIndex \in Nat
  /\ m.mtype = AppendStageEntriesRequest => m.mentry \in stageEntries[m.msource]
  /\ m.mtype = RequestVoteResponse => m.mstageEntries \subseteq stageEntries[m.msource]

I0 == /\ DOMAIN log = Server /\ DOMAIN stageEntries = Server
      /\ nextIndex \in [Server -> [Server -> Nat]]
      /\ DOMAIN voterStageEntries = Server
      /\ \A i \in Server : DOMAIN voterStageEntries[i] = Server
I1 == \A i \in Server : Typed(log[i])
I2 == \A i, j \in Server : nextIndex[i][j] >= 1
I3 == \A i \in Server : \A e \in stageEntries[i] : StgOK(e)
I4 == \E B \in Nat : \A i \in Server : \A e \in stageEntries[i] :
          e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
I5 == \A i, j \in Server : \A e \in voterStageEntries[i][j] : \E k \in Server : e \in stageEntries[k]
I6 == \A m \in DOMAIN messages : MTy(m)
I7 == \A e \in elections : e.eterm \in Nat /\ e.eleader \in Server /\ Typed(e.elog)

ITb == I0 /\ I1 /\ I2 /\ I3 /\ I4 /\ I5 /\ I6 /\ I7

IT == ITb /\ \A l \in allLogs : Typed(l)

THEOREM InitIT == PInit => TypeOK /\ IT
<1> SUFFICES ASSUME PInit PROVE TypeOK /\ IT  OBVIOUS
<1>1. log = [i \in Server |-> << >>] /\ nextIndex = [i \in Server |-> [j \in Server |-> 1]]
      /\ stageEntries = [i \in Server |-> {}] /\ voterStageEntries = [i \in Server |-> [j \in Server |-> {}]]
      /\ elections = {} /\ allLogs = {} /\ DOMAIN messages = {}
  BY DEF PInit, Init, InitHistoryVars, InitLogVars, InitLeaderVars, InitStageVars, InitCandidateVars
<1>2. TypeOK  BY InitInv
<1>3. I4  BY <1>1 DEF I4
<1> QED BY <1>1, <1>2, <1>3, TypedEmpty DEF IT, ITb, I0, I1, I2, I3, I5, I6, I7

StageMono == \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]

\* Generic message-bag preservation.
LEMMA I6Pres ==
  ASSUME I6, StageMono, NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S,
         \A m \in S : MTy(m)'
  PROVE  I6'
<1> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE MTy(m)'  BY DEF I6
<1>1. CASE m \in S  BY <1>1
<1>2. CASE m \in DOMAIN messages
  <2>1. MTy(m)  BY <1>2 DEF I6
  <2>2. m.msource \in Server  BY <2>1 DEF MTy
  <2>3. stageEntries[m.msource] \subseteq stageEntries'[m.msource]  BY <2>2 DEF StageMono
  <2> QED BY <2>1, <2>3 DEF MTy
<1> QED BY <1>1, <1>2

\* actions that leave everything except messages unchanged
LEMMA ITbMsgOnly ==
  ASSUME ITb, UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>,
         NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : MTy(m)'
  PROVE  ITb'
<1>1. StageMono  BY DEF StageMono
<1>2. I6'  BY <1>1, I6Pres DEF ITb
<1> QED BY <1>2 DEF ITb, I0, I1, I2, I3, I4, I5, I7

LEMMA ITRestart ==
  ASSUME ITb, NEW i \in Server, Restart(i)
  PROVE  ITb'
<1>0. UNCHANGED <<messages, log, stageEntries, elections>>  BY DEF Restart
<1>1. nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> 1]]  BY DEF Restart
<1>2. voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]  BY DEF Restart
<1>3. nextIndex' \in [Server -> [Server -> Nat]]  BY <1>1 DEF ITb, I0
<1>4. \A a \in Server : DOMAIN voterStageEntries'[a] = Server  BY <1>2 DEF ITb, I0
<1>5. DOMAIN voterStageEntries' = Server  BY <1>2 DEF ITb, I0
<1>6. I2'  BY <1>1, <1>3 DEF ITb, I0, I2
<1>7. I5'  BY <1>0, <1>2 DEF ITb, I0, I5
<1>8. I6'  BY <1>0 DEF ITb, I6, MTy
<1> QED BY <1>0, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8 DEF ITb, I0, I1, I3, I4, I7


LEMMA ITbSend ==
  ASSUME ITb, UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>,
         NEW m, Send(m), MTy(m)'
  PROVE  ITb'
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain
<1> QED BY <1>1, ITbMsgOnly

LEMMA ITbReply ==
  ASSUME ITb, UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>,
         NEW m, NEW r, Reply(m, r), MTy(m)'
  PROVE  ITb'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {m}  BY ReplyDomain
<1> QED BY <1>1, ITbMsgOnly

LEMMA ITbDiscard ==
  ASSUME ITb, UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>,
         NEW m, Discard(m)
  PROVE  ITb'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain
<1> QED BY <1>1, ITbMsgOnly

LEMMA ITTimeout ==
  ASSUME ITb, NEW i \in Server, Timeout(i)
  PROVE  ITb'
<1>0. UNCHANGED <<messages, log, stageEntries, elections, nextIndex>>
  BY DEF Timeout, leaderVars, logVars
<1>2. voterStageEntries' = [voterStageEntries EXCEPT ![i] = [j \in Server |-> {}]]  BY DEF Timeout
<1>4. \A a \in Server : DOMAIN voterStageEntries'[a] = Server  BY <1>2 DEF ITb, I0
<1>5. DOMAIN voterStageEntries' = Server  BY <1>2 DEF ITb, I0
<1>7. I5'  BY <1>0, <1>2 DEF ITb, I0, I5
<1>8. I6'  BY <1>0 DEF ITb, I6, MTy
<1> QED BY <1>0, <1>4, <1>5, <1>7, <1>8 DEF ITb, I0, I1, I2, I3, I4, I7

LEMMA ITRequestVote ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, RequestVote(i, j)
  PROVE  ITb'
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest /\ m.msource = i  BY DEF RequestVote
<1>2. MTy(m)'  BY <1>1, MsgDistinct DEF MTy
<1> QED BY <1>1, <1>2, ITbSend DEF RequestVote, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITRequestLeadership ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, RequestLeadership(i, j)
  PROVE  ITb'
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest /\ m.msource = i  BY DEF RequestLeadership
<1>2. MTy(m)'  BY <1>1, MsgDistinct DEF MTy
<1> QED BY <1>1, <1>2, ITbSend DEF RequestLeadership, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITAppendStageEntries ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)
  PROVE  ITb'
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest /\ m.msource = i
              /\ m.mentry \in stageEntries[i]
  BY DEF AppendStageEntries, StageEntriesOfTerm
<1>2. MTy(m)'
  <2>1. UNCHANGED stageEntries  BY DEF AppendStageEntries, stageVars
  <2> QED BY <1>1, <2>1, MsgDistinct DEF MTy
<1> QED BY <1>1, <1>2, ITbSend DEF AppendStageEntries, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITAppendEntries ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, AppendEntries(i, j)
  PROVE  ITb'
<1> USE DEF AppendEntries
<1>0. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1 /\ Typed(log[i])  BY DEF ITb, I0, I1, I2
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ m.msource = i
       /\ m.mlog = log[i] /\ m.mprevLogIndex = nextIndex[i][j] - 1
       /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
  OBVIOUS
<1>2. Len(log[i]) \in Nat  BY <1>0, TypedLen
<1>3. Min({Len(log[i]), nextIndex[i][j]}) \in Nat /\ Min({Len(log[i]), nextIndex[i][j]}) <= Len(log[i])
  BY <1>0, <1>2, MinTwo
<1>4. Typed(m.mentries)
  BY <1>0, <1>1, <1>3, TypedSubSeq
<1>5. MTy(m)'
  <2>1. UNCHANGED <<log, stageEntries>>  BY DEF AppendEntries, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2> QED BY <1>0, <1>1, <1>4, <2>1, MsgDistinct DEF MTy
<1> QED BY <1>1, <1>5, ITbSend DEF serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITAdvanceCommitIndex ==
  ASSUME ITb, NEW i \in Server, AdvanceCommitIndex(i)
  PROVE  ITb'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF AdvanceCommitIndex
<1> QED BY ITbMsgOnly, <1>1 DEF AdvanceCommitIndex, serverVars, candidateVars, leaderVars, stageVars

LEMMA ITDuplicate ==
  ASSUME ITb, NEW m \in DOMAIN messages, DuplicateMessage(m)
  PROVE  ITb'
<1>1. MTy(m)'
  <2>1. MTy(m)  BY DEF ITb, I6
  <2>2. UNCHANGED stageEntries  BY DEF DuplicateMessage, stageVars
  <2>3. m.msource \in Server  BY <2>1 DEF MTy
  <2> QED BY <2>1, <2>2 DEF MTy
<1> QED BY <1>1, ITbSend DEF DuplicateMessage, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITDrop ==
  ASSUME ITb, NEW m \in DOMAIN messages, DropMessage(m)
  PROVE  ITb'
BY ITbDiscard DEF DropMessage, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITDropStale ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m, DropStaleResponse(i, j, m)
  PROVE  ITb'
BY ITbDiscard DEF DropStaleResponse, serverVars, candidateVars, leaderVars, logVars, stageVars


-----------------------------------------------------------------------------
(* Pure set-level lemmas about MaxStageEntrySeq, LatestStageEntry and      *)
(* CanonicalLogEntries on typed, bounded sets of stage entries.            *)

StgSet(E) == \A e \in E : StgOK(e)
BoundOK(E) == \E B \in Nat : \A e \in E : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B

LEMMA MaxSeqProps ==
  ASSUME NEW E, StgSet(E), BoundOK(E), NEW u \in Nat
  PROVE  /\ MaxStageEntrySeq(E, u) \in Nat
         /\ (\A e \in StageEntriesOfTerm(E, u) : e.seq <= MaxStageEntrySeq(E, u))
         /\ StageEntriesOfTerm(E, u) # {} =>
              (MaxStageEntrySeq(E, u) >= 1
               /\ (\E e \in StageEntriesOfTerm(E, u) : e.seq = MaxStageEntrySeq(E, u)))
<1> DEFINE T == {0} \cup {e.seq : e \in StageEntriesOfTerm(E, u)}
<1>1. PICK B \in Nat : \A e \in E : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
  BY DEF BoundOK
<1>2. T \in SUBSET Nat  BY DEF StgSet, StgOK, StageEntriesOfTerm
<1>3. \A x \in T : x <= B  BY <1>1 DEF StageEntriesOfTerm
<1>4. T # {}  OBVIOUS
<1>5. Max(T) \in T /\ \A x \in T : x <= Max(T)  BY <1>2, <1>3, <1>4, MaxProps
<1>6. MaxStageEntrySeq(E, u) = Max(T)  BY DEF MaxStageEntrySeq
<1>7. MaxStageEntrySeq(E, u) \in Nat  BY <1>2, <1>5, <1>6
<1>8. \A e \in StageEntriesOfTerm(E, u) : e.seq <= MaxStageEntrySeq(E, u)  BY <1>5, <1>6
<1>9. ASSUME StageEntriesOfTerm(E, u) # {}
      PROVE  MaxStageEntrySeq(E, u) >= 1
             /\ (\E e \in StageEntriesOfTerm(E, u) : e.seq = MaxStageEntrySeq(E, u))
  <2>1. PICK e0 \in StageEntriesOfTerm(E, u) : TRUE  BY <1>9
  <2>2. e0.seq >= 1  BY <2>1 DEF StgSet, StgOK, StageEntriesOfTerm
  <2>3. MaxStageEntrySeq(E, u) >= e0.seq  BY <2>1, <1>8
  <2>4. MaxStageEntrySeq(E, u) >= 1  BY <2>2, <2>3, <2>1, <1>7 DEF StgSet, StgOK, StageEntriesOfTerm
  <2>5. MaxStageEntrySeq(E, u) \in T  BY <1>5, <1>6
  <2> QED BY <2>4, <2>5
<1> QED BY <1>7, <1>8, <1>9

LEMMA CLETyped ==
  ASSUME NEW E, StgSet(E), BoundOK(E), NEW u \in Nat
  PROVE  /\ Typed(CanonicalLogEntries(E, u))
         /\ Len(CanonicalLogEntries(E, u)) = MaxStageEntrySeq(E, u)
         /\ \A k \in 1..MaxStageEntrySeq(E, u) :
              CanonicalLogEntries(E, u)[k] =
                [term |-> u,
                 value |-> (CHOOSE entry \in StageEntriesOfTerm(E, u) : entry.seq = k).value,
                 canonicalized |-> TRUE]
<1>1. MaxStageEntrySeq(E, u) \in Nat  BY MaxSeqProps
<1> DEFINE g(k) == [term |-> u,
                    value |-> (CHOOSE entry \in StageEntriesOfTerm(E, u) : entry.seq = k).value,
                    canonicalized |-> TRUE]
<1>2. \A k \in 1..MaxStageEntrySeq(E, u) : Ent(g(k))  BY DEF Ent
<1>3. CanonicalLogEntries(E, u) = [k \in 1..MaxStageEntrySeq(E, u) |-> g(k)]
  BY DEF CanonicalLogEntries
<1>4. Typed([k \in 1..MaxStageEntrySeq(E, u) |-> g(k)])
    /\ Len([k \in 1..MaxStageEntrySeq(E, u) |-> g(k)]) = MaxStageEntrySeq(E, u)
    /\ \A k \in 1..MaxStageEntrySeq(E, u) : [k2 \in 1..MaxStageEntrySeq(E, u) |-> g(k2)][k] = g(k)
  BY <1>1, <1>2, TypedFun
<1> QED BY <1>3, <1>4

LEMMA LatestProps ==
  ASSUME NEW Z, StgSet(Z), BoundOK(Z), Z # {}
  PROVE  LET lat == LatestStageEntry(Z)
         IN /\ lat \in Z
            /\ MaxStageEntrySeq(Z, lat.term) = lat.seq
            /\ (\A e \in Z : e.term <= lat.term)
            /\ (\A e \in Z : e.term = lat.term => e.seq <= lat.seq)
<1> DEFINE TT == {e.term : e \in Z}
<1>1. PICK B \in Nat : \A e \in Z : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B  BY DEF BoundOK
<1>2. TT \in SUBSET Nat /\ TT # {} /\ \A x \in TT : x <= B  BY <1>1 DEF StgSet, StgOK
<1>3. Max(TT) \in TT /\ \A x \in TT : x <= Max(TT)  BY <1>2, MaxProps
<1> DEFINE lt == Max(TT)
<1>4. lt \in Nat  BY <1>2, <1>3
<1>5. StageEntriesOfTerm(Z, lt) # {}  BY <1>3 DEF StageEntriesOfTerm
<1>6. MaxStageEntrySeq(Z, lt) \in Nat
      /\ (\A e \in StageEntriesOfTerm(Z, lt) : e.seq <= MaxStageEntrySeq(Z, lt))
      /\ MaxStageEntrySeq(Z, lt) >= 1
      /\ (\E e \in StageEntriesOfTerm(Z, lt) : e.seq = MaxStageEntrySeq(Z, lt))
  BY <1>4, <1>5, MaxSeqProps
<1>7. LatestStageEntry(Z) = CHOOSE entry \in StageEntriesOfTerm(Z, lt) : entry.seq = MaxStageEntrySeq(Z, lt)
  BY DEF LatestStageEntry
<1>8. LatestStageEntry(Z) \in StageEntriesOfTerm(Z, lt) /\ LatestStageEntry(Z).seq = MaxStageEntrySeq(Z, lt)
  <2>1. \E entry \in StageEntriesOfTerm(Z, lt) : entry.seq = MaxStageEntrySeq(Z, lt)  BY <1>6
  <2> QED BY <2>1, <1>7
<1>9. LatestStageEntry(Z).term = lt /\ LatestStageEntry(Z) \in Z  BY <1>8 DEF StageEntriesOfTerm
<1>10. \A e \in Z : e.term <= lt  BY <1>3
<1>11. \A e \in Z : e.term = lt => e.seq <= LatestStageEntry(Z).seq
  <2> SUFFICES ASSUME NEW e \in Z, e.term = lt PROVE e.seq <= LatestStageEntry(Z).seq  OBVIOUS
  <2>1. e \in StageEntriesOfTerm(Z, lt)  BY DEF StageEntriesOfTerm
  <2> QED BY <2>1, <1>6, <1>8
<1>12. MaxStageEntrySeq(Z, LatestStageEntry(Z).term) = LatestStageEntry(Z).seq
  BY <1>8, <1>9
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12


-----------------------------------------------------------------------------
(* The remaining actions *)

LEMMA ITHandleRVReq ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m)
  PROVE  ITb'
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse /\ r.msource = i
              /\ r.mstageEntries = PastStageEntries(i, m.mterm)
  BY DEF HandleRequestVoteRequest
<1>2. UNCHANGED stageEntries  BY DEF HandleRequestVoteRequest, stageVars
<1>3. MTy(r)'
  <2>1. r.mstageEntries \subseteq stageEntries[i]  BY <1>1 DEF PastStageEntries
  <2> QED BY <1>1, <1>2, <2>1, MsgDistinct DEF MTy
<1> QED BY <1>1, <1>3, ITbReply DEF HandleRequestVoteRequest, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITHandleRLReq ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m)
  PROVE  ITb'
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse /\ r.msource = i
  BY DEF HandleRequestLeadershipRequest
<1>3. MTy(r)'  BY <1>1, MsgDistinct DEF MTy
<1> QED BY <1>1, <1>3, ITbReply DEF HandleRequestLeadershipRequest, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITHandleRLResp ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m)
  PROVE  ITb'
BY ITbDiscard DEF HandleRequestLeadershipResponse, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITHandleASEResp ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m)
  PROVE  ITb'
BY ITbDiscard DEF HandleAppendStageEntriesResponse, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITUpdateTerm ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m, UpdateTerm(i, j, m)
  PROVE  ITb'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF UpdateTerm
<1> QED BY <1>1, ITbMsgOnly DEF UpdateTerm, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITHandleRVResp ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, m.msource = j, m.mdest = i,
         HandleRequestVoteResponse(i, j, m)
  PROVE  ITb'
<1>0. UNCHANGED <<log, nextIndex, stageEntries, elections>>
  BY DEF HandleRequestVoteResponse, serverVars, leaderVars, logVars, stageVars
<1>1. voterStageEntries' = [voterStageEntries EXCEPT ![i][j] = voterStageEntries[i][j] \cup m.mstageEntries]
  BY DEF HandleRequestVoteResponse
<1>2. m.mstageEntries \subseteq stageEntries[j]  BY DEF ITb, I6, MTy
<1>3. DOMAIN voterStageEntries' = Server  BY <1>1 DEF ITb, I0
<1>4. \A a \in Server : DOMAIN voterStageEntries'[a] = Server  BY <1>1 DEF ITb, I0
<1>5. I5'
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW e \in voterStageEntries'[a][b]
               PROVE  \E k \in Server : e \in stageEntries'[k]
    BY DEF I5
  <2>1. CASE e \in voterStageEntries[a][b]  BY <2>1, <1>0 DEF ITb, I5
  <2>2. CASE e \notin voterStageEntries[a][b]
    <3>1. a = i /\ b = j /\ e \in m.mstageEntries  BY <1>1, <2>2 DEF ITb, I0
    <3> QED BY <3>1, <1>2, <1>0
  <2> QED BY <2>1, <2>2
<1>6. I6'
  <2>1. DOMAIN messages' \subseteq DOMAIN messages  BY DiscardDomain DEF HandleRequestVoteResponse
  <2>2. StageMono  BY <1>0 DEF StageMono
  <2> QED BY <2>1, <2>2, I6Pres DEF ITb
<1> QED BY <1>0, <1>3, <1>4, <1>5, <1>6 DEF ITb, I0, I1, I2, I3, I4, I7

LEMMA ITHandleAEResp ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesResponse, HandleAppendEntriesResponse(i, j, m)
  PROVE  ITb'
<1>0. UNCHANGED <<log, stageEntries, voterStageEntries, elections>>
  BY DEF HandleAppendEntriesResponse, serverVars, candidateVars, logVars, stageVars, leaderVars
<1>1. DOMAIN messages' \subseteq DOMAIN messages  BY DiscardDomain DEF HandleAppendEntriesResponse
<1>2. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1  BY DEF ITb, I0, I2
<1>3. nextIndex'[i][j] \in Nat /\ nextIndex'[i][j] >= 1
  <2>1. CASE m.msuccess
    <3>1. m.mmatchIndex \in Nat  BY DEF ITb, I6, MTy
    <3> QED BY <2>1, <3>1 DEF HandleAppendEntriesResponse, ITb, I0
  <2>2. CASE ~m.msuccess
    <3>1. Max({nextIndex[i][j] - 1, 1}) \in Nat /\ Max({nextIndex[i][j] - 1, 1}) >= 1
      BY <1>2, MaxTwo
    <3> QED BY <2>2, <3>1 DEF HandleAppendEntriesResponse, ITb, I0
  <2> QED BY <2>1, <2>2
<1>4. nextIndex' \in [Server -> [Server -> Nat]]
  BY <1>3 DEF HandleAppendEntriesResponse, ITb, I0
<1>5. \A a, b \in Server : nextIndex'[a][b] >= 1
  BY <1>3, <1>4 DEF HandleAppendEntriesResponse, ITb, I0, I2
<1>6. I6'
  <2>1. StageMono  BY <1>0 DEF StageMono
  <2> QED BY <1>1, <2>1, I6Pres DEF ITb
<1> QED BY <1>0, <1>4, <1>5, <1>6 DEF ITb, I0, I1, I2, I3, I4, I5, I7


LEMMA CanonTyped ==
  ASSUME NEW l, NEW Z, Typed(l), StgSet(Z), BoundOK(Z), IsLogReadyForLeadership(l, Z)
  PROVE  Typed(Canonicalize(l, Z))
<1>1. CASE ~IsLogBehindStages(l, Z)
  BY <1>1 DEF Canonicalize
<1>2. CASE IsLogBehindStages(l, Z)
  <2>1. Z # {}  BY <1>2 DEF IsLogBehindStages
  <2> DEFINE lat == LatestStageEntry(Z)
  <2>2. lat \in Z /\ MaxStageEntrySeq(Z, lat.term) = lat.seq  BY <2>1, LatestProps
  <2>3. StgOK(lat)  BY <2>2 DEF StgSet
  <2>4. lat.baseIndex \in Nat /\ lat.term \in Nat  BY <2>3 DEF StgOK
  <2>5. Len(l) \in Nat  BY TypedLen
  <2>6. lat.baseIndex <= Len(l)
    <3>1. lat.baseIndex = 0 \/ (lat.baseIndex > 0 /\ lat.baseIndex <= Len(l))
      BY <1>2 DEF IsLogReadyForLeadership
    <3> QED BY <3>1, <2>5
  <2>7. Typed(SubSeq(l, 1, lat.baseIndex))  BY <2>4, <2>6, TypedSubSeq
  <2>8. Typed(CanonicalLogEntries(Z, lat.term))  BY <2>2, <2>4, CLETyped
  <2>9. Canonicalize(l, Z) = SubSeq(l, 1, lat.baseIndex) \o CanonicalLogEntries(Z, lat.term)
    BY <1>2 DEF Canonicalize
  <2> QED BY <2>7, <2>8, <2>9, TypedConcat
<1> QED BY <1>1, <1>2

LEMMA ITStart ==
  ASSUME ITb, TypeOK, NEW i \in Server, NEW xlog, Typed(xlog), StartLeadership(i, xlog)
  PROVE  ITb'
<1>0. UNCHANGED <<messages, stageEntries, voterStageEntries>>
  BY DEF StartLeadership, candidateVars, stageVars
<1>1. log' = [log EXCEPT ![i] = xlog]  BY DEF StartLeadership
<1>2. nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> Len(xlog) + 1]]  BY DEF StartLeadership
<1>3. elections' = elections \cup
        {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
          evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
  BY DEF StartLeadership
<1>4. Len(xlog) \in Nat  BY TypedLen
<1>5. currentTerm[i] \in Nat  BY DEF TypeOK
<1>6. I0'  BY <1>0, <1>1, <1>2, <1>4 DEF ITb, I0
<1>7. I1'  BY <1>1, <1>6 DEF ITb, I0, I1
<1>8. I2'  BY <1>2, <1>4, <1>6 DEF ITb, I0, I2
<1>9. I7'
  <2> SUFFICES ASSUME NEW e \in elections' PROVE e.eterm \in Nat /\ e.eleader \in Server /\ Typed(e.elog)
    BY DEF I7
  <2>1. CASE e \in elections  BY <2>1 DEF ITb, I7
  <2>2. CASE e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                  evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
    BY <2>2, <1>5
  <2> QED BY <2>1, <2>2, <1>3
<1>10. I6'
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>0
  <2>2. StageMono  BY <1>0 DEF StageMono
  <2> QED BY <2>1, <2>2, I6Pres DEF ITb
<1> QED BY <1>0, <1>6, <1>7, <1>8, <1>9, <1>10 DEF ITb, I3, I4, I5

LEMMA ITBecomeLeaderFromProleptor ==
  ASSUME ITb, TypeOK, NEW i \in Server, BecomeLeaderFromProleptor(i)
  PROVE  ITb'
<1>1. PICK xlog : xlog = log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i])
                  /\ StartLeadership(i, xlog)
  BY DEF BecomeLeaderFromProleptor
<1>2. StgSet(stageEntries[i]) /\ BoundOK(stageEntries[i])
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF ITb, I4
  <2> QED BY <2>1 DEF ITb, I3, StgSet, BoundOK
<1>3. currentTerm[i] \in Nat  BY DEF TypeOK
<1>4. Typed(CanonicalLogEntries(stageEntries[i], currentTerm[i]))  BY <1>2, <1>3, CLETyped
<1>5. Typed(log[i])  BY DEF ITb, I1
<1>6. Typed(xlog)  BY <1>1, <1>4, <1>5, TypedConcat
<1> QED BY <1>1, <1>6, ITStart

LEMMA ITBecomeLeaderFromCandidate ==
  ASSUME ITb, TypeOK, NEW i \in Server, BecomeLeaderFromCandidate(i)
  PROVE  ITb'
<1> DEFINE Z == CanonicalizableStageEntries(i)
<1>1. PICK xlog : xlog = Canonicalize(log[i], Z) /\ IsLogReadyForLeadership(log[i], Z)
                  /\ StartLeadership(i, xlog)
  BY DEF BecomeLeaderFromCandidate
<1>2. StgSet(Z) /\ BoundOK(Z)
  <2>1. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF ITb, I4
  <2>2. \A e \in Z : \E j \in Server : \E k \in Server : e \in voterStageEntries[i][j] /\ e \in stageEntries[k]
    BY DEF CanonicalizableStageEntries, ITb, I0, I5
  <2>3. StgSet(Z)  BY <2>2 DEF ITb, I3, StgSet
  <2>4. BoundOK(Z)  BY <2>1, <2>2 DEF BoundOK
  <2> QED BY <2>3, <2>4
<1>3. Typed(log[i])  BY DEF ITb, I1
<1>4. Typed(xlog)  BY <1>1, <1>2, <1>3, CanonTyped
<1> QED BY <1>1, <1>4, ITStart


LEMMA ITClientRequest ==
  ASSUME ITb, TypeOK, NEW i \in Server, NEW v \in Value, ClientRequest(i, v)
  PROVE  ITb'
<1>1. CASE state[i] = Leader
  <2> DEFINE entry == [term |-> currentTerm[i], value |-> v, canonicalized |-> FALSE]
  <2>0. UNCHANGED <<messages, nextIndex, stageEntries, voterStageEntries, elections>>
    BY <1>1, StateAssm DEF ClientRequest, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2>1. log' = [log EXCEPT ![i] = Append(log[i], entry)]  BY <1>1, StateAssm DEF ClientRequest
  <2>2. Typed(log[i]) /\ Ent(entry)  BY DEF ITb, I1, TypeOK, Ent
  <2>3. Typed(Append(log[i], entry))  BY <2>2, TypedAppend
  <2>4. DOMAIN log' = Server  BY <2>1 DEF ITb, I0
  <2>5. I1'  BY <2>1, <2>3, <2>4 DEF ITb, I0, I1
  <2>6. I6'
    <3>1. StageMono  BY <2>0 DEF StageMono
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <2>0
    <3> QED BY <3>1, <3>2, I6Pres DEF ITb
  <2> QED BY <2>0, <2>4, <2>5, <2>6 DEF ITb, I0, I1, I2, I3, I4, I5, I7
<1>2. CASE state[i] = Proleptor
  <2> DEFINE M == MaxStageEntrySeq(stageEntries[i], currentTerm[i])
  <2> DEFINE entry == [term |-> currentTerm[i], seq |-> M + 1, baseIndex |-> Len(log[i]),
                       baseTerm |-> LastTerm(log[i]), value |-> v]
  <2>0. UNCHANGED <<messages, nextIndex, log, voterStageEntries, elections>>
    BY <1>2, StateAssm DEF ClientRequest, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2>1. stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {entry}]
    BY <1>2, StateAssm DEF ClientRequest
  <2>2. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF ITb, I4
  <2>3. StgSet(stageEntries[i]) /\ BoundOK(stageEntries[i])  BY <2>2 DEF ITb, I3, StgSet, BoundOK
  <2>4. M \in Nat /\ M <= B
    <3>1. M \in Nat /\ (\A e \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) : e.seq <= M)
          /\ (StageEntriesOfTerm(stageEntries[i], currentTerm[i]) # {} =>
                (M >= 1 /\ \E e \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) : e.seq = M))
      BY <2>3, MaxSeqProps DEF TypeOK
    <3>2. M <= B
      <4>1. CASE StageEntriesOfTerm(stageEntries[i], currentTerm[i]) = {}
        <5>1. M = Max({0})  BY <4>1 DEF MaxStageEntrySeq
        <5>2. Max({0}) = 0  BY DEF Max
        <5> QED BY <5>1, <5>2, <2>2
      <4>2. CASE StageEntriesOfTerm(stageEntries[i], currentTerm[i]) # {}
        <5>1. PICK e \in StageEntriesOfTerm(stageEntries[i], currentTerm[i]) : e.seq = M  BY <3>1, <4>2
        <5> QED BY <5>1, <2>2 DEF StageEntriesOfTerm
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2
  <2>5. Len(log[i]) \in Nat /\ Typed(log[i])  BY TypedLen DEF ITb, I1
  <2>6. LastTerm(log[i]) \in Nat
    <3>1. CASE Len(log[i]) = 0  BY <3>1 DEF LastTerm
    <3>2. CASE Len(log[i]) # 0
      <4>1. Len(log[i]) \in 1..Len(log[i])  BY <2>5, <3>2
      <4>2. Ent(log[i][Len(log[i])])  BY <4>1, <2>5 DEF Typed
      <4> QED BY <4>2, <3>2 DEF LastTerm, Ent
    <3> QED BY <3>1, <3>2
  <2>7. StgOK(entry)  BY <2>4, <2>5, <2>6 DEF StgOK, TypeOK
  <2>8. stageEntries'[i] = stageEntries[i] \cup {entry}  BY <2>1 DEF ITb, I0
  <2>9. DOMAIN stageEntries' = Server  BY <2>1 DEF ITb, I0
  <2>10. I3'  BY <2>1, <2>7, <2>8, <2>9 DEF ITb, I0, I3
  <2>11. I4'
    <3> DEFINE B2 == B + currentTerm[i] + Len(log[i]) + M + 1
    <3>c. currentTerm[i] \in Nat  BY DEF TypeOK
    <3>0. B2 \in Nat /\ B2 >= B /\ B2 >= currentTerm[i] /\ B2 >= Len(log[i]) /\ B2 >= M + 1
      BY <3>c, <2>4, <2>5, SMT DEF B2
    <3>1. B2 \in Nat /\ B2 >= B /\ B2 >= currentTerm[i] /\ B2 >= Len(log[i]) /\ B2 >= M + 1  BY <3>0
    <3>2. entry.term <= B2 /\ entry.seq <= B2 /\ entry.baseIndex <= B2  BY <3>1
    <3>3. \A k \in Server : \A e \in stageEntries'[k] : e.term <= B2 /\ e.seq <= B2 /\ e.baseIndex <= B2
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
                   PROVE  e.term <= B2 /\ e.seq <= B2 /\ e.baseIndex <= B2
        OBVIOUS
      <4>1. CASE k = i
        <5>1. e \in stageEntries[i] \/ e = entry  BY <4>1, <2>8
        <5>2. CASE e \in stageEntries[i]
          <6>1. e.term <= B /\ e.seq <= B /\ e.baseIndex <= B  BY <5>2, <2>2
          <6>3. e.term \in Nat /\ e.seq \in Nat /\ e.baseIndex \in Nat  BY <5>2 DEF ITb, I3, StgOK
          <6> QED BY <6>1, <6>3, <3>1
        <5> QED BY <5>1, <5>2, <3>2
      <4>2. CASE k # i
        <5>1. stageEntries'[k] = stageEntries[k]  BY <4>2, <2>1 DEF ITb, I0
        <5>2. e.term <= B /\ e.seq <= B /\ e.baseIndex <= B  BY <5>1, <2>2
        <5>4. e.term \in Nat /\ e.seq \in Nat /\ e.baseIndex \in Nat  BY <5>1 DEF ITb, I3, StgOK
        <5> QED BY <5>2, <5>4, <3>1
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>3 DEF I4
  <2>12. StageMono  BY <2>1, <2>8 DEF StageMono, ITb, I0
  <2>13. I5'  BY <2>0, <2>12 DEF ITb, I5, StageMono
  <2>14. I6'
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <2>0
    <3> QED BY <3>1, <2>12, I6Pres DEF ITb
  <2> QED BY <2>0, <2>9, <2>10, <2>11, <2>13, <2>14 DEF ITb, I0, I1, I2, I7
<1> QED BY <1>1, <1>2 DEF ClientRequest


LEMMA ITHandleASEReq ==
  ASSUME ITb, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesRequest, m.msource = j,
         HandleAppendStageEntriesRequest(i, j, m)
  PROVE  ITb'
<1>1. CASE ~(/\ CanVoteForProleptor(i, j, m.mterm)
             /\ \/ m.mentry.seq = 1
                \/ \E previous \in StageEntriesOfTerm(stageEntries[i], m.mterm) : previous.seq = m.mentry.seq - 1
             /\ Len(log[i]) = m.mentry.baseIndex
             /\ LastTerm(log[i]) = m.mentry.baseTerm
             /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageEntries(i, m.mterm)))
  <2>1. UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>
    BY <1>1 DEF HandleAppendStageEntriesRequest, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2> QED BY <1>1, <2>1, ITbDiscard DEF HandleAppendStageEntriesRequest
<1>2. CASE /\ CanVoteForProleptor(i, j, m.mterm)
           /\ \/ m.mentry.seq = 1
              \/ \E previous \in StageEntriesOfTerm(stageEntries[i], m.mterm) : previous.seq = m.mentry.seq - 1
           /\ Len(log[i]) = m.mentry.baseIndex
           /\ LastTerm(log[i]) = m.mentry.baseTerm
           /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageEntries(i, m.mterm))
  <2>0. UNCHANGED <<log, nextIndex, voterStageEntries, elections>>
    BY DEF HandleAppendStageEntriesRequest, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i
                 /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
    BY <1>2 DEF HandleAppendStageEntriesRequest
  <2>2. m.mentry \in stageEntries[j]  BY DEF ITb, I6, MTy
  <2>3. PICK B \in Nat : \A k \in Server : \A e \in stageEntries[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
    BY DEF ITb, I4
  <2>4. StgOK(m.mentry)  BY <2>2 DEF ITb, I3
  <2>5. stageEntries'[i] = stageEntries[i] \cup {m.mentry}  /\ DOMAIN stageEntries' = Server
    BY <2>1 DEF ITb, I0
  <2>6. I3'
    <3> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k] PROVE StgOK(e)  BY DEF I3
    <3>1. CASE k = i  BY <3>1, <2>5, <2>4 DEF ITb, I3
    <3>2. CASE k # i
      <4>1. stageEntries'[k] = stageEntries[k]  BY <3>2, <2>1 DEF ITb, I0
      <4> QED BY <4>1 DEF ITb, I3
    <3> QED BY <3>1, <3>2
  <2>7. I4'
    <3>1. \A k \in Server : \A e \in stageEntries'[k] : e.term <= B /\ e.seq <= B /\ e.baseIndex <= B
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
                   PROVE  e.term <= B /\ e.seq <= B /\ e.baseIndex <= B  OBVIOUS
      <4>1. CASE k = i  BY <4>1, <2>5, <2>2, <2>3
      <4>2. CASE k # i
        <5>1. stageEntries'[k] = stageEntries[k]  BY <4>2, <2>1 DEF ITb, I0
        <5> QED BY <5>1, <2>3
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1 DEF I4
  <2>8. StageMono  BY <2>1, <2>5 DEF StageMono, ITb, I0
  <2>9. I5'  BY <2>0, <2>8 DEF ITb, I5, StageMono
  <2>10. I6'
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <2>1, ReplyDomain
    <3>2. MTy(r)'  BY <2>1, MsgDistinct DEF MTy
    <3> QED BY <3>1, <3>2, <2>8, I6Pres DEF ITb
  <2> QED BY <2>0, <2>5, <2>6, <2>7, <2>9, <2>10 DEF ITb, I0, I1, I2, I7
<1> QED BY <1>1, <1>2


LEMMA ITHandleAEReq ==
  ASSUME ITb, TypeOK, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(i, j, m)
  PROVE  ITb'
<1>0. UNCHANGED <<nextIndex, stageEntries, voterStageEntries, elections>>
  BY DEF HandleAppendEntriesRequest, candidateVars, leaderVars, stageVars
<1>1. Typed(m.mentries) /\ Typed(m.mlog) /\ m.mprevLogIndex \in Nat  BY DEF ITb, I6, MTy
<1>2. Typed(log[i])  BY DEF ITb, I1
<1>3. \/ /\ UNCHANGED log
         /\ Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                   mmatchIndex |-> 0, msource |-> i, mdest |-> j], m)
      \/ /\ UNCHANGED log
         /\ Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                   mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j], m)
      \/ UNCHANGED <<log, messages>>
      \/ /\ m.mentries # << >>
         /\ Len(log[i]) >= m.mprevLogIndex + 1
         /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
         /\ UNCHANGED messages
      \/ /\ m.mentries # << >>
         /\ Len(log[i]) = m.mprevLogIndex
         /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
         /\ UNCHANGED messages
  BY DEF HandleAppendEntriesRequest, serverVars, logVars
<1>4. CASE UNCHANGED log
  <2>1. CASE Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                    mmatchIndex |-> 0, msource |-> i, mdest |-> j], m)
    <3>1. PICK r : r = [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> FALSE,
                        mmatchIndex |-> 0, msource |-> i, mdest |-> j]  OBVIOUS
    <3>2. MTy(r)'  BY <3>1, MsgDistinct DEF MTy
    <3>3. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <2>1, <3>1, ReplyDomain
    <3>4. UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>  BY <1>0, <1>4
    <3> QED BY <3>2, <3>3, <3>4, ITbMsgOnly
  <2>2. CASE Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j], m)
    <3>1. PICK r : r = [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                        mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
      OBVIOUS
    <3>2. r.mmatchIndex \in Nat  BY <1>1, <3>1, TypedLen
    <3>3. MTy(r)'  BY <3>1, <3>2, MsgDistinct DEF MTy
    <3>4. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <2>2, <3>1, ReplyDomain
    <3>5. UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>  BY <1>0, <1>4
    <3> QED BY <3>3, <3>4, <3>5, ITbMsgOnly
  <2>3. CASE UNCHANGED messages
    <3>1. UNCHANGED <<log, nextIndex, stageEntries, voterStageEntries, elections>>  BY <1>0, <1>4
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <2>3
    <3> QED BY <3>1, <3>2, ITbMsgOnly
  <2> QED BY <1>3, <1>4, <2>1, <2>2, <2>3
<1>5. CASE ~UNCHANGED log
  <2>1. UNCHANGED messages  BY <1>3, <1>5
  <2>2. DOMAIN log' = Server /\ DOMAIN log = Server  BY <1>3, <1>5 DEF ITb, I0
  <2>3. CASE m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
              /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
    <3>1. Len(log[i]) \in Nat /\ Len(log[i]) >= 1  BY <1>2, <1>1, <2>3, TypedLen
    <3>2. Typed([k \in 1..(Len(log[i]) - 1) |-> log[i][k]])  BY <3>1, <1>2, TypedPrefix
    <3>3. I1'  BY <2>3, <3>2, <2>2 DEF ITb, I0, I1
    <3> QED BY <2>1, <2>2, <3>3, <1>0 DEF ITb, I0, I2, I3, I4, I5, I6, I7, MTy
  <2>4. CASE m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex
              /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
    <3>1. Len(m.mentries) \in Nat /\ Len(m.mentries) >= 1
      <4>1. PICK S : m.mentries \in Seq(S)  BY <1>1 DEF Typed, IsSeq
      <4> QED BY <4>1, <2>4, EmptySeq, <1>1, TypedLen
    <3>2. Ent(m.mentries[1])  BY <3>1, <1>1 DEF Typed
    <3>3. Typed(Append(log[i], m.mentries[1]))  BY <1>2, <3>2, TypedAppend
    <3>4. I1'  BY <2>4, <3>3, <2>2 DEF ITb, I0, I1
    <3> QED BY <2>1, <2>2, <3>4, <1>0 DEF ITb, I0, I2, I3, I4, I5, I6, I7, MTy
  <2> QED BY <1>3, <1>5, <2>3, <2>4
<1> QED BY <1>4, <1>5


THEOREM ITbStep == TypeOK /\ ITb /\ PNext => ITb'
<1> SUFFICES ASSUME TypeOK, ITb, PNext PROVE ITb'  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, ITRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, ITTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, ITRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, ITRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2> QED BY <2>1, ITBecomeLeaderFromProleptor, ITBecomeLeaderFromCandidate DEF BecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, ITClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, ITAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, ITAdvanceCommitIndex
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, ITAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, ITDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, ITDrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => ITb'  BY <2>2, ITUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => ITb'  BY <2>2, ITHandleRVReq
  <2>7. m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m) => ITb'
    BY <2>1, <2>2, ITHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => ITb'  BY <2>2, ITDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => ITb'  BY <2>2, ITHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => ITb'  BY <2>2, ITHandleRLResp
  <2>11. m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) => ITb'
    BY <2>1, <2>2, ITHandleAEReq
  <2>12. m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(m.mdest, m.msource, m) => ITb'
    BY <2>1, <2>2, ITHandleAEResp
  <2>13. m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => ITb'
    BY <2>1, <2>2, ITHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => ITb'  BY <2>2, ITHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

THEOREM ITStep == TypeOK /\ IT /\ PNext => IT'
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE IT'  OBVIOUS
<1>1. ITb'  BY ITbStep DEF IT
<1>2. \A l \in allLogs' : Typed(l)
  <2>1. allLogs' = allLogs \cup {log[i] : i \in Server}  BY DEF PNext, Next
  <2> QED BY <2>1 DEF IT, ITb, I1
<1> QED BY <1>1, <1>2 DEF IT

\* The typing invariant holds in all reachable states of the history-extended spec.
THEOREM ITThm == PSpec => [](TypeOK /\ Inv /\ IT)
<1>1. PInit => TypeOK /\ Inv /\ IT
  BY InitInv, InitIT
<1>2. TypeOK /\ Inv /\ IT /\ [PNext]_<<vars, vh>> => (TypeOK /\ Inv /\ IT)'
  <2> SUFFICES ASSUME TypeOK, Inv, IT, [PNext]_<<vars, vh>> PROVE (TypeOK /\ Inv /\ IT)'  OBVIOUS
  <2>1. CASE PNext  BY <2>1, StepInv, ITStep
  <2>2. CASE UNCHANGED <<vars, vh>>
    BY <2>2 DEF TypeOK, Inv, IT, ITb, I0, I1, I2, I3, I4, I5, I6, I7, MTy, vars, serverVars, candidateVars, leaderVars, logVars, stageVars, MsgOK, IsGrant
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, PTL DEF PSpec

=============================================================================
