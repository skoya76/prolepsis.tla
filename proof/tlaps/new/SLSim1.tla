------------------------------ MODULE SLSim1 ------------------------------
(***************************************************************************)
(* Each action of the new specification becomes the same action of the old specification on the mapped state. *)
(***************************************************************************)
EXTENDS SLSim0

LEMMA VSEUnch ==
  ASSUME voterStageLog' = voterStageLog PROVE VSE' = VSE
BY DEF VSE

LEMMA SEUnch ==
  ASSUME stageLog' = stageLog PROVE SE' = SE
BY DEF SE

LEMMA MBUnch ==
  ASSUME messages' = messages PROVE MB' = MB
BY DEF MB

LEMMA VSEReset ==
  ASSUME PFa, NEW i \in Server,
         voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]]
  PROVE  VSE' = [VSE EXCEPT ![i] = [j \in Server |-> {}]]
<1>1. \A a \in Server : \A b \in Server :
        voterStageLog'[a][b] = IF a = i THEN [u \in Nat |-> EmptyStage] ELSE voterStageLog[a][b]
  BY DEF PFa
<1>2. \A a \in Server : \A b \in Server : VSE'[a][b] = IF a = i THEN {} ELSE VSE[a][b]
  BY <1>1, ViewEmpty DEF VSE
<1> QED BY <1>2 DEF VSE

LEMMA SimRestart ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, Restart(i)
  PROVE  O!Restart(i)
<1>0. PFa  BY DEF ITN, PF
<1>1. stageLog' = stageLog /\ messages' = messages
      /\ voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]]
  BY DEF Restart, Term
<1>2. SE' = SE  BY <1>1, SEUnch
<1>3. MB' = MB  BY <1>1, MBUnch
<1>4. VSE' = [VSE EXCEPT ![i] = [j \in Server |-> {}]]  BY <1>0, <1>1, VSEReset
<1> QED BY <1>2, <1>3, <1>4 DEF O!Restart, Restart, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SendSim ==
  ASSUME BagOK(messages), NEW x, GM(x), x.mtype # RequestVoteResponse, Send(x)
  PROVE  MB' = WithMessage(x, MB)
<1>1. Fm(x) = x  BY DEF Fm
<1>2. messages' = WithMessage(x, messages)  BY DEF Send
<1> QED BY <1>1, <1>2, MapWith DEF MB

LEMMA DiscardSim ==
  ASSUME BagOK(messages), NEW q \in DOMAIN messages, Discard(q)
  PROVE  MB' = WithoutMessage(Fm(q), MB)
<1>1. GM(q)  BY DEF BagOK
<1>2. messages' = WithoutMessage(q, messages)  BY DEF Discard
<1> QED BY <1>1, <1>2, MapWithout DEF MB

LEMMA SimTimeout ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, Timeout(i)
  PROVE  O!Timeout(i)
<1>0. PFa  BY DEF ITN, PF
<1>1. stageLog' = stageLog /\ messages' = messages
      /\ voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]]
  BY DEF Timeout, Term, stageVars
<1>2. SE' = SE  BY <1>1, SEUnch
<1>3. MB' = MB  BY <1>1, MBUnch
<1>4. VSE' = [VSE EXCEPT ![i] = [j \in Server |-> {}]]  BY <1>0, <1>1, VSEReset
<1> QED BY <1>2, <1>3, <1>4 DEF O!Timeout, Timeout, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimRequestVote ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, RequestVote(i, j)
  PROVE  O!RequestVote(i, j)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>3. \A x : (Send(x) /\ x.mtype = RequestVoteRequest) => MB' = WithMessage(x, MB)
  <2> SUFFICES ASSUME NEW x, Send(x), x.mtype = RequestVoteRequest PROVE MB' = WithMessage(x, MB)  OBVIOUS
  <2>1. GM(x)  BY MsgDistinct, EXmOther DEF GM
  <2> QED BY <1>0, <2>1, MsgDistinct, SendSim
<1>4. UNCHANGED <<stageLog, voterStageLog>>  BY DEF RequestVote, candidateVars, stageVars
<1>5. SE' = SE /\ VSE' = VSE  BY <1>4, SEUnch, VSEUnch
<1> QED BY <1>3, <1>5, MsgDistinct, OpEq DEF O!RequestVote, RequestVote, O!Send, Send, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimRequestLeadership ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, RequestLeadership(i, j)
  PROVE  O!RequestLeadership(i, j)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>2. Typed(log[i])  BY DEF ITN, LP, L1
<1>5. \A x : (Send(x) /\ x.mtype = RequestLeadershipRequest /\ x.mlastLog = LastLog(log[i])) => MB' = WithMessage(x, MB)
  <2> SUFFICES ASSUME NEW x, Send(x), x.mtype = RequestLeadershipRequest, x.mlastLog = LastLog(log[i])
               PROVE  MB' = WithMessage(x, MB)
    OBVIOUS
  <2>1. RLTy(x)  BY <1>2, TypedLen, TypedLastTerm DEF LastLog, RLTy
  <2>2. GM(x)  BY <2>1, MsgDistinct DEF GM, EXm
  <2> QED BY <1>0, <2>2, MsgDistinct, SendSim
<1>6. UNCHANGED <<stageLog, voterStageLog>>  BY DEF RequestLeadership, candidateVars, stageVars
<1>7. SE' = SE /\ VSE' = VSE  BY <1>6, SEUnch, VSEUnch
<1> QED BY <1>5, <1>7, MsgDistinct, OpEq DEF O!RequestLeadership, RequestLeadership, O!Send, Send, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars

LEMMA SimAppendEntries ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, AppendEntries(i, j)
  PROVE  O!AppendEntries(i, j)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1>3. \A x : (Send(x) /\ x.mtype = AppendEntriesRequest) => MB' = WithMessage(x, MB)
  <2> SUFFICES ASSUME NEW x, Send(x), x.mtype = AppendEntriesRequest PROVE MB' = WithMessage(x, MB)  OBVIOUS
  <2>1. GM(x)  BY MsgDistinct, EXmOther DEF GM
  <2> QED BY <1>0, <2>1, MsgDistinct, SendSim
<1>4. UNCHANGED <<stageLog, voterStageLog>>  BY DEF AppendEntries, candidateVars, stageVars
<1>5. SE' = SE /\ VSE' = VSE  BY <1>4, SEUnch, VSEUnch
<1> DEFINE pli == nextIndex[i][j] - 1
<1> DEFINE plt == IF pli > 0 THEN log[i][pli].term ELSE 0
<1> DEFINE le == Min({Len(log[i]), nextIndex[i][j]})
<1> DEFINE lo == O!Min({Len(log[i]), nextIndex[i][j]})
<1> DEFINE litN == [mtype |-> AppendEntriesRequest, mterm |-> currentTerm[i], mprevLogIndex |-> pli,
                    mprevLogTerm |-> plt, mentries |-> SubSeq(log[i], nextIndex[i][j], le), mlog |-> log[i],
                    mcommitIndex |-> Min({commitIndex[i], le}), msource |-> i, mdest |-> j]
<1> DEFINE litO == [mtype |-> AppendEntriesRequest, mterm |-> currentTerm[i], mprevLogIndex |-> pli,
                    mprevLogTerm |-> plt, mentries |-> SubSeq(log[i], nextIndex[i][j], lo), mlog |-> log[i],
                    mcommitIndex |-> O!Min({commitIndex[i], lo}), msource |-> i, mdest |-> j]
<1>6. lo = le  BY OpEq
<1>7. O!Min({commitIndex[i], lo}) = Min({commitIndex[i], le})
  <2>1. {commitIndex[i], lo} = {commitIndex[i], le}  BY <1>6
  <2> QED BY <2>1, OpEq
<1>8. litO = litN  BY <1>6, <1>7
<1>9. Send(litN) /\ i # j /\ state[i] = Leader  BY DEF AppendEntries, pli, plt, le
<1>10. MB' = WithMessage(litN, MB)  BY <1>3, <1>9
<1>11. O!Send(litO)  BY <1>8, <1>10, OpEq DEF O!Send
<1> QED BY <1>5, <1>9, <1>11 DEF O!AppendEntries, AppendEntries, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars, pli, plt, lo, le, litO

LEMMA SimAdvanceCommitIndex ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, AdvanceCommitIndex(i)
  PROVE  O!AdvanceCommitIndex(i)
<1>1. UNCHANGED <<messages, stageLog, voterStageLog>>
  BY DEF AdvanceCommitIndex, candidateVars, stageVars
<1>2. SE' = SE /\ VSE' = VSE /\ MB' = MB  BY <1>1, SEUnch, VSEUnch, MBUnch
<1>3. O!StageAckedIndex(i) = StageAckedIndex(i)  BY AckView DEF ITN
<1> DEFINE Agr(index) == {i} \cup {k \in Server : matchIndex[i][k] >= index}
<1> DEFINE agreeIdx == {index \in 1..Len(log[i]) : Agr(index) \in Quorum}
<1> DEFINE newCI == IF agreeIdx # {} /\ log[i][Max(agreeIdx)].term = currentTerm[i] THEN Max(agreeIdx) ELSE commitIndex[i]
<1>4. state[i] = Leader /\ commitIndex' = [commitIndex EXCEPT ![i] = Max({newCI, StageAckedIndex(i)})]
  BY DEF AdvanceCommitIndex, newCI, agreeIdx, Agr
<1>5. state[i] = Leader /\ commitIndex' = [commitIndex EXCEPT ![i] = O!Max({newCI, O!StageAckedIndex(i)})]
  BY <1>3, <1>4, QEq, OpEq DEF newCI, agreeIdx, Agr
<1> QED BY <1>2, <1>5, QEq, OpEq DEF O!AdvanceCommitIndex, AdvanceCommitIndex, newCI, agreeIdx, Agr, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars
=============================================================================
