------------------------------ MODULE SLSim2 ------------------------------
(***************************************************************************)
(* Continued: the mapping of the actions that make a server leader, ClientRequest and AppendStageEntries. *)
(***************************************************************************)
EXTENDS SLSim1

LEMMA SimStartLeadership ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW xlog, StartLeadership(i, xlog)
  PROVE  O!StartLeadership(i, xlog)
<1>1. UNCHANGED <<messages, stageLog, voterStageLog>>  BY DEF StartLeadership, candidateVars, stageVars
<1>2. SE' = SE /\ VSE' = VSE /\ MB' = MB  BY <1>1, SEUnch, VSEUnch, MBUnch
<1> QED BY <1>2 DEF O!StartLeadership, StartLeadership, O!candidateVars, candidateVars, O!stageVars, stageVars

LEMMA SimBecomeLeaderFromCandidate ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, BecomeLeaderFromCandidate(i)
  PROVE  O!BecomeLeaderFromCandidate(i)
<1> DEFINE Z == CanonicalizableStages(i)
<1>1. PICK xlog : xlog = Canonicalize(log[i], Z) /\ state[i] = Candidate /\ votesGranted[i] \in Quorum
                  /\ IsLogReadyForLeadership(log[i], Z) /\ StartLeadership(i, xlog)
  BY DEF BecomeLeaderFromCandidate
<1>2. Z \in [Nat -> SetS] /\ SuppB(Z)  BY CanonSupport DEF ITN, SuppB, Ne
<1>3. O!CanonicalizableStageEntries(i) = View(Z)  BY CSEView DEF ITN
<1>4. O!Canonicalize(log[i], View(Z)) = Canonicalize(log[i], Z)  BY <1>2, CanonView
<1>5. O!IsLogReadyForLeadership(log[i], View(Z)) <=> IsLogReadyForLeadership(log[i], Z)  BY <1>2, ReadyLeadView
<1>6. O!StartLeadership(i, xlog)  BY <1>1, SimStartLeadership
<1> QED BY <1>1, <1>3, <1>4, <1>5, <1>6, QEq DEF O!BecomeLeaderFromCandidate, BecomeLeaderFromCandidate

LEMMA SimBecomeLeaderFromProleptor ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, BecomeLeaderFromProleptor(i)
  PROVE  O!BecomeLeaderFromProleptor(i)
<1>1. PICK xlog : xlog = log[i] \o CanonicalLogEntries(stageLog[i], currentTerm[i])
                  /\ state[i] = Proleptor /\ votesGranted[i] \in Quorum /\ StartLeadership(i, xlog)
  BY DEF BecomeLeaderFromProleptor
<1>2. stageLog[i] \in [Nat -> SetS] /\ currentTerm[i] \in Nat  BY DEF ITN, PF, PFa, TypeOK
<1>3. O!CanonicalLogEntries(SE[i], currentTerm[i]) = CanonicalLogEntries(stageLog[i], currentTerm[i])
  BY <1>2, CLEView DEF SE
<1>4. O!StartLeadership(i, xlog)  BY <1>1, SimStartLeadership
<1> QED BY <1>1, <1>3, <1>4, QEq DEF O!BecomeLeaderFromProleptor, BecomeLeaderFromProleptor

LEMMA SimBecomeLeader ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, BecomeLeader(i)
  PROVE  O!BecomeLeader(i)
BY SimBecomeLeaderFromCandidate, SimBecomeLeaderFromProleptor DEF BecomeLeader, O!BecomeLeader

LEMMA CreateFacts ==
  ASSUME TypeOK, ITN, NEW i \in Server, NEW v \in Value, state[i] = Proleptor, ClientRequest(i, v)
  PROVE  \E new \in SetS :
            /\ Ext(stageLog[i][currentTerm[i]], new)
            /\ Len(new.values) = Len(stageLog[i][currentTerm[i]].values) + 1
            /\ new.baseIndex = Len(log[i]) /\ new.baseTerm = LastTerm(log[i])
            /\ new.values[Len(new.values)] = v
            /\ stageLog' = [stageLog EXCEPT ![i][currentTerm[i]] = new]
            /\ UNCHANGED <<messages, voterStageLog, log, state, currentTerm>>
<1> DEFINE u == currentTerm[i]
<1> DEFINE s == stageLog[i][u]
<1> DEFINE new == IF s.values = << >>
                  THEN [baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), values |-> << v >>]
                  ELSE [s EXCEPT !.values = Append(s.values, v)]
<1>0. PFa /\ PFd /\ PFe  BY DEF ITN, PF
<1>1. stageLog' = [stageLog EXCEPT ![i][u] = new] /\ UNCHANGED <<messages, state, currentTerm, voterStageLog, log>>
  BY StateAssm DEF ClientRequest, candidateVars, logVars, serverVars, leaderVars
<1>2. u \in Nat /\ s \in SetS /\ Typed(log[i])  BY <1>0 DEF TypeOK, PFa, ITN, LP, L1
<1>3. Len(log[i]) \in Nat /\ LastTerm(log[i]) \in Nat /\ Len(s.values) \in Nat
  BY <1>2, TypedLen, TypedLastTerm, SetSFacts
<1>4. new \in SetS /\ Ext(s, new) /\ Len(new.values) = Len(s.values) + 1
      /\ new.baseIndex = Len(log[i]) /\ new.baseTerm = LastTerm(log[i]) /\ new.values[Len(s.values) + 1] = v
  <2>1. CASE s.values = << >>
    <3>1. new = [baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), values |-> << v >>]  BY <2>1
    <3>2. << v >> \in Seq(Value) /\ Len(<< v >>) = 1 /\ << v >>[1] = v  BY SingleSeq
    <3>3. new \in SetS  BY <3>1, <3>2, <1>3 DEF SetS
    <3>4. Len(s.values) = 0  BY <2>1
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>3 DEF Ext
  <2>2. CASE s.values # << >>
    <3>1. Len(s.values) > 0  BY <2>2, <1>3, <1>2, EmptySeq, SetSFacts
    <3>2. s.baseIndex = Len(log[i]) /\ s.baseTerm = LastTerm(log[i])  BY <3>1, <1>0, <1>1 DEF PFe, Ne
    <3>3. new = [baseIndex |-> s.baseIndex, baseTerm |-> s.baseTerm, values |-> Append(s.values, v)]
      BY <2>2, <1>2 DEF SetS
    <3>4. s.baseIndex \in Nat /\ s.baseTerm \in Nat  BY <1>2 DEF SetS
    <3>5. new \in SetS /\ Ext(s, new) /\ Len(new.values) = Len(s.values) + 1 /\ new.values[Len(s.values) + 1] = v
      BY <3>3, <3>4, <1>2, AppendStep, <3>1, SMT
    <3> QED BY <3>2, <3>3, <3>5
  <2> QED BY <2>1, <2>2
<1>5. new.values[Len(new.values)] = v  BY <1>4, <1>3
<1> QED BY <1>1, <1>4, <1>5

LEMMA SimClientRequest ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW v \in Value, ClientRequest(i, v)
  PROVE  O!ClientRequest(i, v)
<1>1. CASE state[i] = Leader
  <2>1. UNCHANGED <<messages, stageLog, voterStageLog>>
    BY <1>1, StateAssm DEF ClientRequest, candidateVars, stageVars
  <2>2. SE' = SE /\ VSE' = VSE /\ MB' = MB  BY <2>1, SEUnch, VSEUnch, MBUnch
  <2> QED BY <1>1, <2>2, StateAssm, OpEq DEF O!ClientRequest, ClientRequest, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars
<1>2. CASE state[i] = Proleptor
  <2> DEFINE u == currentTerm[i]
  <2>0. PFa  BY DEF ITN, PF
  <2>1. votedFor[i] = i  BY <1>2, StateAssm DEF ClientRequest
  <2>2. PICK new \in SetS :
          /\ Ext(stageLog[i][u], new) /\ Len(new.values) = Len(stageLog[i][u].values) + 1
          /\ new.baseIndex = Len(log[i]) /\ new.baseTerm = LastTerm(log[i])
          /\ new.values[Len(new.values)] = v
          /\ stageLog' = [stageLog EXCEPT ![i][u] = new]
          /\ UNCHANGED <<messages, voterStageLog, log, state, currentTerm>>
    BY <1>2, CreateFacts
  <2>3. stageLog[i] \in [Nat -> SetS] /\ u \in Nat  BY <2>0 DEF PFa, TypeOK
  <2> DEFINE S2 == [stageLog[i] EXCEPT ![u] = new]
  <2>4. S2 \in [Nat -> SetS] /\ View(S2) = View(stageLog[i]) \cup {RecOf(S2, u, Len(new.values))}
    BY <2>2, <2>3, ViewAppendRow
  <2>5. \A k \in Server : stageLog'[k] = IF k = i THEN S2 ELSE stageLog[k]  BY <2>2, <2>0 DEF PFa
  <2>6. O!MaxStageEntrySeq(SE[i], u) = Len(stageLog[i][u].values)  BY <2>3, ViewMaxSeq DEF SE
  <2>7. RecOf(S2, u, Len(new.values)) = [term |-> u, seq |-> O!MaxStageEntrySeq(SE[i], u) + 1, baseIndex |-> Len(log[i]),
                                         baseTerm |-> O!LastTerm(log[i]), value |-> v]
    <3>1. S2[u] = new  BY <2>3
    <3>2. Len(new.values) = O!MaxStageEntrySeq(SE[i], u) + 1  BY <2>2, <2>6
    <3>3. Len(stageLog[i][u].values) \in Nat  BY <2>3, SetSFacts
    <3> QED BY <3>1, <3>2, <2>2, OpEq DEF RecOf
  <2>8. SE' = [SE EXCEPT ![i] = SE[i] \cup {RecOf(S2, u, Len(new.values))}]
    BY <2>4, <2>5 DEF SE
  <2>9. VSE' = VSE /\ MB' = MB  BY <2>2, VSEUnch, MBUnch
  <2> QED BY <1>2, <2>1, <2>7, <2>8, <2>9, StateAssm DEF O!ClientRequest, ClientRequest, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars
<1> QED BY <1>1, <1>2 DEF ClientRequest

LEMMA SimAppendStageEntries ==
  ASSUME TypeOK, ITN, EX, NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)
  PROVE  O!AppendStageEntries(i, j)
<1>0. BagOK(messages)  BY BagOKCur DEF ITN
<1> DEFINE u == currentTerm[i]
<1> DEFINE s == stageLog[i][u]
<1> DEFINE k == stageMatchSeq[i][j] + 1
<1> DEFINE lit == [mtype |-> AppendStageEntriesRequest, mterm |-> u,
                   mentry |-> [term |-> u, seq |-> k, baseIndex |-> s.baseIndex, baseTerm |-> s.baseTerm,
                               value |-> s.values[k]], msource |-> i, mdest |-> j]
<1>1. i # j /\ state[i] = Proleptor /\ k <= Len(s.values) /\ Send(lit)
  BY DEF AppendStageEntries
<1>2. PFa /\ PFd  BY DEF ITN, PF
<1>3. s \in SetS /\ u \in Nat /\ stageMatchSeq[i][j] \in Nat /\ stageLog[i] \in [Nat -> SetS]
  BY <1>2 DEF PFa, TypeOK
<1>4. Len(s.values) \in Nat  BY <1>3, SetSFacts
<1>5a. k \in Nat /\ 1 <= k  BY <1>3, SMT DEF k
<1>5b. k <= Len(s.values)  BY <1>1
<1>5. k \in 1..Len(s.values)  BY <1>4, <1>5a, <1>5b
<1>6. RecOf(stageLog[i], u, k) \in O!StageEntriesOfTerm(SE[i], u)
  BY <1>3, <1>5, ViewOfTerm DEF SE
<1>7. RecOf(stageLog[i], u, k).seq = k /\ RecOf(stageLog[i], u, k) = lit.mentry  BY DEF RecOf
<1>8. GM(lit)  BY MsgDistinct, EXmOther DEF GM
<1>9. MB' = WithMessage(lit, MB)  BY <1>0, <1>1, <1>8, MsgDistinct, SendSim, OpEq
<1>10. UNCHANGED <<stageLog, voterStageLog>>  BY DEF AppendStageEntries, candidateVars, stageVars
<1>11. SE' = SE /\ VSE' = VSE  BY <1>10, SEUnch, VSEUnch
<1>12. O!Send(lit)  BY <1>9, OpEq DEF O!Send
<1> QED BY <1>1, <1>6, <1>7, <1>11, <1>12 DEF O!AppendStageEntries, AppendStageEntries, O!serverVars, serverVars, O!candidateVars, candidateVars, O!leaderVars, leaderVars, O!logVars, logVars, O!stageVars, stageVars
=============================================================================
