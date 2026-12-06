------------------------------ MODULE ProlepsisLM1 ------------------------------
(***************************************************************************)
(* Provenance invariants X1 needed by the Log Matching proof:              *)
(* every log that was ever current (AL), base logs, hl logs, election logs *)
(* and AppendEntries mlogs are in AL; voter entries come from the voter;   *)
(* every stage entry has a base-log record in hb, with matching base.      *)
(***************************************************************************)
EXTENDS ProlepsisHL

AL == allLogs \cup {log[i] : i \in Server}

X1a == \A a \in hb : a[3] \in AL
X1b == \A a \in hl : a[2] \in AL
X1c == \A e \in elections : e.elog \in AL
X1d == \A m \in DOMAIN messages : m.mtype = AppendEntriesRequest => m.mlog \in AL
X1e == \A i, j \in Server : \A e \in voterStageEntries[i][j] : e \in stageEntries[j]
X1f == \A k \in Server : \A e \in stageEntries[k] :
          \E a \in hb : a[1] = ProleptorOf(e.term) /\ a[2] = e.term
X1g == \A k \in Server : \A e \in stageEntries[k] : \A a \in hb :
          (a[1] = ProleptorOf(e.term) /\ a[2] = e.term) =>
             e.baseIndex = Len(a[3]) /\ e.baseTerm = LastTerm(a[3])
X1 == X1a /\ X1b /\ X1c /\ X1d /\ X1e /\ X1f /\ X1g

R9 == B7 /\ HB /\ CB /\ HLB

THEOREM X1Init == RInit => X1
<1> SUFFICES ASSUME RInit PROVE X1  OBVIOUS
<1>1. hb = {} /\ hl = {} /\ elections = {} /\ DOMAIN messages = {}
      /\ voterStageEntries = [i \in Server |-> [j \in Server |-> {}]]
      /\ stageEntries = [i \in Server |-> {}]
  BY DEF RInit, QInit, PInit, Init, InitHistoryVars, InitCandidateVars, InitStageVars
<1> QED BY <1>1 DEF X1, X1a, X1b, X1c, X1d, X1e, X1f, X1g

LEMMA ALMono ==
  ASSUME PNext
  PROVE  AL \subseteq AL'
BY DEF AL, PNext, Next

\* every current log is in AL'
LEMMA ALCurrent == \A i \in Server : log'[i] \in AL'
BY DEF AL


LEMMA ElecNew ==
  ASSUME B7, PNext, NEW e \in elections', e \notin elections
  PROVE  \E i \in Server : e.elog = log'[i] /\ e.eleader = i
<1>1. elections' = elections \/ \E i \in Server : BecomeLeader(i)  BY StartCase DEF B7
<1>2. PICK i \in Server : BecomeLeader(i)  BY <1>1
<1>3. PICK xlog : StartLeadership(i, xlog)
  <2>1. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xx : StartLeadership(i, xx)  BY <2>1 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1
  <2>2. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xx : StartLeadership(i, xx)  BY <2>2 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1
  <2> QED BY <1>2, <2>1, <2>2 DEF BecomeLeader
<1>4. e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
  BY <1>3 DEF StartLeadership
<1>5. log'[i] = xlog  BY <1>3 DEF StartLeadership, B7, IT, ITb, I0
<1> QED BY <1>4, <1>5

LEMMA StageMonoStep ==
  ASSUME B7, PNext
  PROVE  \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]
<1>1. SStepCases  BY SStep DEF B7
<1>2. DOMAIN stageEntries = Server  BY DEF B7, IT, ITb, I0
<1> QED BY <1>1, <1>2 DEF SStepCases

THEOREM X1Step ==
  ASSUME R9, X1, RNext
  PROVE  X1'
<1>P. PNext  BY DEF RNext, QNext
<1>0. TypeOK' /\ Inv'  BY <1>P, StepInv DEF R9, B7
<1>0a. IT'  BY <1>P, ITStep DEF R9, B7
<1>0b. AL \subseteq AL'  BY <1>P, ALMono
<1>0c. \A i \in Server : log'[i] \in AL'  BY ALCurrent
<1>0d. \A a : a \in hb' <=> (a \in hb \/ \E k \in NewProl : a = <<k, currentTerm'[k], log'[k]>> )  BY DEF RNext, QNext
<1>0e. \A a : a \in hl' <=> (a \in hl \/ \E k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>)  BY DEF RNext
<1>0f. NewRV /\ NewAE  BY <1>P, NewRVThm, NewAEThm DEF R9, B7
<1>0g. VC  BY <1>P, VCls DEF R9, B7
<1>0h. \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]  BY <1>P, StageMonoStep DEF R9
<1>0i. hb \subseteq hb'  BY <1>0d
<1>1. X1a'
  <2> SUFFICES ASSUME NEW a \in hb' PROVE a[3] \in AL'  BY DEF X1a
  <2>1. CASE a \in hb  BY <2>1, <1>0b DEF X1, X1a
  <2>2. CASE a \notin hb
    <3>1. PICK k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3> QED BY <3>1, <1>0c DEF NewProl
  <2> QED BY <2>1, <2>2
<1>2. X1b'
  <2> SUFFICES ASSUME NEW a \in hl' PROVE a[2] \in AL'  BY DEF X1b
  <2>1. CASE a \in hl  BY <2>1, <1>0b DEF X1, X1b
  <2>2. CASE a \notin hl
    <3>1. PICK k \in Server : state'[k] = Leader /\ a = <<currentTerm'[k], log'[k]>>  BY <2>2, <1>0e
    <3> QED BY <3>1, <1>0c
  <2> QED BY <2>1, <2>2
<1>3. X1c'
  <2> SUFFICES ASSUME NEW e \in elections' PROVE e.elog \in AL'  BY DEF X1c
  <2>1. CASE e \in elections  BY <2>1, <1>0b DEF X1, X1c
  <2>2. CASE e \notin elections
    <3>1. PICK i \in Server : e.elog = log'[i]  BY <2>2, <1>P, ElecNew DEF R9
    <3> QED BY <3>1, <1>0c
  <2> QED BY <2>1, <2>2
<1>4. X1d'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendEntriesRequest PROVE m.mlog \in AL'  BY DEF X1d
  <2>1. CASE m \in DOMAIN messages  BY <2>1, <1>0b DEF X1, X1d
  <2>2. CASE m \notin DOMAIN messages
    <3>1. AECreate(m)  BY <2>2, <1>0f DEF NewAE
    <3>2. PICK i \in Server : m.mlog = log[i]  BY <3>1 DEF AECreate
    <3> QED BY <3>2, <1>0b DEF AL
  <2> QED BY <2>1, <2>2
<1>5. X1e'
  <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server, NEW e \in voterStageEntries'[i][j]
               PROVE  e \in stageEntries'[j]
    BY DEF X1e
  <2>1. CASE voterStageEntries'[i][j] = voterStageEntries[i][j]  BY <2>1, <1>0h DEF X1, X1e
  <2>2. CASE voterStageEntries'[i][j] = {}  BY <2>2
  <2>3. CASE \E m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ m.msource = j
               /\ voterStageEntries'[i][j] = voterStageEntries[i][j] \cup m.mstageEntries
    <3>1. PICK m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ m.msource = j
               /\ voterStageEntries'[i][j] = voterStageEntries[i][j] \cup m.mstageEntries  BY <2>3
    <3>2. CASE e \in voterStageEntries[i][j]  BY <3>2, <1>0h DEF X1, X1e
    <3>3. CASE e \in m.mstageEntries
      <4>1. m.mstageEntries \subseteq stageEntries[j]  BY <3>1 DEF R9, B7, IT, ITb, I6, MTy
      <4> QED BY <3>3, <4>1, <1>0h
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <1>0g, <2>1, <2>2, <2>3 DEF VC
<1>6. X1f' /\ X1g'
  <2>1. SStepCases  BY <1>P, SStep DEF R9, B7
  <2>2. DOMAIN stageEntries = Server /\ DOMAIN stageEntries' = Server  BY <1>0a DEF R9, B7, IT, ITb, I0
  <2>3. \A k \in NewProl : state'[k] = Proleptor /\ state[k] = Follower /\ currentTerm'[k] = currentTerm[k] + 1
    BY <1>P, PrStep, StateAssm DEF R9, B7, NewProl
  <2>4. CASE stageEntries' = stageEntries
    <3>1. X1f'
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
                   PROVE  \E a \in hb' : a[1] = ProleptorOf(e.term) /\ a[2] = e.term
        BY DEF X1f
      <4>1. PICK a \in hb : a[1] = ProleptorOf(e.term) /\ a[2] = e.term  BY <2>4 DEF X1, X1f
      <4> QED BY <4>1, <1>0i
    <3>2. X1g'
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k], NEW a \in hb',
                          a[1] = ProleptorOf(e.term), a[2] = e.term
                   PROVE  e.baseIndex = Len(a[3]) /\ e.baseTerm = LastTerm(a[3])
        BY DEF X1g
      <4>1. CASE a \in hb  BY <4>1, <2>4 DEF X1, X1g
      <4>2. CASE a \notin hb
        <5>1. PICK kk \in NewProl : a = <<kk, currentTerm'[kk], log'[kk]>>  BY <4>2, <1>0d
        <5>2. e \in stageEntries[k]  BY <2>4
        <5>3. ProleptorOf(e.term) \in Server /\ e \in stageEntries[ProleptorOf(e.term)]  BY <5>2 DEF R9, B7, KB, K2
        <5>4. kk = ProleptorOf(e.term) /\ e.term = currentTerm'[kk]  BY <5>1
        <5>5. e.term <= currentTerm[kk]  BY <5>3, <5>4 DEF R9, B7, KB, K1
        <5> QED BY <5>4, <5>5, <2>3, <5>1 DEF NewProl, R9, B7, TypeOK
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2
  <2>5. CASE \E i \in Server, v \in Value :
       /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
    <3>0. PICK i \in Server : \E v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <2>5
    <3>1. PICK v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <3>0
    <3>2. UNCHANGED <<state, currentTerm, log>>  BY <3>1, StateAssm DEF ClientRequest, serverVars, logVars
    <3>3. <<i, currentTerm[i], log[i]>> \in hb /\ ProleptorOf(currentTerm[i]) = i
      BY <3>1 DEF R9, B7, HB, H2, JB, JB4, TypeOK
    <3>4. \A k \in Server : k # i => stageEntries'[k] = stageEntries[k]  BY <3>1, <2>2
    <3>5. stageEntries'[i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}
      BY <3>1, <2>2
    <3>6. X1f'
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
                   PROVE  \E a \in hb' : a[1] = ProleptorOf(e.term) /\ a[2] = e.term
        BY DEF X1f
      <4>1. CASE k = i /\ e \notin stageEntries[i]
        <5>1. e.term = currentTerm[i]  BY <4>1, <3>5
        <5> QED BY <5>1, <3>3, <1>0i
      <4>2. CASE ~(k = i /\ e \notin stageEntries[i])
        <5>1. e \in stageEntries[k]  BY <4>2, <3>4, <3>5
        <5>2. PICK a \in hb : a[1] = ProleptorOf(e.term) /\ a[2] = e.term  BY <5>1 DEF X1, X1f
        <5> QED BY <5>2, <1>0i
      <4> QED BY <4>1, <4>2
    <3>7. X1g'
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k], NEW a \in hb',
                          a[1] = ProleptorOf(e.term), a[2] = e.term
                   PROVE  e.baseIndex = Len(a[3]) /\ e.baseTerm = LastTerm(a[3])
        BY DEF X1g
      <4>0. a \in hb \/ (\E kk \in NewProl : a = <<kk, currentTerm'[kk], log'[kk]>>)  BY <1>0d
      <4>1. CASE k = i /\ e \notin stageEntries[i]
        <5>1. e.term = currentTerm[i] /\ e.baseIndex = Len(log[i]) /\ e.baseTerm = LastTerm(log[i])  BY <4>1, <3>5
        <5>2. a \in hb
          <6> SUFFICES ASSUME a \notin hb PROVE FALSE  OBVIOUS
          <6>1. PICK kk \in NewProl : a = <<kk, currentTerm'[kk], log'[kk]>>  BY <4>0
          <6>2. kk = i  BY <6>1, <5>1, <3>3
          <6> QED BY <6>2, <2>3, StateAssm, <3>1
        <5>3. a = <<i, currentTerm[i], log[i]>>  BY <5>1, <5>2, <3>3 DEF R9, B7, HB, H3
        <5> QED BY <5>1, <5>3
      <4>2. CASE ~(k = i /\ e \notin stageEntries[i])
        <5>1. e \in stageEntries[k]  BY <4>2, <3>4, <3>5
        <5>2. CASE a \in hb  BY <5>1, <5>2 DEF X1, X1g
        <5>3. CASE a \notin hb
          <6>1. PICK kk \in NewProl : a = <<kk, currentTerm'[kk], log'[kk]>>  BY <4>0, <5>3
          <6>2. ProleptorOf(e.term) \in Server /\ e \in stageEntries[ProleptorOf(e.term)]  BY <5>1 DEF R9, B7, KB, K2
          <6>3. e.term <= currentTerm[kk]  BY <6>1, <6>2 DEF R9, B7, KB, K1
          <6> QED BY <6>1, <6>3, <2>3 DEF NewProl, R9, B7, TypeOK
        <5> QED BY <5>2, <5>3
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>6, <3>7
  <2>6. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>
    <3>0. PICK i \in Server : \E j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <2>6
    <3>1. PICK j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <3>0
    <3>2. PICK m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <3>1
    <3>3. m.mentry \in stageEntries[j]  BY <3>2 DEF R9, B7, IT, ITb, I6, MTy
    <3>4. \A k \in Server : k # i => stageEntries'[k] = stageEntries[k]  BY <3>2, <2>2
    <3>5. stageEntries'[i] = stageEntries[i] \cup {m.mentry}  BY <3>2, <2>2
    <3>6. X1f'
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k]
                   PROVE  \E a \in hb' : a[1] = ProleptorOf(e.term) /\ a[2] = e.term
        BY DEF X1f
      <4>1. e \in stageEntries[k] \/ e = m.mentry  BY <3>4, <3>5
      <4>2. e \in stageEntries[k] \/ e \in stageEntries[j]  BY <4>1, <3>3
      <4>3. PICK kk \in Server : e \in stageEntries[kk]  BY <4>2
      <4>4. PICK a \in hb : a[1] = ProleptorOf(e.term) /\ a[2] = e.term  BY <4>3 DEF X1, X1f
      <4> QED BY <4>4, <1>0i
    <3>7. X1g'
      <4> SUFFICES ASSUME NEW k \in Server, NEW e \in stageEntries'[k], NEW a \in hb',
                          a[1] = ProleptorOf(e.term), a[2] = e.term
                   PROVE  e.baseIndex = Len(a[3]) /\ e.baseTerm = LastTerm(a[3])
        BY DEF X1g
      <4>1. e \in stageEntries[k] \/ e \in stageEntries[j]  BY <3>4, <3>5, <3>3
      <4>2. PICK kk \in Server : e \in stageEntries[kk]  BY <4>1
      <4>3. CASE a \in hb  BY <4>2, <4>3 DEF X1, X1g
      <4>4. CASE a \notin hb
        <5>1. PICK k2 \in NewProl : a = <<k2, currentTerm'[k2], log'[k2]>>  BY <4>4, <1>0d
        <5>2. ProleptorOf(e.term) \in Server /\ e \in stageEntries[ProleptorOf(e.term)]  BY <4>2 DEF R9, B7, KB, K2
        <5>3. e.term <= currentTerm[k2]  BY <5>1, <5>2 DEF R9, B7, KB, K1
        <5> QED BY <5>1, <5>3, <2>3 DEF NewProl, R9, B7, TypeOK
      <4> QED BY <4>3, <4>4
    <3> QED BY <3>6, <3>7
  <2> QED BY <2>1, <2>4, <2>5, <2>6 DEF SStepCases
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6 DEF X1


THEOREM FactX1 == RSpec => [](R9 /\ X1)
<1>1. RSpec => [](R9)  BY FactHL DEF R9
<1>2. RInit => X1  BY X1Init
<1>3. R9 /\ X1 /\ [RNext]_<<vars, vh, hb, hl>> => X1'
  <2> SUFFICES ASSUME R9, X1, [RNext]_<<vars, vh, hb, hl>> PROVE X1'  OBVIOUS
  <2>1. CASE RNext  BY <2>1, X1Step
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl>>
    <3>1. UNCHANGED <<allLogs, log, hb, hl, elections, messages, voterStageEntries, stageEntries>>
      BY <2>2 DEF vars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF X1, X1a, X1b, X1c, X1d, X1e, X1f, X1g, AL
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF RSpec

=============================================================================
