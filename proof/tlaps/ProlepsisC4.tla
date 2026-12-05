------------------------------ MODULE ProlepsisC4 ------------------------------
(***************************************************************************)
(* Commit part, step 4: requests and vote grants (hv): every counted vote  *)
(* of an election has a record <<grant, voter's log>> whose vote-time log  *)
(* is compatible (logOk) with the candidate's / proleptor's base log.      *)
(***************************************************************************)
EXTENDS ProlepsisC3

LogOkLast(L0, l) == \/ LastTerm(L0) > LastTerm(l)
                    \/ LastTerm(L0) = LastTerm(l) /\ Len(L0) >= Len(l)

RQ1 == \A m \in DOMAIN messages : m.mtype = RequestVoteRequest =>
         \E a \in hc : a[1] = m.msource /\ a[2] = m.mterm
                       /\ m.mlastLogTerm = LastTerm(a[3]) /\ m.mlastLogIndex = Len(a[3])
RQ2 == \A m \in DOMAIN messages : m.mtype = RequestLeadershipRequest =>
         \E a \in hb : a[1] = m.msource /\ a[2] = m.mterm /\ m.mlastLog = LastLog(a[3])
GM == \A m \in hm : IsGrant(m) =>
         /\ (m.mtype = RequestVoteResponse => \E a \in hc : a[1] = m.mdest /\ a[2] = m.mterm)
         /\ (m.mtype = RequestLeadershipResponse => \E a \in hb : a[1] = m.mdest /\ a[2] = m.mterm)
HVB == \A rec \in hv :
         /\ IsGrant(rec[1]) /\ rec[1].msource \in Server /\ rec[1].mterm \in Nat /\ Typed(rec[2])
         /\ <<rec[1].msource, rec[1].mterm, rec[2]>> \in htl
         /\ rec[1].mterm <= currentTerm[rec[1].msource]
         /\ (rec[1].mtype = RequestVoteResponse =>
               \E a \in hc : a[1] = rec[1].mdest /\ a[2] = rec[1].mterm /\ LogOkLast(a[3], rec[2]))
         /\ (rec[1].mtype = RequestLeadershipResponse =>
               \E a \in hb : /\ a[1] = rec[1].mdest /\ a[2] = rec[1].mterm /\ ProleptorOf(a[2]) = a[1]
                             /\ LogOkLast(a[3], rec[2])
                             /\ IsLastLogReadyForNewStage(LastLog(a[3]),
                                  PastStageEntries(rec[1].msource, rec[1].mterm)))
HV8 == \A m \in hm : IsGrant(m) =>
         (\E rec \in hv : rec[1] = m) \/ (\E e \in elections : e.eterm = m.mterm)
HV0 == \A c \in Server : (state[c] \in {Candidate, Proleptor} /\ \A e \in elections : e.eterm # currentTerm[c]) =>
         \A j \in votesGranted[c] : \E rec \in hv :
            /\ rec[1].msource = j /\ rec[1].mdest = c /\ rec[1].mterm = currentTerm[c]
            /\ (state[c] = Candidate => rec[1].mtype = RequestVoteResponse)
            /\ (state[c] = Proleptor => rec[1].mtype = RequestLeadershipResponse)
HV7 == \A e \in elections : \A j \in e.evotes : \E rec \in hv :
         /\ rec[1].msource = j /\ rec[1].mdest = e.eleader /\ rec[1].mterm = e.eterm
         /\ ((\E a \in hc : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestVoteResponse)
         /\ ((\E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestLeadershipResponse)
RQB == RQ1 /\ RQ2 /\ GM /\ HVB /\ HV8 /\ HV0 /\ HV7

R13 == R12 /\ HCB

THEOREM RQInit == TInit => RQB
<1> SUFFICES ASSUME TInit PROVE RQB  OBVIOUS
<1>1. hv = {} /\ hc = {} /\ hm = DOMAIN messages /\ hb = {} /\ elections = {}
  BY DEF TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars
<1>2. DOMAIN messages = {}  BY DEF TInit, SInit, RInit, QInit, PInit, Init
<1>3. state = [i \in Server |-> Follower]  BY DEF TInit, SInit, RInit, QInit, PInit, Init, InitServerVars
<1> QED BY <1>1, <1>2, <1>3, StateAssm DEF RQB, RQ1, RQ2, GM, HVB, HV8, HV0, HV7


LEMMA PastStable ==
  ASSUME R13, PNext, NEW j \in Server, NEW v \in Nat, v <= currentTerm[j]
  PROVE  PastStageEntries(j, v)' = PastStageEntries(j, v)
<1>1. SStepCases  BY SStep DEF R13, R12, R11, R10, R9, B7
<1>2. DOMAIN stageEntries = Server  BY DEF R13, R12, R11, R10, R9, B7, IT, ITb, I0
<1>3. CASE stageEntries' = stageEntries  BY <1>3 DEF PastStageEntries
<1>4. CASE \E i \in Server, v2 \in Value :
       /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v2)
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v2]}]
  <2>0. PICK i \in Server : \E v2 \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v2)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v2]}]  BY <1>4
  <2>1. PICK v2 \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v2)
         /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v2]}]  BY <2>0
  <2>2. ProleptorOf(currentTerm[i]) = i  BY <2>1 DEF R13, R12, R11, R10, R9, B7, JB, JB4
  <2>3. CASE i = j
    <3>1. stageEntries'[j] = stageEntries[j] \cup {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v2]}  BY <2>1, <2>3, <1>2
    <3> QED BY <3>1, <2>2, <2>3 DEF PastStageEntries
  <2>4. CASE i # j
    <3>1. stageEntries'[j] = stageEntries[j]  BY <2>1, <2>4, <1>2
    <3> QED BY <3>1 DEF PastStageEntries
  <2> QED BY <2>3, <2>4
<1>5. CASE \E i \in Server, j2 \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j2
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j2, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j2]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>
  <2>0. PICK i \in Server : \E j2 \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j2
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j2, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j2]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <1>5
  <2>1. PICK j2 \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j2
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j2, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j2]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <2>0
  <2>2. PICK m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j2
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j2, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j2]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <2>1
  <2>3. m.mentry.term = m.mterm /\ m.mterm = currentTerm[i]  BY <2>2 DEF R13, R12, R11, R10, R9, B7, JB, JB2, JB2one, ASEAcc, CanVoteForProleptor
  <2>4. CASE i = j
    <3>1. stageEntries'[j] = stageEntries[j] \cup {m.mentry}  BY <2>2, <2>4, <1>2
    <3>2. ~(m.mentry.term < v)  BY <2>3, <2>4, <2>2 DEF R13, R12, R11, R10, R9, B7, TypeOK, IT, ITb, I3, StgOK
    <3> QED BY <3>1, <3>2 DEF PastStageEntries
  <2>5. CASE i # j
    <3>1. stageEntries'[j] = stageEntries[j]  BY <2>2, <2>5, <1>2
    <3> QED BY <3>1 DEF PastStageEntries
  <2> QED BY <2>4, <2>5
<1> QED BY <1>1, <1>3, <1>4, <1>5 DEF SStepCases


LEMMA ElecNew2 ==
  ASSUME R13, PNext, NEW e \in elections', e \notin elections
  PROVE  \E i \in Server : /\ e.eleader = i /\ e.eterm = currentTerm[i] /\ e.evotes = votesGranted[i]
                           /\ state[i] \in {Candidate, Proleptor} /\ state'[i] = Leader
                           /\ \A e0 \in elections : e0.eterm # currentTerm[i]
<1>1. elections' = elections \/ \E i \in Server : BecomeLeader(i)  BY StartCase DEF R13, R12, R11, R10, R9, B7
<1>2. PICK i \in Server : BecomeLeader(i)  BY <1>1
<1>3. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
  <2>1. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xx : StartLeadership(i, xx) /\ state[i] = Candidate  BY <2>1 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1
  <2>2. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xx : StartLeadership(i, xx) /\ state[i] = Proleptor  BY <2>2 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1
  <2> QED BY <1>2, <2>1, <2>2 DEF BecomeLeader
<1>4. e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
  BY <1>3 DEF StartLeadership
<1>5. state'[i] = Leader  BY <1>3 DEF StartLeadership, R13, R12, R11, R10, R9, B7, TypeOK
<1>P2. LInv'  BY LStepInv DEF R13, R12, R11, R10, R9, B7
<1>P3. elections \subseteq elections'  BY ElecMono DEF R13, R12, R11, R10, R9, B7
<1>6. \A e0 \in elections : e0.eterm # currentTerm[i]
  <2> SUFFICES ASSUME NEW e0 \in elections, e0.eterm = currentTerm[i] PROVE FALSE  OBVIOUS
  <2>1. e0 \in elections'  BY <1>P3
  <2>2. \A a, b \in elections' : a.eterm = b.eterm => a = b
    BY <1>P2 DEF LInv, LInv3
  <2>3. e \in elections'  OBVIOUS
  <2>4. e.eterm = e0.eterm  BY <1>4
  <2> QED BY <2>1, <2>2, <2>3, <2>4
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6


THEOREM RQStep ==
  ASSUME R13, RQB, TNext
  PROVE  RQB'
<1>P. RNext /\ PNext  BY DEF TNext, SNext, RNext, QNext
<1>0. TypeOK' /\ Inv'  BY <1>P, StepInv DEF R13, R12, R11, R10, R9, B7
<1>0a. IT'  BY <1>P, ITStep DEF R13, R12, R11, R10, R9, B7
<1>PN. PNext  BY <1>P
<1>0k. \A k \in NewCand : currentTerm'[k] = currentTerm[k] + 1
  <2>1. \A k \in Server : state'[k] = Candidate =>
          \/ state[k] = Candidate /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k]
          \/ currentTerm'[k] = currentTerm[k] + 1 /\ log'[k] = log[k]
    BY <1>PN, CandStep DEF R13, R12, R11, R10, R9, B7
  <2> QED BY <2>1 DEF NewCand
<1>0b. NewSh  BY <1>P, NewShThm DEF R13, R12, R11, R10, R9, B7
<1>0c. hc \subseteq hc' /\ hb \subseteq hb' /\ htl \subseteq htl' /\ hm \subseteq hm' /\ hv \subseteq hv'
  <2>1. hb \subseteq hb'  BY <1>P DEF RNext, QNext
  <2> QED BY <2>1 DEF TNext, SNext
<1>0d. elections \subseteq elections'  BY <1>P, ElecMono DEF R13, R12, R11, R10, R9, B7
<1>0e. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ currentTerm'[k] >= currentTerm[k]
  BY <1>P, GoodStep, <1>0 DEF Good, TypeOK, R13, R12, R11, R10, R9, B7
<1>0f. \A rec : rec \in hv' <=> (rec \in hv \/ \E r \in NewGrants : rec = <<r, log[r.msource]>>)  BY DEF TNext
<1>0g. \A r \in NewGrants : r \in DOMAIN messages' /\ r \notin DOMAIN messages /\ IsGrant(r)
                              /\ \A e \in elections : e.eterm # r.mterm
  BY DEF NewGrants
<1>0h. \A r \in NewGrants : Sh(r)  BY <1>0b, <1>0g DEF NewSh
<1>0i. \A m : m \in hm' <=> (m \in hm \/ m \in DOMAIN messages')  BY DEF TNext, SNext
<1>0j. \A rec : rec \in hc' => (rec \in hc \/ \E k \in NewCand : rec = <<k, currentTerm'[k], log'[k]>>)  BY DEF TNext
<1>1. RQ1'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = RequestVoteRequest
               PROVE  \E a \in hc' : a[1] = m.msource /\ a[2] = m.mterm
                                     /\ m.mlastLogTerm = LastTerm(a[3]) /\ m.mlastLogIndex = Len(a[3])
    BY DEF RQ1
  <2>1. CASE m \in DOMAIN messages  BY <2>1, <1>0c DEF RQB, RQ1
  <2>2. CASE m \notin DOMAIN messages
    <3>1. Sh(m)  BY <2>2, <1>0b DEF NewSh
    <3>2. PICK i \in Server : m.msource = i /\ state[i] = Candidate /\ m.mterm = currentTerm[i]
                              /\ m.mlastLogTerm = LastTerm(log[i]) /\ m.mlastLogIndex = Len(log[i])
      BY <3>1 DEF Sh
    <3>3. <<i, currentTerm[i], log[i]>> \in hc  BY <3>2 DEF R13, HCB, HC1
    <3> QED BY <3>2, <3>3, <1>0c
  <2> QED BY <2>1, <2>2
<1>2. RQ2'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = RequestLeadershipRequest
               PROVE  \E a \in hb' : a[1] = m.msource /\ a[2] = m.mterm /\ m.mlastLog = LastLog(a[3])
    BY DEF RQ2
  <2>1. CASE m \in DOMAIN messages  BY <2>1, <1>0c DEF RQB, RQ2
  <2>2. CASE m \notin DOMAIN messages
    <3>1. Sh(m)  BY <2>2, <1>0b DEF NewSh
    <3>2. PICK i \in Server : m.msource = i /\ state[i] = Proleptor /\ m.mterm = currentTerm[i] /\ m.mlastLog = LastLog(log[i])
      BY <3>1 DEF Sh
    <3>3. <<i, currentTerm[i], log[i]>> \in hb  BY <3>2 DEF R13, R12, R11, R10, R9, B7, HB, H2
    <3> QED BY <3>2, <3>3, <1>0c
  <2> QED BY <2>1, <2>2
<1>3. GM'
  <2> SUFFICES ASSUME NEW m \in hm', IsGrant(m)
               PROVE  /\ (m.mtype = RequestVoteResponse => \E a \in hc' : a[1] = m.mdest /\ a[2] = m.mterm)
                      /\ (m.mtype = RequestLeadershipResponse => \E a \in hb' : a[1] = m.mdest /\ a[2] = m.mterm)
    BY DEF GM
  <2>1. CASE m \in hm  BY <2>1, <1>0c DEF RQB, GM
  <2>2. CASE m \notin hm
    <3>1. m \in DOMAIN messages' /\ m \notin DOMAIN messages  BY <2>2, <1>0i DEF RQB, G1a, R13, R12, GA
    <3>2. Sh(m)  BY <3>1, <1>0b DEF NewSh
    <3>3. PICK i \in Server : \E req \in DOMAIN messages :
            /\ m.msource = i /\ m.mdest = req.msource /\ m.mterm = currentTerm[i] /\ req.mterm = currentTerm[i]
            /\ (m.mtype = RequestVoteResponse => req.mtype = RequestVoteRequest)
            /\ (m.mtype = RequestLeadershipResponse => req.mtype = RequestLeadershipRequest)
      BY <3>2 DEF Sh, IsGrant
    <3>4. PICK req \in DOMAIN messages :
            /\ m.msource = i /\ m.mdest = req.msource /\ m.mterm = currentTerm[i] /\ req.mterm = currentTerm[i]
            /\ (m.mtype = RequestVoteResponse => req.mtype = RequestVoteRequest)
            /\ (m.mtype = RequestLeadershipResponse => req.mtype = RequestLeadershipRequest)  BY <3>3
    <3>5. CASE m.mtype = RequestVoteResponse
      <4>1. PICK a \in hc : a[1] = req.msource /\ a[2] = req.mterm  BY <3>4, <3>5 DEF RQB, RQ1
      <4> QED BY <4>1, <3>4, <3>5, <1>0c, MsgTypeAssm
    <3>6. CASE m.mtype = RequestLeadershipResponse
      <4>1. PICK a \in hb : a[1] = req.msource /\ a[2] = req.mterm  BY <3>4, <3>6 DEF RQB, RQ2
      <4> QED BY <4>1, <3>4, <3>6, <1>0c, MsgTypeAssm
    <3> QED BY <3>5, <3>6 DEF IsGrant
  <2> QED BY <2>1, <2>2
<1>4. HVB'
  <2> SUFFICES ASSUME NEW rec \in hv'
               PROVE  /\ IsGrant(rec[1]) /\ rec[1].msource \in Server /\ rec[1].mterm \in Nat /\ Typed(rec[2])
                      /\ <<rec[1].msource, rec[1].mterm, rec[2]>> \in htl'
                      /\ rec[1].mterm <= currentTerm'[rec[1].msource]
                      /\ (rec[1].mtype = RequestVoteResponse =>
                            \E a \in hc' : a[1] = rec[1].mdest /\ a[2] = rec[1].mterm /\ LogOkLast(a[3], rec[2]))
                      /\ (rec[1].mtype = RequestLeadershipResponse =>
                            \E a \in hb' : /\ a[1] = rec[1].mdest /\ a[2] = rec[1].mterm /\ ProleptorOf(a[2]) = a[1]
                                          /\ LogOkLast(a[3], rec[2])
                                          /\ IsLastLogReadyForNewStage(LastLog(a[3]),
                                               PastStageEntries(rec[1].msource, rec[1].mterm)'))
    BY DEF HVB
  <2>1. CASE rec \in hv
    <3>0. IsGrant(rec[1]) /\ rec[1].msource \in Server /\ rec[1].mterm \in Nat /\ Typed(rec[2])
          /\ <<rec[1].msource, rec[1].mterm, rec[2]>> \in htl /\ rec[1].mterm <= currentTerm[rec[1].msource]
      BY <2>1 DEF RQB, HVB
    <3>1. rec[1].mterm <= currentTerm'[rec[1].msource]  BY <3>0, <1>0e, SMT
    <3>2. PastStageEntries(rec[1].msource, rec[1].mterm)' = PastStageEntries(rec[1].msource, rec[1].mterm)
      BY <3>0, <1>PN, PastStable
    <3> QED BY <2>1, <3>0, <3>1, <3>2, <1>0c DEF RQB, HVB
  <2>2. CASE rec \notin hv
    <3>1. PICK r \in NewGrants : rec = <<r, log[r.msource]>>  BY <2>2, <1>0f
    <3>2. Sh(r) /\ IsGrant(r)  BY <3>1, <1>0g, <1>0h
    <3>3. PICK i \in Server : \E req \in DOMAIN messages :
            /\ r.msource = i /\ r.mdest = req.msource /\ r.mterm = currentTerm[i]
            /\ req.mterm = currentTerm[i] /\ req.mdest = i /\ votedFor[i] \in {Nil, req.msource}
            /\ (r.mtype = RequestVoteResponse =>
                  /\ req.mtype = RequestVoteRequest /\ r.mlog = log[i]
                  /\ r.mstageEntries = PastStageEntries(i, req.mterm) /\ LogOkRV(req, i))
            /\ (r.mtype = RequestLeadershipResponse =>
                  /\ req.mtype = RequestLeadershipRequest /\ ProleptorOf(req.mterm) = req.msource
                  /\ LogOkRL(req, i)
                  /\ IsLastLogReadyForNewStage(req.mlastLog, PastStageEntries(i, req.mterm)))
      BY <3>2 DEF Sh, IsGrant
    <3>4. PICK req \in DOMAIN messages :
            /\ r.msource = i /\ r.mdest = req.msource /\ r.mterm = currentTerm[i]
            /\ req.mterm = currentTerm[i] /\ req.mdest = i /\ votedFor[i] \in {Nil, req.msource}
            /\ (r.mtype = RequestVoteResponse =>
                  /\ req.mtype = RequestVoteRequest /\ r.mlog = log[i]
                  /\ r.mstageEntries = PastStageEntries(i, req.mterm) /\ LogOkRV(req, i))
            /\ (r.mtype = RequestLeadershipResponse =>
                  /\ req.mtype = RequestLeadershipRequest /\ ProleptorOf(req.mterm) = req.msource
                  /\ LogOkRL(req, i)
                  /\ IsLastLogReadyForNewStage(req.mlastLog, PastStageEntries(i, req.mterm)))
      BY <3>3
    <3>5. Typed(log[i]) /\ currentTerm[i] \in Nat  BY DEF R13, R12, R11, R10, R9, B7, IT, ITb, I1, TypeOK
    <3>6. <<i, currentTerm[i], log[i]>> \in htl'  BY <1>0c DEF R13, R12, GA, G1b
    <3>7. rec[1] = r /\ rec[2] = log[i]  BY <3>1, <3>4
    <3>8. CASE r.mtype = RequestVoteResponse
      <4>1. PICK a \in hc : a[1] = req.msource /\ a[2] = req.mterm
                            /\ req.mlastLogTerm = LastTerm(a[3]) /\ req.mlastLogIndex = Len(a[3])
        BY <3>4, <3>8 DEF RQB, RQ1
      <4>2. LogOkLast(a[3], log[i])  BY <3>4, <3>8, <4>1 DEF LogOkRV, LogOkLast
      <4> QED BY <3>2, <3>4, <3>5, <3>6, <3>7, <3>8, <4>1, <4>2, <1>0c, <1>0e, MsgTypeAssm DEF R13, R12, R11, R10, R9, B7, TypeOK
    <3>9. CASE r.mtype = RequestLeadershipResponse
      <4>1. PICK a \in hb : a[1] = req.msource /\ a[2] = req.mterm /\ req.mlastLog = LastLog(a[3])
        BY <3>4, <3>9 DEF RQB, RQ2
      <4>2. LogOkLast(a[3], log[i])  BY <3>4, <3>9, <4>1 DEF LogOkRL, LogOkLast, LastLog
      <4>3. ProleptorOf(a[2]) = a[1]  BY <4>1, <3>4, <3>9
      <4>4. PastStageEntries(i, req.mterm)' = PastStageEntries(i, req.mterm)
        BY <3>4, <3>5, <1>PN, PastStable DEF R13, R12, R11, R10, R9, B7, TypeOK
      <4> QED BY <3>2, <3>4, <3>5, <3>6, <3>7, <3>9, <4>1, <4>2, <4>3, <4>4, <1>0c, <1>0e, MsgTypeAssm DEF R13, R12, R11, R10, R9, B7, TypeOK, LastLog
    <3> QED BY <3>2, <3>8, <3>9 DEF IsGrant
  <2> QED BY <2>1, <2>2
<1>5. HV8'
  <2> SUFFICES ASSUME NEW m \in hm', IsGrant(m)
               PROVE  (\E rec \in hv' : rec[1] = m) \/ (\E e \in elections' : e.eterm = m.mterm)
    BY DEF HV8
  <2>1. CASE m \in hm  BY <2>1, <1>0c, <1>0d DEF RQB, HV8
  <2>2. CASE m \notin hm
    <3>1. m \in DOMAIN messages' /\ m \notin DOMAIN messages  BY <2>2, <1>0i DEF RQB, G1a, R13, R12, GA
    <3>2. CASE \E e \in elections : e.eterm = m.mterm  BY <3>2, <1>0d
    <3>3. CASE \A e \in elections : e.eterm # m.mterm
      <4>1. m \in NewGrants  BY <3>1, <3>3 DEF NewGrants
      <4> QED BY <4>1, <1>0f
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>6. HV0'
  <2> SUFFICES ASSUME NEW c \in Server, state'[c] \in {Candidate, Proleptor},
                      \A e \in elections' : e.eterm # currentTerm'[c], NEW j \in votesGranted'[c]
               PROVE  \E rec \in hv' : /\ rec[1].msource = j /\ rec[1].mdest = c /\ rec[1].mterm = currentTerm'[c]
                                      /\ (state'[c] = Candidate => rec[1].mtype = RequestVoteResponse)
                                      /\ (state'[c] = Proleptor => rec[1].mtype = RequestLeadershipResponse)
    BY DEF HV0
  <2>1. TypeOK' /\ Good  BY <1>0, <1>P, GoodStep DEF R13, R12, R11, R10, R9, B7
  <2>2. votesGranted'[c] = {} \/ (/\ state[c] # Follower /\ currentTerm'[c] = currentTerm[c]
                                  /\ \A l \in votesGranted'[c] : l \in votesGranted[c] \/
                                       \E m \in DOMAIN messages : IsGrant(m) /\ m.msource = l /\ m.mdest = c /\ m.mterm = currentTerm[c])
    BY <2>1, StateAssm DEF Good
  <2>3. state[c] \in {Candidate, Proleptor} /\ state'[c] = state[c] /\ currentTerm'[c] = currentTerm[c]
    <3>1. JSF  BY <1>P, JSFacts DEF R13, R12, R11, R10, R9, B7
    <3>2. state[c] # Follower /\ currentTerm'[c] = currentTerm[c]  BY <2>2, <1>0e
    <3>3. \/ state[c] = state'[c] /\ currentTerm'[c] = currentTerm[c] \/ currentTerm'[c] > currentTerm[c]  BY <3>1, <1>0e DEF JSF
    <3> QED BY <3>2, <3>3, <1>0e, StateAssm DEF R13, R12, R11, R10, R9, B7, TypeOK
  <2>4. \A e \in elections : e.eterm # currentTerm[c]  BY <2>3, <1>0d
  <2>5. CASE j \in votesGranted[c]
    <3>1. \E rec \in hv : /\ rec[1].msource = j /\ rec[1].mdest = c /\ rec[1].mterm = currentTerm[c]
                          /\ (state[c] = Candidate => rec[1].mtype = RequestVoteResponse)
                          /\ (state[c] = Proleptor => rec[1].mtype = RequestLeadershipResponse)
      BY <2>3, <2>4, <2>5 DEF RQB, HV0
    <3> QED BY <3>1, <2>3, <1>0c
  <2>6. CASE \E m \in DOMAIN messages : IsGrant(m) /\ m.msource = j /\ m.mdest = c /\ m.mterm = currentTerm[c]
    <3>1. PICK m \in DOMAIN messages : IsGrant(m) /\ m.msource = j /\ m.mdest = c /\ m.mterm = currentTerm[c]  BY <2>6
    <3>2. m \in hm  BY <3>1 DEF R13, R12, GA, G1a
    <3>3. (\E rec \in hv : rec[1] = m) \/ (\E e \in elections : e.eterm = m.mterm)  BY <3>1, <3>2 DEF RQB, HV8
    <3>4. PICK rec \in hv : rec[1] = m  BY <3>3, <2>4, <3>1
    <3>5. state[c] = Candidate => m.mtype = RequestVoteResponse
      <4> SUFFICES ASSUME state[c] = Candidate, m.mtype = RequestLeadershipResponse PROVE FALSE  BY <3>1 DEF IsGrant
      <4>1. PICK b \in hb : b[1] = m.mdest /\ b[2] = m.mterm  BY <3>2, <3>1 DEF RQB, GM
      <4>2. <<c, currentTerm[c], log[c]>> \in hc  BY DEF R13, HCB, HC1
      <4> QED BY <4>1, <4>2, <3>1 DEF R13, HCB, HC5
    <3>6. state[c] = Proleptor => m.mtype = RequestLeadershipResponse
      <4> SUFFICES ASSUME state[c] = Proleptor, m.mtype = RequestVoteResponse PROVE FALSE  BY <3>1 DEF IsGrant
      <4>1. PICK a \in hc : a[1] = m.mdest /\ a[2] = m.mterm  BY <3>2, <3>1 DEF RQB, GM
      <4>2. <<c, currentTerm[c], log[c]>> \in hb  BY DEF R13, R12, R11, R10, R9, B7, HB, H2
      <4> QED BY <4>1, <4>2, <3>1 DEF R13, HCB, HC5
    <3> QED BY <3>1, <3>4, <3>5, <3>6, <2>3, <1>0c
  <2> QED BY <2>2, <2>5, <2>6
<1>7. HV7'
  <2> SUFFICES ASSUME NEW e \in elections', NEW j \in e.evotes
               PROVE  \E rec \in hv' : /\ rec[1].msource = j /\ rec[1].mdest = e.eleader /\ rec[1].mterm = e.eterm
                                      /\ ((\E a \in hc' : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestVoteResponse)
                                      /\ ((\E a \in hb' : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestLeadershipResponse)
    BY DEF HV7
  <2>1. CASE e \in elections
    <3>1. PICK rec \in hv : /\ rec[1].msource = j /\ rec[1].mdest = e.eleader /\ rec[1].mterm = e.eterm
                            /\ ((\E a \in hc : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestVoteResponse)
                            /\ ((\E a \in hb : a[1] = e.eleader /\ a[2] = e.eterm) => rec[1].mtype = RequestLeadershipResponse)
      BY <2>1 DEF RQB, HV7
    <3>2. \A a \in hc' : (a[1] = e.eleader /\ a[2] = e.eterm) => a \in hc
      <4> SUFFICES ASSUME NEW a \in hc', a[1] = e.eleader, a[2] = e.eterm, a \notin hc PROVE FALSE  OBVIOUS
      <4>1. PICK k \in NewCand : a = <<k, currentTerm'[k], log'[k]>>  BY <1>0j
      <4>2. e.eterm <= currentTerm[e.eleader] /\ e.eleader = k  BY <2>1, <4>1 DEF R13, R12, R11, R10, R9, B7, LInv, LInv2, TypeOK
      <4>3. currentTerm'[k] = currentTerm[k] + 1  BY <4>1, <1>0k
      <4>4. currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ e.eterm \in Nat  BY <4>1, <1>0e, <2>1 DEF NewCand, R13, R12, R11, R10, R9, B7, LInv, TypeOK, IT, ITb, I7
      <4>5. e.eterm = currentTerm'[k]  BY <4>1
      <4> QED BY <4>2, <4>3, <4>4, <4>5, SMT
    <3>3. \A a \in hb' : (a[1] = e.eleader /\ a[2] = e.eterm) => a \in hb
      <4> SUFFICES ASSUME NEW a \in hb', a[1] = e.eleader, a[2] = e.eterm, a \notin hb PROVE FALSE  OBVIOUS
      <4>1. PICK k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>  BY DEF TNext, SNext, RNext, QNext
      <4>2. e.eterm <= currentTerm[e.eleader] /\ e.eleader = k  BY <2>1, <4>1 DEF R13, R12, R11, R10, R9, B7, LInv, LInv2, TypeOK
      <4>3. currentTerm'[k] = currentTerm[k] + 1
        BY <4>1, <1>P, PrStep, StateAssm DEF R13, R12, R11, R10, R9, B7, NewProl
      <4>4. currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ e.eterm \in Nat  BY <4>1, <1>0e, <2>1 DEF NewProl, R13, R12, R11, R10, R9, B7, LInv, TypeOK, IT, ITb, I7
      <4>5. e.eterm = currentTerm'[k]  BY <4>1
      <4> QED BY <4>2, <4>3, <4>4, <4>5, SMT
    <3> QED BY <3>1, <3>2, <3>3, <1>0c
  <2>2. CASE e \notin elections
    <3>1. PICK i \in Server : /\ e.eleader = i /\ e.eterm = currentTerm[i] /\ e.evotes = votesGranted[i]
                              /\ state[i] \in {Candidate, Proleptor} /\ state'[i] = Leader
                              /\ \A e0 \in elections : e0.eterm # currentTerm[i]
      BY <2>2, <1>P, ElecNew2 DEF R13, R12, R11, R10, R9, B7
    <3>2. PICK rec \in hv : /\ rec[1].msource = j /\ rec[1].mdest = i /\ rec[1].mterm = currentTerm[i]
                            /\ (state[i] = Candidate => rec[1].mtype = RequestVoteResponse)
                            /\ (state[i] = Proleptor => rec[1].mtype = RequestLeadershipResponse)
      BY <3>1 DEF RQB, HV0
    <3>3. (\E a \in hc' : a[1] = i /\ a[2] = currentTerm[i]) => state[i] = Candidate
      <4> SUFFICES ASSUME NEW a \in hc', a[1] = i, a[2] = currentTerm[i], state[i] = Proleptor PROVE FALSE  BY <3>1, StateAssm
      <4>1. a \in hc
        <5> SUFFICES ASSUME a \notin hc PROVE FALSE  OBVIOUS
        <5>1. PICK k \in NewCand : a = <<k, currentTerm'[k], log'[k]>>  BY <1>0j
        <5> QED BY <5>1, <3>1, StateAssm DEF NewCand
      <4>2. <<i, currentTerm[i], log[i]>> \in hb  BY <3>1 DEF R13, R12, R11, R10, R9, B7, HB, H2
      <4> QED BY <4>1, <4>2 DEF R13, HCB, HC5
    <3>4. (\E a \in hb' : a[1] = i /\ a[2] = currentTerm[i]) => state[i] = Proleptor
      <4> SUFFICES ASSUME NEW a \in hb', a[1] = i, a[2] = currentTerm[i], state[i] = Candidate PROVE FALSE  BY <3>1, StateAssm
      <4>1. a \in hb
        <5> SUFFICES ASSUME a \notin hb PROVE FALSE  OBVIOUS
        <5>1. PICK k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>  BY DEF TNext, SNext, RNext, QNext
        <5> QED BY <5>1, <3>1, StateAssm DEF NewProl
      <4>2. <<i, currentTerm[i], log[i]>> \in hc  BY <3>1 DEF R13, HCB, HC1
      <4> QED BY <4>1, <4>2 DEF R13, HCB, HC5
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>0c
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF RQB

THEOREM FactRQ == TSpec => [](R13 /\ RQB)
<1>1. TSpec => [](R13)  BY FactHC DEF R13
<1>2. TInit => RQB  BY RQInit
<1>3. R13 /\ RQB /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> => RQB'
  <2> SUFFICES ASSUME R13, RQB, [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> PROVE RQB'  OBVIOUS
  <2>1. CASE TNext  BY <2>1, RQStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
    <3>1. UNCHANGED <<messages, state, currentTerm, log, votesGranted, elections, stageEntries, hb, hc, hm, hv, htl>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF RQB, RQ1, RQ2, GM, HVB, HV8, HV0, HV7, PastStageEntries
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF TSpec

=============================================================================
