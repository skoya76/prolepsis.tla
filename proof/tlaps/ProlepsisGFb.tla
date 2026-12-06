------------------------------ MODULE ProlepsisGFb ------------------------------
(***************************************************************************)
(* GFA3, GFA4: a candidate election has its base-log record and voter-table *)
(* record, elog = Canonicalize(log, Z), and every counted voter reported    *)
(* its past stage entries into the table.                                   *)
(***************************************************************************)
EXTENDS ProlepsisGF

HRVRC(i, j, m) == m.mtype = RequestVoteResponse /\ m.mdest = i /\ m.msource = j /\ HandleRequestVoteResponse(i, j, m)

HRLRC(i, j, m) == m.mtype = RequestLeadershipResponse /\ m.mdest = i /\ m.msource = j /\ HandleRequestLeadershipResponse(i, j, m)

CVCls ==
  \/ candidateVars' = candidateVars
  \/ \E i \in Server : Restart(i)
  \/ \E i \in Server : Timeout(i)
  \/ \E i, j \in Server : \E m \in DOMAIN messages : HRVRC(i, j, m)
  \/ \E i, j \in Server : \E m \in DOMAIN messages : HRLRC(i, j, m)

THEOREM CVClsThm == TypeOK /\ IT /\ PNext => CVCls
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE CVCls  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2 DEF CVCls
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3 DEF CVCls
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, candidateVars, CVCls
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, candidateVars, CVCls
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF StartLeadership, candidateVars, CVCls
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF StartLeadership, candidateVars, CVCls
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2> QED BY <2>1 DEF ClientRequest, candidateVars, CVCls
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, candidateVars, CVCls
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, candidateVars, CVCls
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, candidateVars, CVCls
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, candidateVars, CVCls
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, candidateVars, CVCls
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF UpdateTerm
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF HandleRequestVoteRequest, candidateVars
  <2>6. m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m) => (\E i, j \in Server : \E mm \in DOMAIN messages : HRVRC(i, j, mm))
    <3> SUFFICES ASSUME m.mtype = RequestVoteResponse, HandleRequestVoteResponse(m.mdest, m.msource, m) PROVE \E i, j \in Server : \E mm \in DOMAIN messages : HRVRC(i, j, mm)  OBVIOUS
    <3> USE <2>1, <2>2
    <3> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
    <3> QED BY DEF HRVRC
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF DropStaleResponse, candidateVars
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF HandleRequestLeadershipRequest, candidateVars
  <2>9. m.mtype = RequestLeadershipResponse /\ HandleRequestLeadershipResponse(m.mdest, m.msource, m) => (\E i, j \in Server : \E mm \in DOMAIN messages : HRLRC(i, j, mm))
    <3> SUFFICES ASSUME m.mtype = RequestLeadershipResponse, HandleRequestLeadershipResponse(m.mdest, m.msource, m) PROVE \E i, j \in Server : \E mm \in DOMAIN messages : HRLRC(i, j, mm)  OBVIOUS
    <3> USE <2>1, <2>2
    <3> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
    <3> QED BY DEF HRLRC
  <2>10. HandleAppendEntriesRequest(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF HandleAppendEntriesRequest, candidateVars
  <2>11. HandleAppendEntriesResponse(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF HandleAppendEntriesResponse, candidateVars
  <2>12. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF HandleAppendStageEntriesRequest, candidateVars
  <2>13. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => candidateVars' = candidateVars  BY DEF HandleAppendStageEntriesResponse, candidateVars
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13 DEF CVCls
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

LEMMA CZEq ==
  ASSUME NEW i \in Server
  PROVE  CanonicalizableStageEntries(i) = ZOfVS(voterStageEntries[i])
BY DEF CanonicalizableStageEntries, ZOfVS, StageEntryHolders

LEMMA NewElecCls ==
  ASSUME TypeOK, IT, PNext, NEW e \in elections', e \notin elections
  PROVE  \E i \in Server : \E xlog :
           /\ StartLeadership(i, xlog) /\ state[i] \in {Candidate, Proleptor}
           /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
           /\ (state[i] = Candidate =>
                 /\ xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
                 /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i)))
<1>1. elections' = elections \/ \E i \in Server : BecomeLeader(i)  BY StartCase
<1>2. PICK i \in Server : BecomeLeader(i)  BY <1>1
<1>3. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : xlog = Canonicalize(log[i], CanonicalizableStageEntries(i)) /\ StartLeadership(i, xlog)
    /\ state[i] = Candidate /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))
    BY <1>3 DEF BecomeLeaderFromCandidate
  <2>2. elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}  BY <2>1 DEF StartLeadership
  <2> QED BY <2>1, <2>2, StateAssm
<1>4. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog) /\ state[i] = Proleptor  BY <1>4 DEF BecomeLeaderFromProleptor
  <2>2. elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}  BY <2>1 DEF StartLeadership
  <2> QED BY <2>1, <2>2, StateAssm
<1> QED BY <1>2, <1>3, <1>4 DEF BecomeLeader

HZE == \A z \in hz : \E e \in elections : e.eleader = z[1] /\ e.eterm = z[2]
MS == \A m \in DOMAIN messages : (m.mtype = RequestVoteResponse /\ m.mvoteGranted) =>
         /\ m.mstageEntries = PastStageEntries(m.msource, m.mterm)
         /\ m.mterm <= currentTerm[m.msource]
AX == \A c \in Server : state[c] = Candidate => \A j \in votesGranted[c] :
         PastStageEntries(j, currentTerm[c]) \subseteq voterStageEntries[c][j]
GFB == HZE /\ MS /\ AX /\ GFA3 /\ GFA4 /\ GFA5

THEOREM GFbInit == UInit => GFB
<1> SUFFICES ASSUME UInit PROVE GFB  OBVIOUS
<1>1. elections = {} /\ hz = {} /\ DOMAIN messages = {}  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars
<1>2. state = [i \in Server |-> Follower]  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitServerVars
<1> QED BY <1>1, <1>2, StateAssm DEF GFB, HZE, MS, AX, GFA3, GFA4, GFA5

LEMMA HCOld ==
  ASSUME R13, TNext, NEW e \in elections, NEW a \in hc', a[1] = e.eleader, a[2] = e.eterm
  PROVE  a \in hc
<1>P. PNext  BY DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT /\ LInv  BY DEF R13, R12, R11, R10, R9, B7
<1> SUFFICES ASSUME a \notin hc PROVE FALSE  OBVIOUS
<1>1. PICK k \in NewCand : a = <<k, currentTerm'[k], log'[k]>>  BY DEF TNext
<1>2. \A kk \in Server : state'[kk] = Candidate =>
          \/ state[kk] = Candidate /\ currentTerm'[kk] = currentTerm[kk] /\ log'[kk] = log[kk]
          \/ currentTerm'[kk] = currentTerm[kk] + 1 /\ log'[kk] = log[kk]
  BY <1>P, <1>0, CandStep
<1>3. k \in Server /\ state'[k] = Candidate /\ (state[k] # Candidate \/ currentTerm'[k] # currentTerm[k])  BY <1>1 DEF NewCand
<1>4. currentTerm'[k] = currentTerm[k] + 1  BY <1>2, <1>3
<1>5a. e.eterm <= currentTerm[e.eleader]  BY <1>0 DEF LInv, LInv2
<1>5b. currentTerm[k] \in Nat  BY <1>0, <1>3 DEF TypeOK
<1>5. e.eterm <= currentTerm[e.eleader] /\ currentTerm[k] \in Nat  BY <1>5a, <1>5b
<1>6. k = e.eleader /\ currentTerm'[k] = e.eterm  BY <1>1
<1> QED BY <1>4, <1>5, <1>6, SMT

LEMMA NewElecCand ==
  ASSUME R13, TNext, NEW e \in elections', e \notin elections, NEW a0 \in hc', a0[1] = e.eleader, a0[2] = e.eterm
  PROVE  \E i \in Server : \E xlog :
           /\ StartLeadership(i, xlog) /\ state[i] = Candidate
           /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
           /\ xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
           /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))
<1>P. PNext  BY DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ IT /\ HC5 /\ H2  BY DEF R13, R12, R11, R10, R9, B7, HB, HCB
<1>1. PICK i \in Server : \E xlog :
           /\ StartLeadership(i, xlog) /\ state[i] \in {Candidate, Proleptor}
           /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
           /\ (state[i] = Candidate =>
                 /\ xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
                 /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i)))
  BY <1>P, <1>0, NewElecCls
<1>2. PICK xlog : StartLeadership(i, xlog) /\ state[i] \in {Candidate, Proleptor}
           /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
           /\ (state[i] = Candidate =>
                 /\ xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
                 /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i)))  BY <1>1
<1>3. state[i] = Candidate
  <2> SUFFICES ASSUME state[i] = Proleptor PROVE FALSE  BY <1>2, StateAssm
  <2>1. state' = [state EXCEPT ![i] = Leader] /\ DOMAIN state = Server  BY <1>2, <1>0 DEF StartLeadership, TypeOK
  <2>2. e.eleader = i /\ e.eterm = currentTerm[i]  BY <1>2
  <2>3. <<i, currentTerm[i], log[i]>> \in hb  BY <1>0 DEF H2
  <2>4. CASE a0 \in hc  BY <2>4, <2>2, <2>3, <1>0 DEF HC5
  <2>5. CASE a0 \notin hc
    <3>1. PICK k \in NewCand : a0 = <<k, currentTerm'[k], log'[k]>>  BY <2>5 DEF TNext
    <3>2. k = i /\ state'[k] = Candidate  BY <3>1, <2>2 DEF NewCand
    <3> QED BY <3>2, <2>1, StateAssm
  <2> QED BY <2>4, <2>5
<1> QED BY <1>2, <1>3

THEOREM GFbStep ==
  ASSUME R16, GFB, UNext
  PROVE  GFB'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>R. R13  BY DEF R16, R15, R14
<1>0. TypeOK /\ Inv /\ IT /\ LInv  BY <1>R DEF R13, R12, R11, R10, R9, B7
<1>0a. TypeOK' /\ Inv'  BY <1>P, <1>0, StepInv
<1>1. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ currentTerm[k] <= currentTerm'[k]
  BY <1>P, <1>0, TermMono
<1>2. \A z : z \in hz' <=> (z \in hz \/ \E c \in NewZ : z = <<c, currentTerm[c], voterStageEntries[c]>>)  BY <1>T DEF TNext
<1>3. hc \subseteq hc' /\ hz \subseteq hz' /\ elections \subseteq elections' /\ hb \subseteq hb'
  BY <1>T, <1>P, <1>0, ElecMono DEF TNext, SNext, RNext, QNext
<1>4. HC1 /\ HC5 /\ H2  BY <1>R DEF R13, R12, R11, R10, R9, HB, HCB
<1>5. \A j \in Server : \A v \in Nat : v <= currentTerm[j] => PastStageEntries(j, v)' = PastStageEntries(j, v)
  BY <1>P, <1>R, PastStable
<1>6. StepL  BY <1>P, <1>0, LeaderAppendOnlyStep
<1>7. \A c \in NewZ : c \in Server /\ state[c] = Candidate /\ state'[c] = Leader  BY DEF NewZ
<1>8. HZE'
  <2> SUFFICES ASSUME NEW z \in hz' PROVE \E e \in elections' : e.eleader = z[1] /\ e.eterm = z[2]  BY DEF HZE
  <2>1. CASE z \in hz
    <3>1. PICK e \in elections : e.eleader = z[1] /\ e.eterm = z[2]  BY <2>1 DEF GFB, HZE
    <3> QED BY <3>1, <1>3
  <2>2. CASE z \notin hz
    <3>1. PICK c \in NewZ : z = <<c, currentTerm[c], voterStageEntries[c]>>  BY <2>2, <1>2
    <3>2. c \in Server /\ state[c] = Candidate /\ state'[c] = Leader  BY <3>1, <1>7
    <3>3. \/ state[c] = Leader
          \/ /\ state[c] \in {Candidate, Proleptor} /\ currentTerm'[c] = currentTerm[c]
             /\ \E e \in elections' : e.eleader = c /\ e.eterm = currentTerm[c] /\ e.elog = log'[c]
      BY <1>6, <3>2 DEF StepL
    <3> QED BY <3>1, <3>2, <3>3, StateAssm
  <2> QED BY <2>1, <2>2
<1>9. MS'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = RequestVoteResponse, m.mvoteGranted
               PROVE  m.mstageEntries = PastStageEntries(m.msource, m.mterm)'  /\ m.mterm <= currentTerm'[m.msource]
    BY DEF MS
  <2>1. CASE m \in DOMAIN messages
    <3>1. m.mstageEntries = PastStageEntries(m.msource, m.mterm) /\ m.mterm <= currentTerm[m.msource]  BY <2>1 DEF GFB, MS
    <3>2. m.msource \in Server /\ m.mterm \in Nat  BY <2>1, <1>0 DEF TypeOK, MsgOK
    <3>3. PastStageEntries(m.msource, m.mterm)' = PastStageEntries(m.msource, m.mterm)  BY <3>1, <3>2, <1>5
    <3> QED BY <3>1, <3>3, <1>1, <3>2, SMT
  <2>2. CASE m \notin DOMAIN messages
    <3>1. NewSh  BY <1>P, <1>0, NewShThm
    <3>2. Sh(m)  BY <2>2, <3>1 DEF NewSh
    <3>3. PICK i \in Server : \E req \in DOMAIN messages :
            /\ m.msource = i /\ m.mterm = currentTerm[i] /\ req.mterm = currentTerm[i]
            /\ m.mstageEntries = PastStageEntries(i, req.mterm)
      BY <3>2, MsgDistinct DEF Sh
    <3>4. PICK req \in DOMAIN messages : m.msource = i /\ m.mterm = currentTerm[i] /\ req.mterm = currentTerm[i]
            /\ m.mstageEntries = PastStageEntries(i, req.mterm)  BY <3>3
    <3>5. currentTerm[i] \in Nat  BY <1>0 DEF TypeOK
    <3>5a. currentTerm[i] <= currentTerm[i]  BY <3>5, SMT
    <3>6a. PICK ms, mt : ms = m.msource /\ mt = m.mterm  OBVIOUS
    <3>6b. ms = i /\ mt = currentTerm[i] /\ ms \in Server /\ mt \in Nat /\ mt <= currentTerm[ms]  BY <3>4, <3>6a, <3>5, <3>5a
    <3>6. PastStageEntries(ms, mt)' = PastStageEntries(ms, mt)  BY <3>6b, <1>P, <1>R, PastStable
    <3>6c. m.mstageEntries = PastStageEntries(ms, mt)  BY <3>4, <3>6a, <3>6b
    <3>7. m.mstageEntries = PastStageEntries(m.msource, m.mterm)'  BY <3>6, <3>6a, <3>6c
    <3>8. m.mterm <= currentTerm'[m.msource]  BY <3>4, <1>1, <3>5, SMT
    <3> QED BY <3>7, <3>8
  <2> QED BY <2>1, <2>2
<1>10. AX'
  <2> SUFFICES ASSUME NEW c \in Server, state'[c] = Candidate, NEW j \in votesGranted'[c]
               PROVE  PastStageEntries(j, currentTerm[c])' \subseteq voterStageEntries'[c][j]
    BY DEF AX
  <2>0. DOMAIN voterStageEntries = Server /\ (\A i \in Server : DOMAIN voterStageEntries[i] = Server)
        /\ DOMAIN votesGranted = Server /\ votesGranted \in [Server -> SUBSET Server] /\ j \in Server
    BY <1>0, <1>0a DEF IT, ITb, I0, TypeOK
  <2>1. \/ state[c] = Candidate /\ currentTerm'[c] = currentTerm[c] /\ log'[c] = log[c]
        \/ currentTerm'[c] = currentTerm[c] + 1 /\ log'[c] = log[c]
    BY <1>P, <1>0, CandStep
  <2>2. CASE currentTerm'[c] = currentTerm[c] + 1
    <3>1. currentTerm[c] \in Nat /\ DOMAIN currentTerm = Server /\ DOMAIN state = Server  BY <1>0 DEF TypeOK
    <3>2. currentTerm'[c] # currentTerm[c]  BY <2>2, <3>1, SMT
    <3>4. currentTerm' # currentTerm  BY <3>2
    <3>6. (\E i, jj \in Server : \E m \in DOMAIN messages : UpdateTerm(i, jj, m)) => FALSE
      <4> SUFFICES ASSUME NEW i \in Server, NEW jj \in Server, NEW m \in DOMAIN messages, UpdateTerm(i, jj, m) PROVE FALSE  OBVIOUS
      <4>2. currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]  BY DEF UpdateTerm
      <4>2a. state' = [state EXCEPT ![i] = Follower]  BY DEF UpdateTerm
      <4>3. i = c
        <5> SUFFICES ASSUME i # c PROVE FALSE  OBVIOUS
        <5>1. currentTerm'[c] = currentTerm[c]  BY <4>2, <3>1
        <5> QED BY <5>1, <3>2
      <4>3a. state'[i] = Follower  BY <4>2a, <3>1
      <4>4. state'[c] = Follower  BY <4>3a, <4>3
      <4> QED BY <4>4, StateAssm
    <3>6a. currentTerm' = currentTerm \/ (\E i \in Server : Timeout(i)) \/ (\E i, jj \in Server : \E m \in DOMAIN messages : UpdateTerm(i, jj, m))
      BY <1>P, <1>0, TermCls
    <3>7. \E i \in Server : Timeout(i)  BY <3>6a, <3>4, <3>6
    <3>8. PICK i \in Server : Timeout(i)  BY <3>7
    <3>9. currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]  BY <3>8 DEF Timeout
    <3>10. votesGranted' = [votesGranted EXCEPT ![i] = {}]  BY <3>8 DEF Timeout
    <3>11. i = c
      <4> SUFFICES ASSUME i # c PROVE FALSE  OBVIOUS
      <4>1. currentTerm'[c] = currentTerm[c]  BY <3>9, <3>1
      <4> QED BY <4>1, <3>2
    <3>12. votesGranted'[c] = {}  BY <3>10, <3>11, <2>0
    <3> QED BY <3>12
  <2>3. CASE state[c] = Candidate /\ currentTerm'[c] = currentTerm[c]
    <3>0. \A jj \in votesGranted[c] : currentTerm[c] <= currentTerm[jj] /\ jj \in Server
      <4> SUFFICES ASSUME NEW jj \in votesGranted[c] PROVE currentTerm[c] <= currentTerm[jj] /\ jj \in Server  OBVIOUS
      <4>1. <<jj, currentTerm[c], c>> \in vh  BY <2>3, <1>0, StateAssm DEF Inv
      <4> QED BY <4>1, <1>0 DEF Inv, TypeOK
    <3>1. currentTerm[c] \in Nat  BY <1>0 DEF TypeOK
    <3>KS. (j \in votesGranted[c] /\ voterStageEntries[c][j] \subseteq voterStageEntries'[c][j]) =>
           PastStageEntries(j, currentTerm[c])' \subseteq voterStageEntries'[c][j]
      <4> SUFFICES ASSUME j \in votesGranted[c], voterStageEntries[c][j] \subseteq voterStageEntries'[c][j]
                   PROVE  PastStageEntries(j, currentTerm[c])' \subseteq voterStageEntries'[c][j]  OBVIOUS
      <4>0. PICK vv, w : vv = currentTerm[c] /\ w = currentTerm'[c]  OBVIOUS
      <4>0a. w = vv  BY <4>0, <2>3
      <4>1. PastStageEntries(j, vv) \subseteq voterStageEntries[c][j]  BY <2>3, <4>0 DEF GFB, AX
      <4>2. PastStageEntries(j, vv)' = PastStageEntries(j, vv)
        BY <3>0, <3>1, <4>0, <1>P, <1>R, PastStable
      <4>3. PastStageEntries(j, currentTerm[c])' = PastStageEntries(j, w)'  BY <4>0
      <4>4. PastStageEntries(j, w)' = PastStageEntries(j, vv)'  BY <4>0a
      <4> QED BY <4>1, <4>2, <4>3, <4>4
    <3>2. \/ candidateVars' = candidateVars
          \/ \E i \in Server : Restart(i)
          \/ \E i \in Server : Timeout(i)
          \/ \E i, jj \in Server : \E m \in DOMAIN messages : HRVRC(i, jj, m)
          \/ \E i, jj \in Server : \E m \in DOMAIN messages : HRLRC(i, jj, m)
      BY <1>P, <1>0, CVClsThm DEF CVCls
    <3>3. CASE candidateVars' = candidateVars
      <4>1. votesGranted' = votesGranted /\ voterStageEntries' = voterStageEntries  BY <3>3 DEF candidateVars
      <4> QED BY <4>1, <3>KS, <2>0, <2>3 DEF GFB
    <3>4. CASE \E i \in Server : Restart(i)
      <4>1. PICK i \in Server : Restart(i)  BY <3>4
      <4>2. votesGranted' = [votesGranted EXCEPT ![i] = {}] /\ voterStageEntries' = [voterStageEntries EXCEPT ![i] = [jj \in Server |-> {}]]
            /\ state' = [state EXCEPT ![i] = Follower]
        BY <4>1 DEF Restart
      <4>3. i # c  BY <4>2, StateAssm, <1>0 DEF TypeOK
      <4> QED BY <4>2, <4>3, <3>KS, <2>0, <2>3
    <3>5. CASE \E i \in Server : Timeout(i)
      <4>1. PICK i \in Server : Timeout(i)  BY <3>5
      <4>2. votesGranted' = [votesGranted EXCEPT ![i] = {}] /\ voterStageEntries' = [voterStageEntries EXCEPT ![i] = [jj \in Server |-> {}]]
            /\ currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
        BY <4>1 DEF Timeout
      <4>3. i # c  BY <4>2, <2>3, <3>1, <1>0, SMT DEF TypeOK
      <4> QED BY <4>2, <4>3, <3>KS, <2>0, <2>3
    <3>6. CASE \E i, jj \in Server : \E m \in DOMAIN messages : HRLRC(i, jj, m)
      <4>1. PICK i \in Server, jj \in Server, m \in DOMAIN messages : HRLRC(i, jj, m)  BY <3>6
      <4>2. voterStageEntries' = voterStageEntries /\ m.mterm = currentTerm[i]
            /\ (votesGranted' = [votesGranted EXCEPT ![i] = votesGranted[i] \cup {jj}] \/ votesGranted' = votesGranted)
            /\ (m.mvoteGranted \/ votesGranted' = votesGranted)
        BY <4>1 DEF HRLRC, HandleRequestLeadershipResponse
      <4>3. CASE i = c /\ m.mvoteGranted
        <5>1. m \in hm /\ IsGrant(m)  BY <4>1, <4>3 DEF HRLRC, IsGrant, R16, R15, R14, R13, R12, GA, G1a
        <5>2. \E a \in hb : a[1] = m.mdest /\ a[2] = m.mterm  BY <5>1, <4>1 DEF R16, R15, R14, RQB, GM, HRLRC, IsGrant
        <5>3. <<c, currentTerm[c], log[c]>> \in hc  BY <2>3, <1>4 DEF HC1
        <5> QED BY <5>2, <5>3, <4>1, <4>2, <4>3, <1>4 DEF HC5, HRLRC
      <4>4. CASE ~(i = c /\ m.mvoteGranted)
        <5>1. votesGranted'[c] = votesGranted[c]
          BY <4>2, <4>4, <2>0, <4>1 DEF HRLRC
        <5> QED BY <4>2, <5>1, <3>KS, <2>0, <2>3
      <4> QED BY <4>3, <4>4
    <3>7. CASE \E i, jj \in Server : \E m \in DOMAIN messages : HRVRC(i, jj, m)
      <4>1. PICK i \in Server, jj \in Server, m \in DOMAIN messages : HRVRC(i, jj, m)  BY <3>7
      <4>2. m.mterm = currentTerm[i] /\ m.msource = jj /\ m.mtype = RequestVoteResponse
            /\ voterStageEntries' = [voterStageEntries EXCEPT ![i][jj] = voterStageEntries[i][jj] \cup m.mstageEntries]
            /\ (m.mvoteGranted => votesGranted' = [votesGranted EXCEPT ![i] = votesGranted[i] \cup {jj}])
            /\ (~m.mvoteGranted => votesGranted' = votesGranted)
        BY <4>1 DEF HRVRC, HandleRequestVoteResponse
      <4>3. CASE i # c
        <5>1. votesGranted'[c] = votesGranted[c] /\ voterStageEntries'[c] = voterStageEntries[c]
          BY <4>2, <4>3, <2>0
        <5> QED BY <5>1, <3>KS, <2>0, <2>3
      <4>4. CASE i = c
        <5>1. \A jj2 \in Server : voterStageEntries[c][jj2] \subseteq voterStageEntries'[c][jj2]
          BY <4>2, <4>4, <2>0
        <5>2. CASE j \in votesGranted[c]  BY <5>1, <5>2, <3>KS, <2>0
        <5>3. CASE j \notin votesGranted[c]
          <6>1. m.mvoteGranted /\ j = jj
            BY <5>3, <4>2, <4>4, <2>0
          <6>2. m.mstageEntries = PastStageEntries(m.msource, m.mterm) /\ m.mterm <= currentTerm[m.msource]
            BY <6>1, <4>2, <4>1 DEF GFB, MS
          <6>3. m.msource \in Server /\ m.mterm \in Nat  BY <4>1, <1>0 DEF TypeOK, MsgOK
          <6>4. PICK ms, mt, vv, w : ms = m.msource /\ mt = m.mterm /\ vv = currentTerm[c] /\ w = currentTerm'[c]  OBVIOUS
          <6>4a. ms = j /\ mt = vv /\ w = vv  BY <6>4, <4>2, <4>4, <6>1, <2>3
          <6>4b. ms \in Server /\ mt \in Nat /\ mt <= currentTerm[ms]  BY <6>2, <6>3, <6>4
          <6>4c. PastStageEntries(ms, mt)' = PastStageEntries(ms, mt)  BY <6>4b, <1>P, <1>R, PastStable
          <6>4d. m.mstageEntries = PastStageEntries(ms, mt)  BY <6>2, <6>4
          <6>5. voterStageEntries'[c][j] = voterStageEntries[c][j] \cup m.mstageEntries  BY <4>2, <4>4, <6>1, <2>0
          <6>7. PastStageEntries(j, currentTerm[c])' = PastStageEntries(j, w)'  BY <6>4
          <6>8. PastStageEntries(j, w)' = PastStageEntries(ms, mt)'  BY <6>4a
          <6> QED BY <6>4c, <6>4d, <6>5, <6>7, <6>8
        <5> QED BY <5>2, <5>3
      <4> QED BY <4>3, <4>4
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>6, <3>7
  <2> QED BY <2>1, <2>2, <2>3
<1>B. B7  BY <1>R DEF R13, R12, R11, R10, R9
<1>11. \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]  BY <1>P, <1>B, StageMonoStep
<1>12. GFA5'
  <2> SUFFICES ASSUME NEW z \in hz'
               PROVE  /\ z[1] \in Server /\ z[2] \in Nat /\ DOMAIN z[3] = Server
                      /\ \A j \in Server : \A s \in z[3][j] : s \in stageEntries'[j] /\ s.term < z[2]
                      /\ \A j \in Server : \A s \in z[3][j] : \A n \in 1..s.seq :
                            \E s2 \in z[3][j] : s2.term = s.term /\ s2.seq = n
    BY DEF GFA5
  <2>1. CASE z \in hz
    <3>1. z[1] \in Server /\ z[2] \in Nat /\ DOMAIN z[3] = Server
          /\ (\A j \in Server : \A s \in z[3][j] : s \in stageEntries[j] /\ s.term < z[2])
          /\ (\A j \in Server : \A s \in z[3][j] : \A n \in 1..s.seq : \E s2 \in z[3][j] : s2.term = s.term /\ s2.seq = n)
      BY <2>1 DEF GFB, GFA5
    <3> QED BY <3>1, <1>11
  <2>2. CASE z \notin hz
    <3>1. PICK c \in NewZ : z = <<c, currentTerm[c], voterStageEntries[c]>>  BY <2>2, <1>2
    <3>2. c \in Server  BY <3>1, <1>7
    <3>3. DOMAIN voterStageEntries = Server /\ DOMAIN voterStageEntries[c] = Server /\ currentTerm[c] \in Nat
      BY <3>2, <1>0 DEF IT, ITb, I0, TypeOK
    <3>4a. X1e  BY <1>R DEF R13, R12, R11, R10, X1
    <3>4. \A j \in Server : \A s \in voterStageEntries[c][j] : s \in stageEntries[j]
      BY <3>4a, <3>2 DEF X1e
    <3>5. \A j \in Server : \A s \in voterStageEntries[c][j] : s.term < currentTerm[c]
      BY <3>2, <1>R DEF R13, R12, R11, R10, R9, B7, JB, JB3
    <3>6. \A j \in Server : \A s \in voterStageEntries[c][j] : \A n \in 1..s.seq :
            \E s2 \in voterStageEntries[c][j] : s2.term = s.term /\ s2.seq = n
      BY <3>2, <1>R DEF R13, R12, R11, R10, R9, CB, C1
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <3>6, <1>11
  <2> QED BY <2>1, <2>2
<1>13. GFA3'
  <2> SUFFICES ASSUME NEW e \in elections', NEW a0 \in hc', a0[1] = e.eleader, a0[2] = e.eterm
               PROVE  \E a \in hc' : \E z \in hz' :
                        /\ a[1] = e.eleader /\ a[2] = e.eterm /\ z[1] = e.eleader /\ z[2] = e.eterm
                        /\ IsLogReadyForLeadership(a[3], ZOfVS(z[3]))
                        /\ e.elog = Canonicalize(a[3], ZOfVS(z[3]))
    BY DEF GFA3
  <2>1. CASE e \in elections
    <3>1. a0 \in hc  BY <2>1, <1>T, <1>R, HCOld
    <3>2. \E a \in hc : \E z \in hz :
             /\ a[1] = e.eleader /\ a[2] = e.eterm /\ z[1] = e.eleader /\ z[2] = e.eterm
             /\ IsLogReadyForLeadership(a[3], ZOfVS(z[3]))
             /\ e.elog = Canonicalize(a[3], ZOfVS(z[3]))
      BY <2>1, <3>1 DEF GFB, GFA3
    <3>3. PICK a \in hc : \E z \in hz :
             /\ a[1] = e.eleader /\ a[2] = e.eterm /\ z[1] = e.eleader /\ z[2] = e.eterm
             /\ IsLogReadyForLeadership(a[3], ZOfVS(z[3]))
             /\ e.elog = Canonicalize(a[3], ZOfVS(z[3]))  BY <3>2
    <3>4. PICK z \in hz :
             /\ a[1] = e.eleader /\ a[2] = e.eterm /\ z[1] = e.eleader /\ z[2] = e.eterm
             /\ IsLogReadyForLeadership(a[3], ZOfVS(z[3]))
             /\ e.elog = Canonicalize(a[3], ZOfVS(z[3]))  BY <3>3
    <3> QED BY <3>3, <3>4, <1>3
  <2>2. CASE e \notin elections
    <3>1. PICK i \in Server : \E xlog :
             /\ StartLeadership(i, xlog) /\ state[i] = Candidate
             /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                     evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
             /\ xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
             /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))
      BY <2>2, <1>T, <1>R, NewElecCand
    <3>2. PICK xlog :
             /\ StartLeadership(i, xlog) /\ state[i] = Candidate
             /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                     evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
             /\ xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
             /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))  BY <3>1
    <3>3. state'[i] = Leader /\ DOMAIN state = Server  BY <3>2, <1>0 DEF StartLeadership, TypeOK
    <3>4. i \in NewZ  BY <3>2, <3>3 DEF NewZ
    <3>5. <<i, currentTerm[i], log[i]>> \in hc  BY <3>2, <1>4 DEF HC1
    <3>6. <<i, currentTerm[i], voterStageEntries[i]>> \in hz'  BY <3>4, <1>2
    <3>7. CanonicalizableStageEntries(i) = ZOfVS(voterStageEntries[i])  BY <3>1, CZEq
    <3>8. e.eleader = i /\ e.eterm = currentTerm[i] /\ e.elog = xlog  BY <3>2
    <3>9. <<i, currentTerm[i], log[i]>> \in hc'  BY <3>5, <1>3
    <3>10. IsLogReadyForLeadership(log[i], ZOfVS(voterStageEntries[i])) /\ e.elog = Canonicalize(log[i], ZOfVS(voterStageEntries[i]))
      BY <3>2, <3>7, <3>8
    <3> QED BY <3>6, <3>9, <3>10, <3>8
  <2> QED BY <2>1, <2>2
<1>14. GFA4'
  <2> SUFFICES ASSUME NEW e \in elections', NEW a0 \in hc', a0[1] = e.eleader, a0[2] = e.eterm,
                      NEW z \in hz', z[1] = e.eleader, z[2] = e.eterm, NEW j \in e.evotes
               PROVE  PastStageEntries(j, e.eterm)' \subseteq z[3][j]
    BY DEF GFA4
  <2>1. CASE e \in elections
    <3>1. a0 \in hc  BY <2>1, <1>T, <1>R, HCOld
    <3>2. e.eterm \in Nat /\ j \in Server /\ e.eterm <= currentTerm[j]
      <4>1. <<j, e.eterm, e.eleader>> \in vh  BY <2>1, <1>0 DEF Inv
      <4> QED BY <4>1, <1>0 DEF Inv, TypeOK, IT, ITb, I7
    <3>3. z \in hz
      <4> SUFFICES ASSUME z \notin hz PROVE FALSE  OBVIOUS
      <4>1. PICK c \in NewZ : z = <<c, currentTerm[c], voterStageEntries[c]>>  BY <1>2
      <4>2. c = e.eleader /\ currentTerm[c] = e.eterm /\ state[c] = Candidate  BY <4>1, <1>7
      <4>3. e.eterm <= currentTerm[e.eleader] /\ (state[e.eleader] \in {Candidate, Proleptor} => e.eterm < currentTerm[e.eleader])
        BY <2>1, <1>0 DEF LInv, LInv2
      <4>4. currentTerm[c] \in Nat  BY <4>1, <1>7, <1>0 DEF TypeOK
      <4> QED BY <4>2, <4>3, <4>4, SMT
    <3>4. PastStageEntries(j, e.eterm) \subseteq z[3][j]  BY <2>1, <3>1, <3>3 DEF GFB, GFA4
    <3>5. PastStageEntries(j, e.eterm)' = PastStageEntries(j, e.eterm)  BY <3>2, <1>P, <1>R, PastStable
    <3> QED BY <3>4, <3>5
  <2>2. CASE e \notin elections
    <3>1. PICK i \in Server : \E xlog :
             /\ StartLeadership(i, xlog) /\ state[i] = Candidate
             /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                     evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
             /\ xlog = Canonicalize(log[i], CanonicalizableStageEntries(i))
             /\ IsLogReadyForLeadership(log[i], CanonicalizableStageEntries(i))
      BY <2>2, <1>T, <1>R, NewElecCand
    <3>2. PICK xlog : StartLeadership(i, xlog) /\ state[i] = Candidate
             /\ e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                     evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]  BY <3>1
    <3>3. state'[i] = Leader /\ DOMAIN state = Server  BY <3>2, <1>0 DEF StartLeadership, TypeOK
    <3>4. i \in NewZ  BY <3>2, <3>3 DEF NewZ
    <3>5. e.eleader = i /\ e.eterm = currentTerm[i] /\ e.evotes = votesGranted[i]  BY <3>2
    <3>6a. z \notin hz
      <4> SUFFICES ASSUME z \in hz PROVE FALSE  OBVIOUS
      <4>1. PICK e0 \in elections : e0.eleader = z[1] /\ e0.eterm = z[2]  BY DEF GFB, HZE
      <4>2. e0.eterm < currentTerm[e0.eleader]  BY <1>0, <3>2, <3>5, <4>1 DEF LInv, LInv2
      <4>3. e0.eleader = i /\ e0.eterm = currentTerm[i]  BY <4>1, <3>5
      <4>4. currentTerm[i] \in Nat  BY <1>0 DEF TypeOK
      <4> QED BY <4>2, <4>3, <4>4, SMT
    <3>6b. PICK c \in NewZ : z = <<c, currentTerm[c], voterStageEntries[c]>>  BY <3>6a, <1>2
    <3>6. z = <<i, currentTerm[i], voterStageEntries[i]>>  BY <3>6b, <3>5
    <3>7. j \in votesGranted[i] /\ state[i] = Candidate  BY <3>2, <3>5
    <3>11. PICK vv : vv = currentTerm[i]  OBVIOUS
    <3>8. PastStageEntries(j, vv) \subseteq voterStageEntries[i][j]  BY <3>7, <3>2, <3>11 DEF GFB, AX
    <3>9. vv \in Nat /\ j \in Server /\ vv <= currentTerm[j]
      <4>1. <<j, currentTerm[i], i>> \in vh  BY <3>7, <1>0, StateAssm DEF Inv
      <4> QED BY <4>1, <1>0, <3>11 DEF Inv, TypeOK
    <3>10. PastStageEntries(j, vv)' = PastStageEntries(j, vv)  BY <3>9, <1>P, <1>R, PastStable
    <3>12. PastStageEntries(j, e.eterm)' = PastStageEntries(j, vv)'  BY <3>5, <3>11
    <3> QED BY <3>5, <3>6, <3>8, <3>10, <3>12
  <2> QED BY <2>1, <2>2
<1> QED BY <1>8, <1>9, <1>10, <1>12, <1>13, <1>14 DEF GFB

THEOREM FactGFb == USpec => [](R16 /\ GFA3 /\ GFA4 /\ GFA5)
<1>1. USpec => [](R16)  BY FactHK DEF R16
<1>2. UInit => GFB  BY GFbInit
<1>3. R16 /\ GFB /\ [UNext]_UVars => GFB'
  <2> SUFFICES ASSUME R16, GFB, [UNext]_UVars PROVE GFB'  OBVIOUS
  <2>1. CASE UNext  BY <2>1, GFbStep
  <2>2. CASE UNCHANGED UVars
    <3>1. UNCHANGED <<hz, hc, elections, messages, state, currentTerm, votesGranted, voterStageEntries, stageEntries, hm>>
      BY <2>2 DEF UVars, vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF GFB, HZE, MS, AX, GFA3, GFA4, GFA5, PastStageEntries
  <2> QED BY <2>1, <2>2
<1>4. USpec => [](GFB)  BY <1>1, <1>2, <1>3, PTL DEF USpec, UVars
<1> QED BY <1>1, <1>4, PTL DEF GFB

=============================================================================
