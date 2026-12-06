------------------------------ MODULE ProlepsisC3 ------------------------------
(***************************************************************************)
(* Commit part, step 3: the full ghost spec TSpec (hc: candidate base logs,*)
(* hv: vote grants with the voter's log, hacc: stage-entry acceptances with*)
(* the acceptor's log, hz: voter stage-entry sets at a candidate election) *)
(* and the invariants on hc and on RequestVote / RequestLeadership.        *)
(***************************************************************************)
EXTENDS ProlepsisC2

VARIABLES hc, hv, hacc, hz

NewCand == {k \in Server : state'[k] = Candidate /\ (state[k] # Candidate \/ currentTerm'[k] # currentTerm[k])}
NewGrants == {r \in DOMAIN messages' : r \notin DOMAIN messages /\ IsGrant(r)
                                        /\ \A e \in elections : e.eterm # r.mterm}
AllStageP == UNION {stageEntries'[k] : k \in Server}
NewAcc == {a \in Server \X AllStageP : a[2] \in stageEntries'[a[1]] /\ a[2] \notin stageEntries[a[1]]
                                         /\ ProleptorOf(a[2].term) # a[1]}
NewZ == {c \in Server : state[c] = Candidate /\ state'[c] = Leader}

TInit == SInit /\ hc = {} /\ hv = {} /\ hacc = {} /\ hz = {}
TNext == SNext
  /\ hc' = hc \cup {<<k, currentTerm'[k], log'[k]>> : k \in NewCand}
  /\ hv' = hv \cup {<<r, log[r.msource]>> : r \in NewGrants}
  /\ hacc' = hacc \cup {<<a[1], a[2], log[a[1]]>> : a \in NewAcc}
  /\ hz' = hz \cup {<<c, currentTerm[c], voterStageEntries[c]>> : c \in NewZ}
TSpec == TInit /\ [][TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>

THEOREM TImpliesS == TSpec => SSpec
<1>1. TInit => SInit  BY DEF TInit
<1>2. [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> => [SNext]_<<vars, vh, hb, hl, hm, htl>>  BY DEF TNext
<1> QED BY <1>1, <1>2, PTL DEF TSpec, SSpec

R12 == R11 /\ GA

HC1 == \A i \in Server : state[i] = Candidate => <<i, currentTerm[i], log[i]>> \in hc
HC2 == \A a \in hc : /\ a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3]) /\ a[2] <= currentTerm[a[1]]
                     /\ (\A k \in 1..Len(a[3]) : a[3][k].term < a[2]) /\ a[3] \in AL
HC3 == \A a, b \in hc : (a[1] = b[1] /\ a[2] = b[2]) => a = b
HC5 == \A a \in hc : \A b \in hb : ~(a[1] = b[1] /\ a[2] = b[2])
HCB == HC1 /\ HC2 /\ HC3 /\ HC5

THEOREM HCInit == TInit => HCB
<1> SUFFICES ASSUME TInit PROVE HCB  OBVIOUS
<1>1. hc = {} /\ state = [i \in Server |-> Follower]
  BY DEF TInit, SInit, RInit, QInit, PInit, Init, InitServerVars
<1> QED BY <1>1, StateAssm DEF HCB, HC1, HC2, HC3, HC5


THEOREM TermCls == TypeOK /\ IT /\ PNext => (currentTerm' = currentTerm \/ (\E i \in Server : Timeout(i)) \/ (\E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m)))
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE currentTerm' = currentTerm \/ (\E i \in Server : Timeout(i)) \/ (\E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m))  OBVIOUS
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
  <2> QED BY <2>1 DEF Restart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, serverVars
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, serverVars
<1>6. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>6
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF StartLeadership
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF StartLeadership
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2> QED BY <2>1 DEF ClientRequest, serverVars
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, serverVars
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, serverVars
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, serverVars
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, serverVars
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, serverVars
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => (\E i, j \in Server : \E mm \in DOMAIN messages : UpdateTerm(i, j, mm))
    <3> SUFFICES ASSUME UpdateTerm(m.mdest, m.msource, m) PROVE \E i, j \in Server : \E mm \in DOMAIN messages : UpdateTerm(i, j, mm)  OBVIOUS
    <3> USE <2>1, <2>2
    <3> WITNESS m.mdest \in Server, m.msource \in Server, m \in DOMAIN messages
    <3> QED OBVIOUS
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleRequestVoteRequest, serverVars
  <2>6. HandleRequestVoteResponse(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleRequestVoteResponse, serverVars
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF DropStaleResponse, serverVars
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleRequestLeadershipRequest, serverVars
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleRequestLeadershipResponse, serverVars
  <2>10. HandleAppendEntriesRequest(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleAppendEntriesRequest, serverVars
  <2>11. HandleAppendEntriesResponse(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleAppendEntriesResponse, serverVars
  <2>12. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleAppendStageEntriesRequest, serverVars
  <2>13. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => currentTerm' = currentTerm  BY DEF HandleAppendStageEntriesResponse, serverVars
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13



LEMMA CPLog ==
  ASSUME TypeOK, IT, PNext
  PROVE  \A k \in Server : state[k] \in {Candidate, Proleptor} /\ state'[k] \in {Candidate, Proleptor} => log'[k] = log[k]
<1>1. LCases  BY LCasesThm
<1> SUFFICES ASSUME NEW k \in Server, state[k] \in {Candidate, Proleptor}, state'[k] \in {Candidate, Proleptor}
             PROVE  log'[k] = log[k]  OBVIOUS
<1>2. DOMAIN log = Server  BY DEF IT, ITb, I0
<1>3. CASE LFr  BY <1>3 DEF LFr
<1>4. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>4
  <2>2. log' = log \/ \E lg : log' = [log EXCEPT ![i] = lg]  BY <2>1 DEF ClientRequest, logVars
  <2>3. state[i] = Leader \/ log' = log  BY <2>1, StateAssm DEF ClientRequest, logVars
  <2> QED BY <2>2, <2>3, <1>2, StateAssm
<1>5. CASE \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
  <2>0. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <1>5
  <2>1. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <2>0
  <2>2. state' = [state EXCEPT ![i] = Leader] /\ log' = [log EXCEPT ![i] = xlog]  BY <2>1 DEF StartLeadership
  <2>3. DOMAIN state = Server  BY DEF TypeOK
  <2> QED BY <2>2, <2>3, <1>2, StateAssm
<1> QED BY <1>1, <1>3, <1>4, <1>5 DEF LCases

LEMMA CandStep ==
  ASSUME TypeOK, Inv, IT, PNext
  PROVE  \A k \in Server : state'[k] = Candidate =>
           \/ state[k] = Candidate /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k]
           \/ currentTerm'[k] = currentTerm[k] + 1 /\ log'[k] = log[k]
<1>0. TypeOK'  BY StepInv
<1>1. TermCls  BY TermCls
<1>2. JSF  BY JSFacts
<1>3. \A p \in Server : currentTerm'[p] # currentTerm[p] => log'[p] = log[p]  BY CtLog
<1>4. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat  BY <1>0 DEF TypeOK
<1> SUFFICES ASSUME NEW k \in Server, state'[k] = Candidate
             PROVE  \/ state[k] = Candidate /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k]
                    \/ currentTerm'[k] = currentTerm[k] + 1 /\ log'[k] = log[k]
  OBVIOUS
<1>5. CASE currentTerm' = currentTerm
  <2>1. state[k] = Candidate  BY <1>5, <1>2, <1>4 DEF JSF
  <2>2. log'[k] = log[k]  BY <2>1, CPLog
  <2> QED BY <1>5, <2>1, <2>2
<1>6. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>6
  <2>2. UNCHANGED log  BY <2>1 DEF Timeout, logVars
  <2>3. CASE k = i
    <3>1. currentTerm'[k] = currentTerm[k] + 1  BY <2>1, <2>3 DEF Timeout, TypeOK
    <3> QED BY <3>1, <2>2
  <2>4. CASE k # i
    <3>1. state'[k] = state[k] /\ currentTerm'[k] = currentTerm[k]  BY <2>1, <2>4 DEF Timeout, TypeOK
    <3> QED BY <3>1, <2>2, <1>4 DEF TypeOK
  <2> QED BY <2>3, <2>4
<1>7. CASE \E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m)
  <2>1. PICK i, j \in Server, m \in DOMAIN messages : UpdateTerm(i, j, m)  BY <1>7
  <2>2. UNCHANGED log /\ state'[i] = Follower  BY <2>1 DEF UpdateTerm, logVars, TypeOK
  <2>3. k # i  BY <2>2, StateAssm
  <2>4. currentTerm'[k] = currentTerm[k] /\ state'[k] = state[k]  BY <2>1, <2>3 DEF UpdateTerm, TypeOK
  <2> QED BY <2>2, <2>4, <1>4
<1> QED BY <1>1, <1>5, <1>6, <1>7


THEOREM HCStep ==
  ASSUME R12, HCB, TNext
  PROVE  HCB'
<1>P. RNext /\ PNext  BY DEF TNext, SNext, RNext, QNext
<1>0. TypeOK' /\ Inv'  BY <1>P, StepInv DEF R12, R11, R10, R9, B7
<1>0a. IT'  BY <1>P, ITStep DEF R12, R11, R10, R9, B7
<1>0b. JB'  BY <1>P, JStep DEF R12, R11, R10, R9, B7
<1>0c. \A k \in Server : state'[k] = Candidate =>
         \/ state[k] = Candidate /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k]
         \/ currentTerm'[k] = currentTerm[k] + 1 /\ log'[k] = log[k]
  BY <1>P, CandStep DEF R12, R11, R10, R9, B7
<1>0d. \A a : a \in hc' <=> (a \in hc \/ \E k \in NewCand : a = <<k, currentTerm'[k], log'[k]>>)  BY DEF TNext
<1>0e. \A k \in NewCand : state'[k] = Candidate /\ currentTerm'[k] = currentTerm[k] + 1
  BY <1>0c DEF NewCand
<1>0f. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ currentTerm'[k] >= currentTerm[k]
  BY <1>P, GoodStep, <1>0 DEF Good, TypeOK, R12, R11, R10, R9, B7
<1>0h. \A a : a \in hb' <=> (a \in hb \/ \E k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>)  BY DEF TNext, SNext, RNext, QNext
<1>0g. hc \subseteq hc' /\ hb \subseteq hb' /\ AL \subseteq AL'  BY <1>0d, <1>0h, <1>P, ALMono
<1>0i. \A p \in Server : state'[p] = Proleptor =>
         \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
         \/ state[p] = Follower /\ currentTerm'[p] = currentTerm[p] + 1 /\ log'[p] = log[p]
  BY <1>P, PrStep DEF R12, R11, R10, R9, B7
<1>1. HC1'
  <2> SUFFICES ASSUME NEW k \in Server, state'[k] = Candidate PROVE <<k, currentTerm'[k], log'[k]>> \in hc'  BY DEF HC1
  <2>1. CASE state[k] = Candidate /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k]
    <3>1. <<k, currentTerm[k], log[k]>> \in hc  BY <2>1 DEF HCB, HC1
    <3> QED BY <3>1, <2>1, <1>0g
  <2>2. CASE currentTerm'[k] = currentTerm[k] + 1 /\ log'[k] = log[k]
    <3>1. k \in NewCand  BY <2>2, <1>0f DEF NewCand
    <3> QED BY <3>1, <1>0d
  <2> QED BY <2>1, <2>2, <1>0c
<1>2. HC2'
  <2> SUFFICES ASSUME NEW a \in hc'
               PROVE  /\ a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3]) /\ a[2] <= currentTerm'[a[1]]
                      /\ (\A k \in 1..Len(a[3]) : a[3][k].term < a[2]) /\ a[3] \in AL'
    BY DEF HC2
  <2>1. CASE a \in hc
    <3>1. a[1] \in Server  BY <2>1 DEF HCB, HC2
    <3> QED BY <2>1, <3>1, <1>0f, <1>0g DEF HCB, HC2
  <2>2. CASE a \notin hc
    <3>1. PICK k \in NewCand : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3>2. Typed(log'[k]) /\ log'[k] \in AL'  BY <3>1, <1>0a DEF NewCand, IT, ITb, I1, AL
    <3>3. \A n \in 1..Len(log'[k]) : log'[k][n].term < currentTerm'[k]  BY <3>1, <1>0b DEF NewCand, JB, JB1
    <3> QED BY <3>1, <3>2, <3>3, <1>0f DEF NewCand
  <2> QED BY <2>1, <2>2
<1>3. HC3'
  <2> SUFFICES ASSUME NEW a \in hc', NEW b \in hc', a[1] = b[1], a[2] = b[2] PROVE a = b  BY DEF HC3
  <2>1. CASE a \in hc /\ b \in hc  BY <2>1 DEF HCB, HC3
  <2>2. CASE a \notin hc
    <3>1. PICK k \in NewCand : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3>2. CASE b \in hc
      <4>1. b[1] = k /\ b[2] <= currentTerm[k]  BY <3>1, <3>2 DEF HCB, HC2, NewCand
      <4> QED BY <3>1, <4>1, <1>0e, <1>0f, SMT DEF NewCand
    <3>3. CASE b \notin hc
      <4>1. PICK k2 \in NewCand : b = <<k2, currentTerm'[k2], log'[k2]>>  BY <3>3, <1>0d
      <4> QED BY <3>1, <4>1
    <3> QED BY <3>2, <3>3
  <2>3. CASE a \in hc /\ b \notin hc
    <3>1. PICK k \in NewCand : b = <<k, currentTerm'[k], log'[k]>>  BY <2>3, <1>0d
    <3>2. a[1] = k /\ a[2] <= currentTerm[k]  BY <3>1, <2>3 DEF HCB, HC2, NewCand
    <3> QED BY <3>1, <3>2, <1>0e, <1>0f, SMT DEF NewCand
  <2> QED BY <2>1, <2>2, <2>3
<1>4. HC5'
  <2> SUFFICES ASSUME NEW a \in hc', NEW b \in hb', a[1] = b[1], a[2] = b[2] PROVE FALSE  BY DEF HC5
  <2>1. CASE a \in hc /\ b \in hb  BY <2>1 DEF HCB, HC5
  <2>2. CASE a \notin hc
    <3>1. PICK k \in NewCand : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3>2. CASE b \in hb
      <4>1. b[1] = k /\ b[2] <= currentTerm[k]  BY <3>1, <3>2 DEF R12, R11, R10, R9, B7, HB, H1, NewCand
      <4> QED BY <3>1, <4>1, <1>0e, <1>0f, SMT DEF NewCand
    <3>3. CASE b \notin hb
      <4>1. PICK k2 \in NewProl : b = <<k2, currentTerm'[k2], log'[k2]>>  BY <3>3, <1>0h
      <4> QED BY <3>1, <4>1, StateAssm, <1>0e DEF NewProl, NewCand
    <3> QED BY <3>2, <3>3
  <2>3. CASE a \in hc /\ b \notin hb
    <3>1. PICK k \in NewProl : b = <<k, currentTerm'[k], log'[k]>>  BY <2>3, <1>0h
    <3>2. a[1] = k /\ a[2] <= currentTerm[k] /\ a[2] \in Nat  BY <3>1, <2>3 DEF HCB, HC2, NewProl
    <3>2a. k \in Server /\ state'[k] = Proleptor /\ state[k] # Proleptor  BY <3>1 DEF NewProl
    <3>3. currentTerm'[k] = currentTerm[k] + 1  BY <3>2a, <1>0i
    <3>4. b[1] = k /\ b[2] = currentTerm'[k]  BY <3>1
    <3>5. a[2] = b[2]  OBVIOUS
    <3>6. currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat  BY <3>2a, <1>0f
    <3> QED BY <3>2, <3>3, <3>4, <3>5, <3>6, SMT
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF HCB

THEOREM FactHC == TSpec => [](R12 /\ HCB)
<1>1. TSpec => [](R12)  BY TImpliesS, FactGA DEF R12
<1>2. TInit => HCB  BY HCInit
<1>3. R12 /\ HCB /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> => HCB'
  <2> SUFFICES ASSUME R12, HCB, [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> PROVE HCB'  OBVIOUS
  <2>1. CASE TNext  BY <2>1, HCStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
    <3>1. UNCHANGED <<state, currentTerm, log, hb, hc, allLogs>>  BY <2>2 DEF vars, serverVars, logVars
    <3> QED BY <3>1 DEF HCB, HC1, HC2, HC3, HC5, AL
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF TSpec

=============================================================================
