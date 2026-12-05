------------------------------ MODULE ProlepsisBase ------------------------------
(***************************************************************************)
(* History variable hb = {<<p, u, baseLog>>} recorded when a server        *)
(* becomes Proleptor of term u (log at that moment), and the formula for   *)
(* the log right after a proleption (main.tex eq:prol):                    *)
(*    E_u.elog = baseLog_u ++ run_u(1..m_u)                                *)
(***************************************************************************)
EXTENDS ProlepsisMono

VARIABLE hb

NewProl == {k \in Server : state'[k] = Proleptor /\ state[k] # Proleptor}
QInit == PInit /\ hb = {}
QNext == PNext /\ hb' = hb \cup {<<k, currentTerm'[k], log'[k]>> : k \in NewProl}
QSpec == QInit /\ [][QNext]_<<vars, vh, hb>>

THEOREM QImpliesP == QSpec => PSpec
<1>1. QInit => PInit  BY DEF QInit
<1>2. [QNext]_<<vars, vh, hb>> => [PNext]_<<vars, vh>>
  BY DEF QNext
<1> QED BY <1>1, <1>2, PTL DEF QSpec, PSpec

B7 == TypeOK /\ Inv /\ IT /\ LInv /\ JB /\ KB /\ MB

H1 == \A a \in hb : /\ a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3])
                    /\ ProleptorOf(a[2]) = a[1] /\ a[2] <= currentTerm[a[1]]
                    /\ (\A k \in 1..Len(a[3]) : a[3][k].term < a[2])
H2 == \A k \in Server : state[k] = Proleptor => <<k, currentTerm[k], log[k]>> \in hb
H3 == \A a, b \in hb : (a[1] = b[1] /\ a[2] = b[2]) => a = b
H4 == \A k \in Server : \A a \in hb : (a[1] = k /\ a[2] = currentTerm[k]) => state[k] # Candidate
H5 == \A e \in elections : \A a \in hb : (a[1] = e.eleader /\ a[2] = e.eterm) =>
         e.elog = a[3] \o CanonicalLogEntries(stageEntries[e.eleader], e.eterm)
HB == H1 /\ H2 /\ H3 /\ H4 /\ H5

THEOREM HInit == QInit => HB
<1> SUFFICES ASSUME QInit PROVE HB  OBVIOUS
<1>1. hb = {} /\ state = [i \in Server |-> Follower] /\ elections = {}
  BY DEF QInit, PInit, Init, InitServerVars, InitHistoryVars
<1> QED BY <1>1, StateAssm DEF HB, H1, H2, H3, H4, H5

\* a log (or anything) with equal StageEntriesOfTerm gives the same canonical entries
LEMMA CLESameSEOT ==
  ASSUME NEW E1, NEW E2, NEW u, StageEntriesOfTerm(E1, u) = StageEntriesOfTerm(E2, u)
  PROVE  CanonicalLogEntries(E1, u) = CanonicalLogEntries(E2, u)
BY DEF CanonicalLogEntries, MaxStageEntrySeq

\* the log of a server whose term changes is unchanged
LEMMA CtLog ==
  ASSUME TypeOK, IT, PNext
  PROVE  \A p \in Server : currentTerm'[p] # currentTerm[p] => log'[p] = log[p]
<1>1. LogCases  BY LogStep
<1> SUFFICES ASSUME NEW p \in Server, currentTerm'[p] # currentTerm[p] PROVE log'[p] = log[p]  OBVIOUS
<1>2. CASE log' = log  BY <1>2
<1>3. CASE \E i \in Server, v \in Value : state[i] = Leader /\ ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : state[i] = Leader /\ ClientRequest(i, v)  BY <1>3
  <2> QED BY <2>1 DEF ClientRequest, serverVars
<1>4. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
            m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)
  <2>1. PICK i \in Server, j \in Server, m \in DOMAIN messages :
          m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)  BY <1>4
  <2> QED BY <2>1 DEF HandleAppendEntriesRequest, serverVars
<1>5. CASE \E i \in Server : BecomeLeader(i)
  <2>1. PICK i \in Server : BecomeLeader(i)  BY <1>5
  <2>2. CASE BecomeLeaderFromCandidate(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>2 DEF BecomeLeaderFromCandidate
    <3> QED BY <3>1 DEF StartLeadership
  <2>3. CASE BecomeLeaderFromProleptor(i)
    <3>1. PICK xlog : StartLeadership(i, xlog)  BY <2>3 DEF BecomeLeaderFromProleptor
    <3> QED BY <3>1 DEF StartLeadership
  <2> QED BY <2>1, <2>2, <2>3 DEF BecomeLeader
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF LogCases

\* exact description of how a server becomes / stays Proleptor
LEMMA PrStep ==
  ASSUME TypeOK, Inv, IT, PNext
  PROVE  \A p \in Server : state'[p] = Proleptor =>
           \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
           \/ state[p] = Follower /\ currentTerm'[p] = currentTerm[p] + 1 /\ log'[p] = log[p]
<1>1. LCases  BY LCasesThm
<1>2. \A p \in Server : state'[p] = Proleptor =>
        \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p]
        \/ state[p] = Follower /\ currentTerm'[p] = currentTerm[p] + 1
  <2>1. CASE LFr  BY <2>1 DEF LFr
  <2>2. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
    <3>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <2>2
    <3> QED BY <3>1 DEF ClientRequest, serverVars
  <2>3. CASE \E i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
    <3>0. PICK i \in Server : \E xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <2>3
    <3>1. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)  BY <3>0
    <3>2. state' = [state EXCEPT ![i] = Leader] /\ UNCHANGED currentTerm  BY <3>1 DEF StartLeadership
    <3>3. DOMAIN state = Server  BY DEF TypeOK
    <3> QED BY <3>2, <3>3, StateAssm
  <2> QED BY <1>1, <2>1, <2>2, <2>3 DEF LCases
<1>3. \A p \in Server : currentTerm'[p] # currentTerm[p] => log'[p] = log[p]  BY CtLog
<1>4. KSFacts  BY KSF
<1> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
             PROVE  \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
                    \/ state[p] = Follower /\ currentTerm'[p] = currentTerm[p] + 1 /\ log'[p] = log[p]
  OBVIOUS
<1>5a. TypeOK'  BY StepInv
<1>5. currentTerm[p] \in Nat /\ currentTerm'[p] \in Nat  BY <1>5a DEF TypeOK
<1> QED BY <1>2, <1>3, <1>4, <1>5, SMT DEF KSFacts


LEMMA SEOTStable ==
  ASSUME B7, H1, PNext, NEW e \in elections, NEW a \in hb, a[1] = e.eleader, a[2] = e.eterm
  PROVE  StageEntriesOfTerm(stageEntries'[e.eleader], e.eterm) = StageEntriesOfTerm(stageEntries[e.eleader], e.eterm)
<1> DEFINE p == e.eleader
<1> DEFINE u == e.eterm
<1>0. p \in Server /\ ProleptorOf(u) = p  BY DEF H1
<1>1. SStepCases  BY SStep DEF B7
<1>2. CASE stageEntries' = stageEntries  BY <1>2
<1>3. CASE \E i \in Server, v \in Value :
       /\ state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
  <2>0. PICK i \in Server : \E v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
          /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <1>3
  <2>1. PICK v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
          /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]  BY <2>0
  <2>2. DOMAIN stageEntries = Server  BY DEF B7, IT, ITb, I0
  <2>3. CASE i # p  BY <2>3, <2>1, <2>2, <1>0
  <2>4. CASE i = p
    <3>1. u < currentTerm[p] /\ u \in Nat /\ currentTerm[p] \in Nat
      BY <2>4, <2>1, <1>0 DEF B7, LInv, LInv2, TypeOK, IT, ITb, I7
    <3>2. stageEntries'[p] = stageEntries[p] \cup {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}
      BY <2>4, <2>1, <2>2, <1>0
    <3> QED BY <3>1, <3>2, <2>4 DEF StageEntriesOfTerm
  <2> QED BY <2>3, <2>4
<1>4. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>
  <2>0. PICK i \in Server : \E j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <1>4
  <2>1. PICK j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <2>0
  <2>2. PICK m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>  BY <2>1
  <2>3. DOMAIN stageEntries = Server  BY DEF B7, IT, ITb, I0
  <2>4. m.mentry.term = m.mterm /\ j # i /\ ProleptorOf(m.mterm) = j  BY <2>2 DEF B7, JB, JB2, JB2one
  <2>5. CASE i # p  BY <2>5, <2>2, <2>3, <1>0
  <2>6. CASE i = p
    <3>1. m.mentry.term # u  BY <2>4, <2>6, <1>0
    <3>2. stageEntries'[p] = stageEntries[p] \cup {m.mentry}  BY <2>6, <2>2, <2>3, <1>0
    <3> QED BY <3>1, <3>2 DEF StageEntriesOfTerm
  <2> QED BY <2>5, <2>6
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF SStepCases



THEOREM StartCase == TypeOK /\ IT /\ PNext => (elections' = elections \/ \E i \in Server : BecomeLeader(i))
<1> SUFFICES ASSUME TypeOK, IT, PNext PROVE elections' = elections \/ \E i \in Server : BecomeLeader(i)  OBVIOUS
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
<1>3. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>3
  <2> QED BY <2>1 DEF Timeout, leaderVars
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestVote(i, j)  BY <1>4
  <2> QED BY <2>1 DEF RequestVote, leaderVars
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  <2>1. PICK i \in Server, j \in Server : RequestLeadership(i, j)  BY <1>5
  <2> QED BY <2>1 DEF RequestLeadership, leaderVars
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  <2>1. PICK i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7
  <2> QED BY <2>1 DEF ClientRequest, leaderVars
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendStageEntries(i, j)  BY <1>8
  <2> QED BY <2>1 DEF AppendStageEntries, leaderVars
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  <2>1. PICK i \in Server : AdvanceCommitIndex(i)  BY <1>9
  <2> QED BY <2>1 DEF AdvanceCommitIndex, leaderVars
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  <2>1. PICK i \in Server, j \in Server : AppendEntries(i, j)  BY <1>10
  <2> QED BY <2>1 DEF AppendEntries, leaderVars
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  <2>1. PICK m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11
  <2> QED BY <2>1 DEF DuplicateMessage, leaderVars
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  <2>1. PICK m \in DOMAIN messages : DropMessage(m)  BY <1>12
  <2> QED BY <2>1 DEF DropMessage, leaderVars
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
  <2>4. UpdateTerm(m.mdest, m.msource, m) => elections' = elections  BY DEF UpdateTerm, leaderVars
  <2>5. HandleRequestVoteRequest(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleRequestVoteRequest, leaderVars
  <2>6. HandleRequestVoteResponse(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleRequestVoteResponse, leaderVars
  <2>7. DropStaleResponse(m.mdest, m.msource, m) => elections' = elections  BY DEF DropStaleResponse, leaderVars
  <2>8. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleRequestLeadershipRequest, leaderVars
  <2>9. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleRequestLeadershipResponse, leaderVars
  <2>10. HandleAppendEntriesRequest(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleAppendEntriesRequest, leaderVars
  <2>11. HandleAppendEntriesResponse(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleAppendEntriesResponse
  <2>12. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleAppendStageEntriesRequest, leaderVars
  <2>13. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => elections' = elections  BY DEF HandleAppendStageEntriesResponse, leaderVars
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

THEOREM HStep ==
  ASSUME B7, HB, QNext
  PROVE  HB'
<1>P. PNext  BY DEF QNext
<1>0. TypeOK' /\ Inv'  BY <1>P, StepInv DEF B7
<1>0a. IT'  BY <1>P, ITStep DEF B7
<1>0b. JB'  BY <1>P, JStep DEF B7
<1>0c. \A k \in Server : currentTerm'[k] >= currentTerm[k]  BY <1>P, GoodStep DEF Good, B7
<1>0d. PNext /\ hb' = hb \cup {<<k, currentTerm'[k], log'[k]>> : k \in NewProl}  BY DEF QNext
<1>0e. \A k \in Server : state'[k] = Proleptor =>
         \/ state[k] = Proleptor /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k]
         \/ state[k] = Follower /\ currentTerm'[k] = currentTerm[k] + 1 /\ log'[k] = log[k]
  BY <1>P, PrStep DEF B7
<1>0f. JSF  BY <1>P, JSFacts DEF B7
<1>0g. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat  BY <1>0 DEF TypeOK, B7
<1>0h. \A k \in NewProl : state'[k] = Proleptor /\ state[k] = Follower /\ currentTerm'[k] = currentTerm[k] + 1
  BY <1>0e, StateAssm DEF NewProl
<1>1. H1'
  <2> SUFFICES ASSUME NEW a \in hb'
               PROVE  /\ a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3])
                      /\ ProleptorOf(a[2]) = a[1] /\ a[2] <= currentTerm'[a[1]]
                      /\ (\A k \in 1..Len(a[3]) : a[3][k].term < a[2])
    BY DEF H1
  <2>1. CASE a \in hb
    <3>1. a[1] \in Server  BY <2>1 DEF HB, H1
    <3> QED BY <2>1, <3>1, <1>0c, <1>0g DEF HB, H1
  <2>2. CASE a \in {<<k, currentTerm'[k], log'[k]>> : k \in NewProl}
    <3>1. PICK k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2
    <3>2. k \in Server /\ state'[k] = Proleptor  BY <3>1 DEF NewProl
    <3>3. Typed(log'[k])  BY <3>2, <1>0a DEF IT, ITb, I1
    <3>4. ProleptorOf(currentTerm'[k]) = k  BY <3>2, <1>0b DEF JB, JB4
    <3>5. \A n \in 1..Len(log'[k]) : log'[k][n].term < currentTerm'[k]  BY <3>2, <1>0b DEF JB, JB1
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <3>5, <1>0g
  <2> QED BY <2>1, <2>2, <1>0d
<1>2. H2'
  <2> SUFFICES ASSUME NEW k \in Server, state'[k] = Proleptor
               PROVE  <<k, currentTerm'[k], log'[k]>> \in hb'
    BY DEF H2
  <2>1. CASE state[k] = Proleptor /\ currentTerm'[k] = currentTerm[k] /\ log'[k] = log[k]
    <3>1. <<k, currentTerm[k], log[k]>> \in hb  BY <2>1 DEF HB, H2
    <3> QED BY <3>1, <2>1, <1>0d
  <2>2. CASE state[k] = Follower
    <3>1. k \in NewProl  BY <2>2, StateAssm DEF NewProl
    <3> QED BY <3>1, <1>0d
  <2> QED BY <2>1, <2>2, <1>0e
<1>3. H3'
  <2> SUFFICES ASSUME NEW a \in hb', NEW b \in hb', a[1] = b[1], a[2] = b[2] PROVE a = b  BY DEF H3
  <2>1. CASE a \in hb /\ b \in hb  BY <2>1 DEF HB, H3
  <2>2. CASE a \notin hb
    <3>1. PICK k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3>2. CASE b \in hb
      <4>1. b[1] = k /\ b[2] = currentTerm'[k] /\ b[2] <= currentTerm[k]  BY <3>1, <3>2, <1>0g DEF HB, H1, NewProl
      <4> QED BY <4>1, <1>0h, <1>0g, <3>1, SMT DEF NewProl
    <3>3. CASE b \notin hb
      <4>1. PICK k2 \in NewProl : b = <<k2, currentTerm'[k2], log'[k2]>>  BY <3>3, <1>0d
      <4> QED BY <3>1, <4>1
    <3> QED BY <3>2, <3>3
  <2>3. CASE a \in hb /\ b \notin hb
    <3>1. PICK k \in NewProl : b = <<k, currentTerm'[k], log'[k]>>  BY <2>3, <1>0d
    <3>2. a[1] = k /\ a[2] = currentTerm'[k] /\ a[2] <= currentTerm[k]  BY <3>1, <2>3, <1>0g DEF HB, H1, NewProl
    <3> QED BY <3>2, <1>0h, <1>0g, <3>1, SMT DEF NewProl
  <2> QED BY <2>1, <2>2, <2>3
<1>4. H4'
  <2> SUFFICES ASSUME NEW k \in Server, NEW a \in hb', a[1] = k, a[2] = currentTerm'[k]
               PROVE  state'[k] # Candidate
    BY DEF H4
  <2>1. CASE a \in hb
    <3> SUFFICES ASSUME state'[k] = Candidate PROVE FALSE  OBVIOUS
    <3>1. a[2] <= currentTerm[k]  BY <2>1 DEF HB, H1
    <3>2. currentTerm'[k] = currentTerm[k]  BY <3>1, <1>0c, <1>0g, SMT
    <3>3. state[k] = Candidate  BY <3>2, <1>0f DEF JSF
    <3> QED BY <2>1, <3>2, <3>3 DEF HB, H4
  <2>2. CASE a \notin hb
    <3>1. PICK k2 \in NewProl : a = <<k2, currentTerm'[k2], log'[k2]>>  BY <2>2, <1>0d
    <3> QED BY <3>1, StateAssm DEF NewProl
  <2> QED BY <2>1, <2>2
<1>5. H5'
  <2> SUFFICES ASSUME NEW e \in elections', NEW a \in hb', a[1] = e.eleader, a[2] = e.eterm
               PROVE  e.elog = a[3] \o CanonicalLogEntries(stageEntries'[e.eleader], e.eterm)
    BY DEF H5
  <2>1. CASE e \in elections /\ a \in hb
    <3>1. StageEntriesOfTerm(stageEntries'[e.eleader], e.eterm) = StageEntriesOfTerm(stageEntries[e.eleader], e.eterm)
      BY <2>1, <1>0d, SEOTStable DEF HB
    <3>2. CanonicalLogEntries(stageEntries'[e.eleader], e.eterm) = CanonicalLogEntries(stageEntries[e.eleader], e.eterm)
      BY <3>1, CLESameSEOT
    <3> QED BY <2>1, <3>2 DEF HB, H5
  <2>2. CASE e \in elections /\ a \notin hb
    <3>1. PICK k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>  BY <2>2, <1>0d
    <3>2. e.eterm <= currentTerm[e.eleader] /\ e.eleader = k /\ e.eterm = currentTerm'[k]
      BY <2>2, <3>1 DEF HB, LInv, LInv2, B7
    <3> QED BY <3>2, <3>1, <1>0h, <1>0g, SMT DEF NewProl
  <2>3. CASE e \notin elections
    <3>0. e \in elections' /\ e \notin elections  BY <2>3
    <3>1. \E i \in Server : BecomeLeader(i)  BY <3>0, <1>P, StartCase DEF B7
    <3>2. PICK i \in Server : BecomeLeader(i)  BY <3>1
    <3>3. PICK xlog : state[i] \in {Candidate, Proleptor} /\ StartLeadership(i, xlog)
      <4>1. CASE BecomeLeaderFromCandidate(i)
        <5>1. PICK xx : StartLeadership(i, xx) /\ state[i] = Candidate  BY <4>1 DEF BecomeLeaderFromCandidate
        <5> QED BY <5>1
      <4>2. CASE BecomeLeaderFromProleptor(i)
        <5>1. PICK xx : StartLeadership(i, xx) /\ state[i] = Proleptor  BY <4>2 DEF BecomeLeaderFromProleptor
        <5> QED BY <5>1
      <4> QED BY <3>2, <4>1, <4>2 DEF BecomeLeader
    <3>4. e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
               evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
      BY <3>0, <3>3 DEF StartLeadership
    <3>5. state' = [state EXCEPT ![i] = Leader] /\ stageEntries' = stageEntries /\ UNCHANGED currentTerm
      BY <3>3 DEF StartLeadership, stageVars
    <3>6. a \in hb
      <4> SUFFICES ASSUME a \notin hb PROVE FALSE  OBVIOUS
      <4>1. PICK k \in NewProl : a = <<k, currentTerm'[k], log'[k]>>  BY <1>0d
      <4>2. k = i  BY <4>1, <3>4
      <4> QED BY <4>1, <4>2, <3>5, StateAssm DEF NewProl, B7, TypeOK
    <3>7. CASE state[i] = Candidate
      <4>1. a[1] = i /\ a[2] = currentTerm[i]  BY <3>4
      <4> QED BY <3>6, <3>7, <4>1 DEF HB, H4, B7, TypeOK
    <3>8. CASE state[i] = Proleptor
      <4>1. BecomeLeaderFromProleptor(i)
        BY <3>8, <3>2, StateAssm DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
      <4>2. xlog = log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i])
        <5>1. PICK xx : xx = log[i] \o CanonicalLogEntries(stageEntries[i], currentTerm[i]) /\ StartLeadership(i, xx)
          BY <4>1 DEF BecomeLeaderFromProleptor
        <5>2. xx = xlog  BY <5>1, <3>3 DEF StartLeadership, B7, IT, ITb, I0
        <5> QED BY <5>1, <5>2
      <4>3. <<i, currentTerm[i], log[i]>> \in hb  BY <3>8 DEF HB, H2, B7, TypeOK
      <4>4. a = <<i, currentTerm[i], log[i]>>  BY <3>6, <4>3, <3>4 DEF HB, H3
      <4> QED BY <3>4, <3>5, <4>2, <4>4
    <3> QED BY <3>3, <3>7, <3>8
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF HB



\* eq:prol: after a proleption the log is baseLog_u ++ run_u(1..m_u); B7 and HB hold in all reachable states of QSpec.
THEOREM FactProl == QSpec => [](B7 /\ HB)
<1>1. QSpec => [](B7)  BY QImpliesP, Fact7 DEF B7
<1>2. QInit => HB  BY HInit
<1>3. B7 /\ HB /\ [QNext]_<<vars, vh, hb>> => HB'
  <2> SUFFICES ASSUME B7, HB, [QNext]_<<vars, vh, hb>> PROVE HB'  OBVIOUS
  <2>1. CASE QNext  BY <2>1, HStep
  <2>2. CASE UNCHANGED <<vars, vh, hb>>
    <3>1. UNCHANGED <<state, currentTerm, log, stageEntries, elections, hb>>
      BY <2>2 DEF vars, serverVars, logVars, stageVars, leaderVars
    <3> QED BY <3>1 DEF HB, H1, H2, H3, H4, H5
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF QSpec

=============================================================================
