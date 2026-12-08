------------------------- MODULE ProlepsisElection -------------------------
(***************************************************************************)
(* Prototype: prove the skeleton of Lemma 2 (Election Safety) for the specification in TLAPS. *)
(* On PInit / PNext, which add the history variable vh (vote history <<server, term, votedFor>>) *)
(* to the specification, show an inductive invariant.       *)
(*   tlapm --cleanfp -I ../spec ProlepsisElection.tla                      *)
(***************************************************************************)
EXTENDS ProlepsisFacts

ASSUME NilAssm == Nil \notin Server
ASSUME MsgTypeAssm ==
  /\ RequestVoteResponse # RequestLeadershipResponse
  /\ RequestVoteRequest # RequestVoteResponse
  /\ RequestVoteRequest # RequestLeadershipResponse
  /\ RequestLeadershipRequest # RequestVoteResponse
  /\ RequestLeadershipRequest # RequestLeadershipResponse
  /\ AppendEntriesRequest # RequestVoteResponse
  /\ AppendEntriesRequest # RequestLeadershipResponse
  /\ AppendEntriesResponse # RequestVoteResponse
  /\ AppendEntriesResponse # RequestLeadershipResponse
  /\ AppendStageEntriesRequest # RequestVoteResponse
  /\ AppendStageEntriesRequest # RequestLeadershipResponse
  /\ AppendStageEntriesResponse # RequestVoteResponse
  /\ AppendStageEntriesResponse # RequestLeadershipResponse

ASSUME StateAssm ==
  /\ Follower # Candidate /\ Follower # Proleptor /\ Follower # Leader
  /\ Candidate # Proleptor /\ Candidate # Leader /\ Proleptor # Leader

VARIABLE vh

PInit == Init /\ vh = {}
PNext == Next /\ vh' = vh \cup {<<j, currentTerm'[j], votedFor'[j]>> :
                                  j \in {k \in Server : votedFor'[k] # Nil}}

IsGrant(m) == m.mtype \in {RequestVoteResponse, RequestLeadershipResponse} /\ m.mvoteGranted

MsgOK(m) == m.mdest \in Server /\ m.msource \in Server /\ m.mterm \in Nat

TypeOK ==
  /\ currentTerm \in [Server -> Nat]
  /\ votedFor \in [Server -> Server \cup {Nil}]
  /\ votesGranted \in [Server -> SUBSET Server]
  /\ state \in [Server -> {Follower, Candidate, Leader, Proleptor}]
  /\ \A m \in DOMAIN messages : MsgOK(m)

Inv ==
  /\ \A a \in vh : a[1] \in Server /\ a[2] \in Nat /\ a[3] \in Server /\ a[2] <= currentTerm[a[1]]
  /\ \A j \in Server : votedFor[j] # Nil => <<j, currentTerm[j], votedFor[j]>> \in vh
  /\ \A a \in vh : a[2] = currentTerm[a[1]] => votedFor[a[1]] = a[3]
  /\ \A a, b \in vh : (a[1] = b[1] /\ a[2] = b[2]) => a[3] = b[3]
  /\ \A m \in DOMAIN messages : IsGrant(m) => <<m.msource, m.mterm, m.mdest>> \in vh
  /\ \A i \in Server : state[i] # Follower =>
        \A j \in votesGranted[i] : <<j, currentTerm[i], i>> \in vh
  /\ \A e \in elections : e.evotes \in Quorum /\
        \A j \in e.evotes : <<j, e.eterm, e.eleader>> \in vh

ElectionSafety ==
  \A e1, e2 \in elections : e1.eterm = e2.eterm => e1.eleader = e2.eleader

THEOREM InitInv == PInit => TypeOK /\ Inv
<1> SUFFICES ASSUME PInit PROVE TypeOK /\ Inv  OBVIOUS
<1>1. currentTerm = [i \in Server |-> 1] /\ votedFor = [i \in Server |-> Nil]
      /\ state = [i \in Server |-> Follower] /\ votesGranted = [i \in Server |-> {}]
      /\ elections = {} /\ vh = {} /\ DOMAIN messages = {}
    BY DEF PInit, Init, InitHistoryVars, InitServerVars, InitCandidateVars
<1> QED BY <1>1, NilAssm DEF TypeOK, Inv, MsgOK, IsGrant

LEMMA BagDomain ==
  ASSUME NEW m, NEW msgs
  PROVE  /\ DOMAIN WithMessage(m, msgs) = DOMAIN msgs \cup {m}
         /\ DOMAIN WithoutMessage(m, msgs) \subseteq DOMAIN msgs
<1>1. DOMAIN WithMessage(m, msgs) = DOMAIN msgs \cup {m}
  <2>1. CASE m \in DOMAIN msgs
    BY <2>1 DEF WithMessage
  <2>2. CASE m \notin DOMAIN msgs
    BY <2>2 DEF WithMessage, @@, :>
  <2> QED BY <2>1, <2>2
<1>2. DOMAIN WithoutMessage(m, msgs) \subseteq DOMAIN msgs
  <2>1. CASE m \in DOMAIN msgs /\ msgs[m] <= 1
    BY <2>1 DEF WithoutMessage
  <2>2. CASE m \in DOMAIN msgs /\ ~(msgs[m] <= 1)
    BY <2>2 DEF WithoutMessage
  <2>3. CASE m \notin DOMAIN msgs
    BY <2>3 DEF WithoutMessage
  <2> QED BY <2>1, <2>2, <2>3
<1> QED BY <1>1, <1>2

LEMMA SendDomain ==
  ASSUME NEW m, Send(m)
  PROVE  DOMAIN messages' = DOMAIN messages \cup {m}
BY BagDomain DEF Send

LEMMA ReplyDomain ==
  ASSUME NEW m, NEW r, Reply(m, r)
  PROVE  DOMAIN messages' \subseteq DOMAIN messages \cup {m}
BY BagDomain DEF Reply

LEMMA DiscardDomain ==
  ASSUME NEW m, Discard(m)
  PROVE  DOMAIN messages' \subseteq DOMAIN messages
BY BagDomain DEF Discard

\* The new element of vh' is a vote in the current term.
LEMMA VhNew ==
  ASSUME PNext, NEW a \in vh'
  PROVE  a \in vh \/ \E j \in Server : votedFor'[j] # Nil /\ a = <<j, currentTerm'[j], votedFor'[j]>>
BY DEF PNext

\* Properties that hold in one step (shown for each transition, then used to show once that Inv is preserved).
Good ==
  /\ currentTerm' \in [Server -> Nat]
  /\ votedFor' \in [Server -> Server \cup {Nil}]
  /\ votesGranted' \in [Server -> SUBSET Server]
  /\ state' \in [Server -> {Follower, Candidate, Leader, Proleptor}]
  /\ \A j \in Server : currentTerm'[j] >= currentTerm[j]
  /\ \A j \in Server : votedFor'[j] # votedFor[j] =>
        (currentTerm'[j] > currentTerm[j] \/ votedFor[j] = Nil)
  /\ \A m \in DOMAIN messages' :
        \/ m \in DOMAIN messages
        \/ /\ MsgOK(m)
           /\ IsGrant(m) => (votedFor'[m.msource] = m.mdest /\ currentTerm'[m.msource] = m.mterm)
  /\ \A i \in Server : state'[i] # Follower =>
        \/ votesGranted'[i] = {}
        \/ /\ state[i] # Follower
           /\ currentTerm'[i] = currentTerm[i]
           /\ \A j \in votesGranted'[i] :
                 \/ j \in votesGranted[i]
                 \/ \E m \in DOMAIN messages : IsGrant(m) /\ m.msource = j /\ m.mdest = i
                                               /\ m.mterm = currentTerm[i]
  /\ \/ elections' = elections
     \/ \E i \in Server : \E x :
           /\ state[i] \in {Candidate, Proleptor}
           /\ votesGranted[i] \in Quorum
           /\ elections' = elections \cup
                 {[eterm |-> currentTerm[i], eleader |-> i, elog |-> x,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}

THEOREM GoodImpliesInv == TypeOK /\ Inv /\ PNext /\ Good => TypeOK' /\ Inv'
<1> SUFFICES ASSUME TypeOK, Inv, PNext, Good PROVE TypeOK' /\ Inv'  OBVIOUS
<1>0. vh \subseteq vh'
  BY DEF PNext
<1>t. TypeOK'
  BY DEF TypeOK, Good
<1>1. \A a \in vh' : a[1] \in Server /\ a[2] \in Nat /\ a[3] \in Server /\ a[2] <= currentTerm'[a[1]]
  <2> SUFFICES ASSUME NEW a \in vh'
               PROVE  a[1] \in Server /\ a[2] \in Nat /\ a[3] \in Server /\ a[2] <= currentTerm'[a[1]]
      OBVIOUS
  <2>1. CASE a \in vh
    BY <2>1 DEF Inv, TypeOK, Good
  <2>2. CASE \E j \in Server : votedFor'[j] # Nil /\ a = <<j, currentTerm'[j], votedFor'[j]>>
    BY <2>2 DEF Good, TypeOK
  <2> QED BY <2>1, <2>2, VhNew
<1>2. \A j \in Server : votedFor'[j] # Nil => <<j, currentTerm'[j], votedFor'[j]>> \in vh'
  BY DEF PNext
<1>3. \A a \in vh' : a[2] = currentTerm'[a[1]] => votedFor'[a[1]] = a[3]
  <2> SUFFICES ASSUME NEW a \in vh', a[2] = currentTerm'[a[1]]
               PROVE  votedFor'[a[1]] = a[3]
      OBVIOUS
  <2>1. CASE a \in vh
    <3>1. a[1] \in Server /\ a[2] \in Nat /\ a[2] <= currentTerm[a[1]] /\ a[3] \in Server
      BY <2>1 DEF Inv
    <3>2. currentTerm'[a[1]] >= currentTerm[a[1]]
      BY <3>1 DEF Good
    <3>3. a[2] = currentTerm[a[1]]
      BY <3>1, <3>2 DEF Good, TypeOK
    <3>4. votedFor[a[1]] = a[3]
      BY <2>1, <3>3 DEF Inv
    <3>5. votedFor[a[1]] # Nil
      BY <3>1, <3>4, NilAssm
    <3> QED BY <3>1, <3>3, <3>4, <3>5 DEF Good, TypeOK
  <2>2. CASE \E j \in Server : votedFor'[j] # Nil /\ a = <<j, currentTerm'[j], votedFor'[j]>>
    BY <2>2
  <2> QED BY <2>1, <2>2, VhNew
<1>4. \A a, b \in vh' : (a[1] = b[1] /\ a[2] = b[2]) => a[3] = b[3]
  <2> SUFFICES ASSUME NEW a \in vh', NEW b \in vh', a[1] = b[1], a[2] = b[2]
               PROVE  a[3] = b[3]
      OBVIOUS
  \* The new element is a vote in the current term, so it follows from the forms of <1>3 and <1>2.
  <2>1. a[1] \in Server /\ b[1] \in Server /\ a[2] \in Nat
    BY <1>1
  <2>2. CASE a[2] = currentTerm'[a[1]]
    <3>1. votedFor'[a[1]] = a[3] /\ votedFor'[a[1]] = b[3]
      BY <2>2, <1>3
    <3> QED BY <3>1
  <2>3. CASE a[2] # currentTerm'[a[1]]
    \* Both a and b are old elements (since the term of the new element is currentTerm'[j])
    <3>1. a \in vh /\ b \in vh
      BY <2>3, VhNew
    <3> QED BY <3>1 DEF Inv
  <2> QED BY <2>2, <2>3
<1>5. \A m \in DOMAIN messages' : IsGrant(m) => <<m.msource, m.mterm, m.mdest>> \in vh'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', IsGrant(m)
               PROVE  <<m.msource, m.mterm, m.mdest>> \in vh'
      OBVIOUS
  <2>1. CASE m \in DOMAIN messages
    BY <2>1, <1>0 DEF Inv
  <2>2. CASE m \notin DOMAIN messages
    <3>1. MsgOK(m) /\ votedFor'[m.msource] = m.mdest /\ currentTerm'[m.msource] = m.mterm
      BY <2>2 DEF Good
    <3>2. votedFor'[m.msource] # Nil
      BY <3>1, NilAssm DEF MsgOK
    <3> QED BY <3>1, <3>2, <1>2 DEF MsgOK
  <2> QED BY <2>1, <2>2
<1>6. \A i \in Server : state'[i] # Follower =>
        \A j \in votesGranted'[i] : <<j, currentTerm'[i], i>> \in vh'
  <2> SUFFICES ASSUME NEW i \in Server, state'[i] # Follower, NEW j \in votesGranted'[i]
               PROVE  <<j, currentTerm'[i], i>> \in vh'
      OBVIOUS
  <2>1. CASE votesGranted'[i] = {}
    BY <2>1
  <2>2. CASE votesGranted'[i] # {}
    <3>1. state[i] # Follower /\ currentTerm'[i] = currentTerm[i]
      BY <2>2 DEF Good
    <3>2. j \in votesGranted[i] \/ \E m \in DOMAIN messages : IsGrant(m) /\ m.msource = j /\ m.mdest = i /\ m.mterm = currentTerm[i]
      BY <2>2, <3>1 DEF Good
    <3>3. <<j, currentTerm[i], i>> \in vh
      BY <3>1, <3>2 DEF Inv
    <3> QED BY <3>1, <3>3, <1>0
  <2> QED BY <2>1, <2>2
<1>7. \A e \in elections' : e.evotes \in Quorum /\ \A j \in e.evotes : <<j, e.eterm, e.eleader>> \in vh'
  <2> SUFFICES ASSUME NEW e \in elections'
               PROVE  e.evotes \in Quorum /\ \A j \in e.evotes : <<j, e.eterm, e.eleader>> \in vh'
      OBVIOUS
  <2>1. CASE elections' = elections
    BY <2>1, <1>0 DEF Inv
  <2>2. CASE \E i \in Server : \E x :
           /\ state[i] \in {Candidate, Proleptor}
           /\ votesGranted[i] \in Quorum
           /\ elections' = elections \cup
                 {[eterm |-> currentTerm[i], eleader |-> i, elog |-> x,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
    <3>0. PICK i \in Server : \E x :
           /\ state[i] \in {Candidate, Proleptor}
           /\ votesGranted[i] \in Quorum
           /\ elections' = elections \cup
                 {[eterm |-> currentTerm[i], eleader |-> i, elog |-> x,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
      BY <2>2
    <3>1. PICK x :
           /\ state[i] \in {Candidate, Proleptor}
           /\ votesGranted[i] \in Quorum
           /\ elections' = elections \cup
                 {[eterm |-> currentTerm[i], eleader |-> i, elog |-> x,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
      BY <3>0
    <3>2. CASE e \in elections
      BY <3>2, <1>0 DEF Inv
    <3>3. CASE e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> x,
                   evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
      <4>1. \A j \in votesGranted[i] : <<j, currentTerm[i], i>> \in vh
        BY <3>1, StateAssm DEF Inv
      <4> QED BY <3>1, <3>3, <4>1, <1>0
    <3> QED BY <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2 DEF Good
<1> QED BY <1>t, <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7 DEF Inv

MsgsGood ==
  \A m \in DOMAIN messages' :
     \/ m \in DOMAIN messages
     \/ /\ MsgOK(m)
        /\ IsGrant(m) => (votedFor'[m.msource] = m.mdest /\ currentTerm'[m.msource] = m.mterm)

MsgsNonGrant ==
  \A m \in DOMAIN messages' : m \in DOMAIN messages \/ (MsgOK(m) /\ ~IsGrant(m))

LEMMA GReplyGrant ==
  ASSUME TypeOK, NEW r, NEW q, NEW i \in Server, NEW j \in Server, Reply(r, q),
         r.msource = i, r.mdest = j, r.mterm = currentTerm[i],
         r.mvoteGranted => votedFor'[i] = j,
         currentTerm' = currentTerm
  PROVE  MsgsGood
<1> SUFFICES ASSUME NEW m2 \in DOMAIN messages', m2 \notin DOMAIN messages
             PROVE  MsgOK(m2) /\ (IsGrant(m2) => (votedFor'[m2.msource] = m2.mdest /\ currentTerm'[m2.msource] = m2.mterm))
    BY DEF MsgsGood
<1>1. m2 = r
  BY ReplyDomain
<1> QED BY <1>1 DEF MsgOK, IsGrant, TypeOK

LEMMA GFrame ==
  ASSUME TypeOK,
         UNCHANGED <<currentTerm, votedFor, votesGranted, elections>>,
         \/ state' = state
         \/ \E i \in Server : state' = [state EXCEPT ![i] = Follower],
         MsgsNonGrant
  PROVE  Good
<1>1. currentTerm' = currentTerm /\ votedFor' = votedFor /\ votesGranted' = votesGranted
      /\ elections' = elections
  OBVIOUS
<1>2. state' \in [Server -> {Follower, Candidate, Leader, Proleptor}]
  BY DEF TypeOK
<1>3. \A i \in Server : state'[i] # Follower => state[i] # Follower
  BY DEF TypeOK
<1> QED BY <1>1, <1>2, <1>3 DEF Good, TypeOK, MsgsNonGrant

LEMMA GRequestVote ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, RequestVote(i, j)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain, MsgTypeAssm, StateAssm DEF RequestVote, Send, MsgsNonGrant, MsgOK, IsGrant, TypeOK
<1> QED BY <1>1, GFrame DEF RequestVote, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GRequestLeadership ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, RequestLeadership(i, j)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain, MsgTypeAssm, StateAssm DEF RequestLeadership, Send, MsgsNonGrant, MsgOK, IsGrant, TypeOK
<1> QED BY <1>1, GFrame DEF RequestLeadership, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GAppendEntries ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, AppendEntries(i, j)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain, MsgTypeAssm, StateAssm DEF AppendEntries, Send, MsgsNonGrant, MsgOK, IsGrant, TypeOK
<1> QED BY <1>1, GFrame DEF AppendEntries, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GAppendStageEntries ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain, MsgTypeAssm, StateAssm DEF AppendStageEntries, Send, MsgsNonGrant, MsgOK, IsGrant, TypeOK
<1> QED BY <1>1, GFrame DEF AppendStageEntries, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GClientRequest ==
  ASSUME TypeOK, NEW i \in Server, NEW v \in Value, ClientRequest(i, v)
  PROVE  Good
<1>1. MsgsNonGrant
  BY DEF ClientRequest, MsgsNonGrant, TypeOK
<1> QED BY <1>1, GFrame DEF ClientRequest, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GAdvanceCommitIndex ==
  ASSUME TypeOK, NEW i \in Server, AdvanceCommitIndex(i)
  PROVE  Good
<1>1. MsgsNonGrant
  BY DEF AdvanceCommitIndex, MsgsNonGrant, TypeOK
<1> QED BY <1>1, GFrame DEF AdvanceCommitIndex, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GDuplicate ==
  ASSUME TypeOK, NEW m \in DOMAIN messages, DuplicateMessage(m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain DEF DuplicateMessage, Send, MsgsNonGrant
<1> QED BY <1>1, GFrame DEF DuplicateMessage, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GDrop ==
  ASSUME TypeOK, NEW m \in DOMAIN messages, DropMessage(m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain DEF DropMessage, Discard, MsgsNonGrant
<1> QED BY <1>1, GFrame DEF DropMessage, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GDropStale ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, DropStaleResponse(i, j, m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain DEF DropStaleResponse, Discard, MsgsNonGrant
<1> QED BY <1>1, GFrame DEF DropStaleResponse, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GHandleAEResponse ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesResponse(i, j, m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain DEF HandleAppendEntriesResponse, Discard, MsgsNonGrant
<1> QED BY <1>1, GFrame DEF HandleAppendEntriesResponse, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GHandleASEResponse ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain DEF HandleAppendStageEntriesResponse, Discard, MsgsNonGrant
<1> QED BY <1>1, GFrame DEF HandleAppendStageEntriesResponse, TypeOK, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GHandleAEReq ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain, MsgTypeAssm DEF HandleAppendEntriesRequest, Reply, Discard, MsgsNonGrant, MsgOK, IsGrant, TypeOK
<1>2. UNCHANGED <<currentTerm, votedFor, votesGranted, elections>>
  BY DEF HandleAppendEntriesRequest, serverVars, logVars, candidateVars, leaderVars, stageVars
<1>3. state' = state \/ \E k \in Server : state' = [state EXCEPT ![k] = Follower]
  BY DEF HandleAppendEntriesRequest, serverVars, logVars
<1> QED BY <1>1, <1>2, <1>3, GFrame

LEMMA GRestart ==
  ASSUME TypeOK, NEW i \in Server, Restart(i)
  PROVE  Good
<1>1. MsgsNonGrant
  BY DEF Restart, MsgsNonGrant
<1>2. votesGranted' \in [Server -> SUBSET Server]
  BY DEF Restart, TypeOK
<1>3. \A k \in Server : state'[k] # Follower => state[k] # Follower /\ k # i
  BY StateAssm DEF Restart, TypeOK
<1> QED BY <1>1, <1>2, <1>3 DEF Restart, Good, TypeOK, MsgsNonGrant

LEMMA GTimeout ==
  ASSUME TypeOK, NEW i \in Server, Timeout(i)
  PROVE  Good
<1>1. currentTerm' \in [Server -> Nat] /\ votedFor' \in [Server -> Server \cup {Nil}]
      /\ votesGranted' \in [Server -> SUBSET Server]
      /\ state' \in [Server -> {Follower, Candidate, Leader, Proleptor}]
  BY NilAssm DEF Timeout, TypeOK
<1>2. \A k \in Server : state'[k] # Follower => (votesGranted'[k] = {} \/ (state[k] # Follower /\ currentTerm'[k] = currentTerm[k] /\ votesGranted'[k] = votesGranted[k]))
  BY StateAssm DEF Timeout, TypeOK
<1>3. MsgsNonGrant /\ elections' = elections
  BY DEF Timeout, MsgsNonGrant, leaderVars
<1>4. \A k \in Server : currentTerm'[k] >= currentTerm[k] /\
        (votedFor'[k] # votedFor[k] => (currentTerm'[k] > currentTerm[k] \/ votedFor[k] = Nil))
  BY DEF Timeout, TypeOK
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Good, MsgsNonGrant

LEMMA GUpdateTerm ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, MsgOK(m), m.mdest = i, UpdateTerm(i, j, m)
  PROVE  Good
<1>1. currentTerm' \in [Server -> Nat] /\ votedFor' \in [Server -> Server \cup {Nil}]
      /\ state' \in [Server -> {Follower, Candidate, Leader, Proleptor}]
  BY NilAssm DEF UpdateTerm, TypeOK, MsgOK
<1>2. \A k \in Server : state'[k] # Follower => (k # i /\ state[k] # Follower /\ currentTerm'[k] = currentTerm[k])
  BY StateAssm DEF UpdateTerm, TypeOK
<1>3. MsgsNonGrant /\ elections' = elections /\ votesGranted' = votesGranted
  BY DEF UpdateTerm, MsgsNonGrant, leaderVars, candidateVars
<1>4. \A k \in Server : currentTerm'[k] >= currentTerm[k] /\
        (votedFor'[k] # votedFor[k] => (currentTerm'[k] > currentTerm[k] \/ votedFor[k] = Nil))
  BY DEF UpdateTerm, TypeOK, MsgOK
<1>5. votesGranted' \in [Server -> SUBSET Server]
  BY <1>3 DEF TypeOK
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5 DEF Good, MsgsNonGrant

LEMMA GStartLeadership ==
  ASSUME TypeOK, NEW i \in Server, NEW xlog, state[i] \in {Candidate, Proleptor},
         votesGranted[i] \in Quorum, StartLeadership(i, xlog)
  PROVE  Good
<1>1. state' \in [Server -> {Follower, Candidate, Leader, Proleptor}]
  BY DEF StartLeadership, TypeOK
<1>2. \A k \in Server : state'[k] # Follower => (state[k] # Follower /\ currentTerm'[k] = currentTerm[k] /\ votesGranted'[k] = votesGranted[k])
  BY StateAssm DEF StartLeadership, TypeOK, candidateVars
<1>3. elections' = elections \cup
         {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
           evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
  BY DEF StartLeadership
<1>4. MsgsNonGrant /\ currentTerm' = currentTerm /\ votedFor' = votedFor /\ votesGranted' = votesGranted
  BY DEF StartLeadership, MsgsNonGrant, candidateVars
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Good, TypeOK, MsgsNonGrant

LEMMA GBecomeLeader ==
  ASSUME TypeOK, NEW i \in Server, BecomeLeader(i)
  PROVE  Good
<1>1. CASE BecomeLeaderFromCandidate(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)
    BY <1>1 DEF BecomeLeaderFromCandidate
  <2> QED BY <1>1, <2>1, GStartLeadership DEF BecomeLeaderFromCandidate
<1>2. CASE BecomeLeaderFromProleptor(i)
  <2>1. PICK xlog : StartLeadership(i, xlog)
    BY <1>2 DEF BecomeLeaderFromProleptor
  <2> QED BY <1>2, <2>1, GStartLeadership DEF BecomeLeaderFromProleptor
<1> QED BY <1>1, <1>2 DEF BecomeLeader

LEMMA GHandleRVReq ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m)
  PROVE  Good
<1>0. \E r : Reply(r, m) /\ r.msource = i /\ r.mdest = j /\ r.mterm = currentTerm[i] /\ (r.mvoteGranted => votedFor'[i] = j)
  BY DEF HandleRequestVoteRequest, TypeOK
<1>1. MsgsGood
  BY <1>0, GReplyGrant DEF HandleRequestVoteRequest, serverVars
<1>2. votedFor' \in [Server -> Server \cup {Nil}]
  BY DEF HandleRequestVoteRequest, TypeOK
<1>3. \A k \in Server : votedFor'[k] # votedFor[k] => votedFor[k] = Nil
  BY DEF HandleRequestVoteRequest, TypeOK
<1>4. UNCHANGED <<currentTerm, state, votesGranted, elections>>
  BY DEF HandleRequestVoteRequest, serverVars, candidateVars, leaderVars
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Good, MsgsGood, TypeOK

LEMMA GHandleRLReq ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m)
  PROVE  Good
<1>0. \E r : Reply(r, m) /\ r.msource = i /\ r.mdest = j /\ r.mterm = currentTerm[i] /\ (r.mvoteGranted => votedFor'[i] = j)
  BY DEF HandleRequestLeadershipRequest, TypeOK
<1>1. MsgsGood
  BY <1>0, GReplyGrant DEF HandleRequestLeadershipRequest, serverVars
<1>2. votedFor' \in [Server -> Server \cup {Nil}]
  BY DEF HandleRequestLeadershipRequest, TypeOK
<1>3. \A k \in Server : votedFor'[k] # votedFor[k] => votedFor[k] = Nil
  BY DEF HandleRequestLeadershipRequest, CanVoteForProleptor, TypeOK
<1>4. UNCHANGED <<currentTerm, state, votesGranted, elections>>
  BY DEF HandleRequestLeadershipRequest, serverVars, candidateVars, leaderVars
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Good, MsgsGood, TypeOK

LEMMA GHandleASEReq ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesRequest(i, j, m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain, MsgTypeAssm DEF HandleAppendStageEntriesRequest, Reply, Discard, MsgsNonGrant, MsgOK, IsGrant, TypeOK
<1>2. votedFor' \in [Server -> Server \cup {Nil}]
  BY DEF HandleAppendStageEntriesRequest, TypeOK
<1>3. \A k \in Server : votedFor'[k] # votedFor[k] => votedFor[k] = Nil
  BY DEF HandleAppendStageEntriesRequest, CanVoteForProleptor, TypeOK
<1> QED BY <1>1, <1>2, <1>3 DEF HandleAppendStageEntriesRequest, Good, TypeOK, MsgsNonGrant, MsgOK, IsGrant, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA GHandleRVResp ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, m.mdest = i, m.msource = j,
         HandleRequestVoteResponse(i, j, m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain DEF HandleRequestVoteResponse, Discard, MsgsNonGrant
<1>2. votesGranted' \in [Server -> SUBSET Server]
  BY DEF HandleRequestVoteResponse, TypeOK
<1>3. \A k \in Server : state'[k] # Follower =>
        (votesGranted'[k] = {} \/ (state[k] # Follower /\ currentTerm'[k] = currentTerm[k] /\
          \A l \in votesGranted'[k] : l \in votesGranted[k] \/
             \E m2 \in DOMAIN messages : IsGrant(m2) /\ m2.msource = l /\ m2.mdest = k /\ m2.mterm = currentTerm[k]))
  BY DEF HandleRequestVoteResponse, TypeOK, IsGrant, serverVars
<1>4. UNCHANGED <<currentTerm, votedFor, state, elections>>
  BY DEF HandleRequestVoteResponse, serverVars, leaderVars
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Good, TypeOK, MsgsNonGrant

LEMMA GHandleRLResp ==
  ASSUME TypeOK, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestLeadershipResponse, m.mdest = i, m.msource = j,
         HandleRequestLeadershipResponse(i, j, m)
  PROVE  Good
<1>1. MsgsNonGrant
  BY BagDomain DEF HandleRequestLeadershipResponse, Discard, MsgsNonGrant
<1>2. votesGranted' \in [Server -> SUBSET Server]
  BY DEF HandleRequestLeadershipResponse, TypeOK
<1>3. \A k \in Server : state'[k] # Follower =>
        (votesGranted'[k] = {} \/ (state[k] # Follower /\ currentTerm'[k] = currentTerm[k] /\
          \A l \in votesGranted'[k] : l \in votesGranted[k] \/
             \E m2 \in DOMAIN messages : IsGrant(m2) /\ m2.msource = l /\ m2.mdest = k /\ m2.mterm = currentTerm[k]))
  BY DEF HandleRequestLeadershipResponse, TypeOK, IsGrant, serverVars
<1>4. UNCHANGED <<currentTerm, votedFor, state, elections>>
  BY DEF HandleRequestLeadershipResponse, serverVars, leaderVars
<1> QED BY <1>1, <1>2, <1>3, <1>4 DEF Good, TypeOK, MsgsNonGrant

THEOREM GoodStep == TypeOK /\ PNext => Good
<1> SUFFICES ASSUME TypeOK, PNext PROVE Good  OBVIOUS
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
  BY <1>2, GRestart
<1>3. CASE \E i \in Server : Timeout(i)
  BY <1>3, GTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)
  BY <1>4, GRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)
  BY <1>5, GRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)
  BY <1>6, GBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)
  BY <1>7, GClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)
  BY <1>8, GAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)
  BY <1>9, GAdvanceCommitIndex
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)
  BY <1>10, GAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)
  BY <1>11, GDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)
  BY <1>12, GDrop
<1>13. CASE \E m \in DOMAIN messages : Receive(m)
  <2>1. PICK m \in DOMAIN messages : Receive(m)
    BY <1>13
  <2>2. MsgOK(m)
    BY <2>1 DEF TypeOK
  <2>3. m.mdest \in Server /\ m.msource \in Server
    BY <2>2 DEF MsgOK
  <2>4. Receive(m) <=> (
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => Good
    BY <2>2, <2>3, GUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => Good
    BY <2>3, GHandleRVReq
  <2>7. m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m) => Good
    BY <2>1, <2>3, GHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => Good
    BY <2>3, GDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => Good
    BY <2>3, GHandleRLReq
  <2>10. m.mtype = RequestLeadershipResponse /\ HandleRequestLeadershipResponse(m.mdest, m.msource, m) => Good
    BY <2>1, <2>3, GHandleRLResp
  <2>11. HandleAppendEntriesRequest(m.mdest, m.msource, m) => Good
    BY <2>3, GHandleAEReq
  <2>12. HandleAppendEntriesResponse(m.mdest, m.msource, m) => Good
    BY <2>3, GHandleAEResponse
  <2>13. HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => Good
    BY <2>3, GHandleASEReq
  <2>14. HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => Good
    BY <2>3, GHandleASEResponse
  <2> QED BY <2>1, <2>4, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

THEOREM StepInv == TypeOK /\ Inv /\ PNext => TypeOK' /\ Inv'
BY GoodStep, GoodImpliesInv

THEOREM InvImpliesES == Inv => ElectionSafety
<1> SUFFICES ASSUME Inv, NEW e1 \in elections, NEW e2 \in elections, e1.eterm = e2.eterm
             PROVE  e1.eleader = e2.eleader
    BY DEF ElectionSafety
<1>1. e1.evotes \in Quorum /\ e2.evotes \in Quorum BY DEF Inv
<1>2. PICK j \in e1.evotes \cap e2.evotes : TRUE
    <2>1. e1.evotes \in SUBSET Server /\ e2.evotes \in SUBSET Server
        BY <1>1 DEF Quorum
    <2>2. QED BY <1>1, <2>1, QuorumIntersect
<1>3. <<j, e1.eterm, e1.eleader>> \in vh /\ <<j, e2.eterm, e2.eleader>> \in vh
    BY <1>2 DEF Inv
<1>4. QED BY <1>3 DEF Inv

PSpec == PInit /\ [][PNext]_<<vars, vh>>

\* Lemma 2 (Election Safety): in every reachable state of the specification extended with the history variable vh,
\* the leader of the election of a given term is unique.
THEOREM ElectionSafetyThm == PSpec => []ElectionSafety
<1>1. PInit => TypeOK /\ Inv
  BY InitInv
<1>2. TypeOK /\ Inv /\ [PNext]_<<vars, vh>> => (TypeOK /\ Inv)'
  <2> SUFFICES ASSUME TypeOK, Inv, [PNext]_<<vars, vh>> PROVE (TypeOK /\ Inv)'  OBVIOUS
  <2>1. CASE PNext
    BY <2>1, StepInv
  <2>2. CASE UNCHANGED <<vars, vh>>
    BY <2>2 DEF TypeOK, Inv, vars, serverVars, candidateVars, leaderVars, logVars, stageVars, MsgOK, IsGrant
  <2> QED BY <2>1, <2>2
<1>3. TypeOK /\ Inv => ElectionSafety
  BY InvImpliesES
<1> QED BY <1>1, <1>2, <1>3, PTL DEF PSpec

=============================================================================
