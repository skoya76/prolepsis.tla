------------------------------ MODULE ProlepsisLM6 ------------------------------
(***************************************************************************)
(* Log Matching: the invariant LB is inductive (Lemma 4 (a), (b), (b2)),   *)
(* and Lemma 4 (c) and its corollary follow.                               *)
(***************************************************************************)
EXTENDS ProlepsisLM5

LEMMA NewLogs ==
  ASSUME R10, LB, RNext, NEW i \in Server, NEW l2, l2 = log'[i]
  PROVE  \A x \in 1..Len(l2) : GoodPos(l2, x)'
<1>P. PNext  BY DEF RNext, QNext
<1>PP. \A l \in AL : \A x \in 1..Len(l) : GoodPos(l, x)'  BY Persist
<1>1. LogCases  BY <1>P, LogStep DEF R10, R9, B7
<1>2. DOMAIN log = Server  BY DEF R10, R9, B7, IT, ITb, I0
<1>3. PICK ll : ll = log[i]  OBVIOUS
<1>4. ll \in AL  BY <1>3 DEF AL
<1>5. CASE log'[i] = log[i]
  <2>1. l2 = ll  BY <1>5, <1>3
  <2> SUFFICES ASSUME NEW x \in 1..Len(l2) PROVE GoodPos(l2, x)'  OBVIOUS
  <2>2. GoodPos(ll, x)'  BY <1>4, <2>1, <1>PP
  <2> QED BY <2>1, <2>2, InhPos
<1>6. CASE log'[i] # log[i]
  <2>1. CASE \E i0 \in Server, v \in Value : state[i0] = Leader /\ ClientRequest(i0, v)
    <3>1. PICK i0 \in Server : \E v \in Value : state[i0] = Leader /\ ClientRequest(i0, v)  BY <2>1
    <3>2. PICK v \in Value : state[i0] = Leader /\ ClientRequest(i0, v)  BY <3>1
    <3>3. i = i0
      <4> SUFFICES ASSUME i # i0 PROVE FALSE  OBVIOUS
      <4>1. log' = [log EXCEPT ![i0] = Append(log[i0], [term |-> currentTerm[i0], value |-> v, canonicalized |-> FALSE])]
        BY <3>2, StateAssm DEF ClientRequest
      <4> QED BY <4>1, <1>2, <1>6
    <3> QED BY <3>2, <3>3, NewCR
  <2>2. CASE \E i0 \in Server, j \in Server : \E m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j, m)
    <3>1. PICK i0 \in Server : \E j \in Server : \E m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j, m)  BY <2>2
    <3>2. PICK j \in Server : \E m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j, m)  BY <3>1
    <3>3. PICK m \in DOMAIN messages :
              m.mtype = AppendEntriesRequest /\ m.mdest = i0 /\ HandleAppendEntriesRequest(i0, j, m)  BY <3>2
    <3>4. i = i0
      <4> SUFFICES ASSUME i # i0 PROVE FALSE  OBVIOUS
      <4>1. log' = log \/ \E lg : log' = [log EXCEPT ![i0] = lg]  BY <3>3 DEF HandleAppendEntriesRequest, logVars
      <4> QED BY <4>1, <1>2, <1>6
    <3> QED BY <3>3, <3>4, NewHAER
  <2>3. CASE \E i0 \in Server : BecomeLeader(i0)
    <3>1. PICK i0 \in Server : BecomeLeader(i0)  BY <2>3
    <3>2. i = i0
      <4> SUFFICES ASSUME i # i0 PROVE FALSE  OBVIOUS
      <4>1. log' = log \/ \E lg : log' = [log EXCEPT ![i0] = lg]
        <5>1. CASE BecomeLeaderFromCandidate(i0)
          <6>1. PICK xx : StartLeadership(i0, xx)  BY <5>1 DEF BecomeLeaderFromCandidate
          <6> QED BY <6>1 DEF StartLeadership
        <5>2. CASE BecomeLeaderFromProleptor(i0)
          <6>1. PICK xx : StartLeadership(i0, xx)  BY <5>2 DEF BecomeLeaderFromProleptor
          <6> QED BY <6>1 DEF StartLeadership
        <5> QED BY <3>1, <5>1, <5>2 DEF BecomeLeader
      <4> QED BY <4>1, <1>2, <1>6
    <3>3. CASE BecomeLeaderFromProleptor(i0)
      <4>1. state[i0] = Proleptor  BY <3>3 DEF BecomeLeaderFromProleptor
      <4> QED BY <3>2, <3>3, <4>1, NewProlLog
    <3>4. CASE BecomeLeaderFromCandidate(i0)  BY <3>2, <3>4, NewCandLog
    <3> QED BY <3>1, <3>3, <3>4 DEF BecomeLeader
  <2> QED BY <1>1, <1>6, <2>1, <2>2, <2>3 DEF LogCases
<1> QED BY <1>5, <1>6

THEOREM LBStep ==
  ASSUME R10, LB, RNext
  PROVE  LB'
<1>PP. \A l \in AL : \A x \in 1..Len(l) : GoodPos(l, x)'  BY Persist
<1>1. \A l \in AL' : \A x \in 1..Len(l) : GoodPos(l, x)'
  <2> SUFFICES ASSUME NEW l \in AL', NEW x \in 1..Len(l) PROVE GoodPos(l, x)'  OBVIOUS
  <2>1. CASE l \in AL  BY <2>1, <1>PP
  <2>2. CASE l \notin AL
    <3>1. \E i \in Server : l = log'[i]  BY <2>2 DEF AL, RNext, QNext, PNext, Next
    <3>2. PICK i \in Server : l = log'[i]  BY <3>1
    <3> QED BY <3>2, NewLogs
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1 DEF LB, LA, LBb, LB2, LAone, LBone, LB2one, GoodPos

=============================================================================
