------------------------------ MODULE SLIT ------------------------------
(***************************************************************************)
(* Typing invariant ITN of the full state (logs, stage logs, messages,     *)
(* election records), proved inductive for the history-extended spec       *)
(* PInit / PNext. It includes the structural invariant PF of the stage log (the type of stage sequences, prefixes, *)
(* and consistency with messages). K3, K4 and K7 of Fact B in the old version become trivial because *)
(* stage entries are sequences.                                    *)
(***************************************************************************)
EXTENDS SLTypes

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

SetS == [baseIndex : Nat, baseTerm : Nat, values : Seq(Value)]

\* a is a prefix of b (if it is not empty, base is also the same).
Ext(a, b) == /\ Len(a.values) <= Len(b.values)
             /\ \A k \in 1..Len(a.values) : a.values[k] = b.values[k]
             /\ Len(a.values) > 0 => a.baseIndex = b.baseIndex /\ a.baseTerm = b.baseTerm
Ne(a) == Len(a.values) > 0

ASEMsg(m) == /\ m.mentry \in [term : Nat, seq : Nat, baseIndex : Nat, baseTerm : Nat, value : Value]
             /\ m.mentry.term = m.mterm
             /\ ProleptorOf(m.mterm) = m.msource
             /\ m.mdest # m.msource
             /\ 1 <= m.mentry.seq
             /\ m.mentry.seq <= Len(stageLog[m.msource][m.mterm].values)
             /\ m.mentry.value = stageLog[m.msource][m.mterm].values[m.mentry.seq]
             /\ m.mentry.baseIndex = stageLog[m.msource][m.mterm].baseIndex
             /\ m.mentry.baseTerm = stageLog[m.msource][m.mterm].baseTerm

RVMsg(m) == /\ m.mstageLog \in [Nat -> SetS]
            /\ \A u \in Nat : Ne(m.mstageLog[u]) =>
                  /\ u < m.mterm
                  /\ ProleptorOf(u) \in Server /\ ProleptorOf(u) # m.msource
                  /\ Ext(m.mstageLog[u], stageLog[ProleptorOf(u)][u])
                  /\ Ext(m.mstageLog[u], stageLog[m.msource][u])

PFa == /\ stageLog \in [Server -> [Nat -> SetS]]
       /\ voterStageLog \in [Server -> [Server -> [Nat -> SetS]]]
       /\ stageMatchSeq \in [Server -> [Server -> Nat]]
PFb == \A i \in Server : \A u \in Nat : u > currentTerm[i] => stageLog[i][u].values = << >>
PFc == \A i \in Server : \A u \in Nat : Ne(stageLog[i][u]) =>
          /\ ProleptorOf(u) \in Server
          /\ Ext(stageLog[i][u], stageLog[ProleptorOf(u)][u])
PFd == \A i \in Server : state[i] = Proleptor => ProleptorOf(currentTerm[i]) = i
PFe == \A p \in Server : (state[p] = Proleptor /\ Ne(stageLog[p][currentTerm[p]])) =>
          /\ stageLog[p][currentTerm[p]].baseIndex = Len(log[p])
          /\ stageLog[p][currentTerm[p]].baseTerm = LastTerm(log[p])
PFf == \A m \in DOMAIN messages : m.mtype = AppendStageEntriesRequest => ASEMsg(m)
PFg == \A m \in DOMAIN messages : m.mtype = AppendStageEntriesResponse => m.mmatchSeq \in Nat
PFh == \A m \in DOMAIN messages : m.mtype = RequestVoteResponse => RVMsg(m)
PFj == \E B \in Nat : \A i \in Server : \A u \in Nat : Ne(stageLog[i][u]) =>
          u <= B /\ Len(stageLog[i][u].values) <= B /\ stageLog[i][u].baseIndex <= B
PFi == \A i \in Server : \A j \in Server : \A u \in Nat : Ne(voterStageLog[i][j][u]) =>
          /\ ProleptorOf(u) \in Server
          /\ Ext(voterStageLog[i][j][u], stageLog[ProleptorOf(u)][u])

PF == PFa /\ PFb /\ PFc /\ PFd /\ PFe /\ PFf /\ PFg /\ PFh /\ PFi /\ PFj

LEMMA EmptyStageS == EmptyStage \in SetS
<1>1. << >> \in Seq(Value)  OBVIOUS
<1> QED BY <1>1 DEF EmptyStage, SetS

LEMMA SetSFacts ==
  ASSUME NEW a \in SetS
  PROVE  /\ Len(a.values) \in Nat
         /\ a.values \in Seq(Value)
         /\ \A k \in 1..Len(a.values) : a.values[k] \in Value
         /\ DOMAIN a.values = 1..Len(a.values)
<1>1. a.values \in Seq(Value)  BY DEF SetS
<1> QED BY <1>1, LenProperties, ElementOfSeq

LEMMA ExtRefl == ASSUME NEW a \in SetS PROVE Ext(a, a)
BY SetSFacts DEF Ext

LEMMA ExtTrans ==
  ASSUME NEW a \in SetS, NEW b \in SetS, NEW c \in SetS, Ext(a, b), Ext(b, c)
  PROVE  Ext(a, c)
<1>1. Len(a.values) \in Nat /\ Len(b.values) \in Nat /\ Len(c.values) \in Nat  BY SetSFacts
<1>2. Len(a.values) <= Len(c.values)  BY <1>1 DEF Ext
<1>3. \A k \in 1..Len(a.values) : a.values[k] = c.values[k]
  <2> SUFFICES ASSUME NEW k \in 1..Len(a.values) PROVE a.values[k] = c.values[k]  OBVIOUS
  <2>1. k \in 1..Len(b.values)  BY <1>1 DEF Ext
  <2> QED BY <2>1 DEF Ext
<1>4. Len(a.values) > 0 => Len(b.values) > 0  BY <1>1 DEF Ext
<1> QED BY <1>2, <1>3, <1>4 DEF Ext

LEMMA SingleSeq ==
  ASSUME NEW v \in Value
  PROVE  /\ << v >> \in Seq(Value) /\ Len(<< v >>) = 1 /\ << v >>[1] = v
<1>1. << v >> \in Seq(Value)  OBVIOUS
<1> QED BY <1>1

LEMMA AppendStep ==
  ASSUME NEW a \in SetS, NEW v \in Value, NEW b1 \in Nat, NEW b2 \in Nat,
         Len(a.values) > 0 => a.baseIndex = b1 /\ a.baseTerm = b2
  PROVE  LET new == [baseIndex |-> b1, baseTerm |-> b2, values |-> Append(a.values, v)]
         IN /\ new \in SetS
            /\ Ext(a, new)
            /\ Len(new.values) = Len(a.values) + 1
            /\ new.values[Len(a.values) + 1] = v
            /\ \A k \in 1..Len(a.values) : new.values[k] = a.values[k]
<1> DEFINE new == [baseIndex |-> b1, baseTerm |-> b2, values |-> Append(a.values, v)]
<1>1. a.values \in Seq(Value) /\ Len(a.values) \in Nat  BY SetSFacts
<1>2. Append(a.values, v) \in Seq(Value)  BY <1>1, AppendProperties
<1>3. Len(Append(a.values, v)) = Len(a.values) + 1  BY <1>1, AppendProperties
<1>4. \A k \in 1..Len(a.values) : Append(a.values, v)[k] = a.values[k]  BY <1>1, AppendProperties
<1>5. Append(a.values, v)[Len(a.values) + 1] = v  BY <1>1, AppendProperties
<1>6. new \in SetS  BY <1>2 DEF SetS
<1>7. Ext(a, new)  BY <1>1, <1>3, <1>4 DEF Ext
<1> QED BY <1>3, <1>4, <1>5, <1>6, <1>7

\* Steps in which stageLog grows monotonically
Grow == \A i \in Server : \A u \in Nat : stageLog'[i][u] \in SetS /\ Ext(stageLog[i][u], stageLog'[i][u])

LEMMA GrowUnchanged ==
  ASSUME PFa, stageLog' = stageLog
  PROVE  Grow
BY ExtRefl DEF PFa, Grow

\* In a growing step, the items that already exist are preserved.
LEMMA OldStable ==
  ASSUME TypeOK, PF, Grow
  PROVE  /\ \A m \in DOMAIN messages : m.mtype = AppendStageEntriesRequest => ASEMsg(m)'
         /\ \A m \in DOMAIN messages : m.mtype = RequestVoteResponse => RVMsg(m)'
         /\ \A i \in Server : \A u \in Nat : stageLog'[i][u] = stageLog[i][u] =>
               (Ne(stageLog[i][u]) =>
                  /\ ProleptorOf(u) \in Server
                  /\ Ext(stageLog'[i][u], stageLog'[ProleptorOf(u)][u]))
         /\ \A i \in Server : \A j \in Server : \A u \in Nat :
               (Ne(voterStageLog[i][j][u]) =>
                  /\ ProleptorOf(u) \in Server
                  /\ Ext(voterStageLog[i][j][u], stageLog'[ProleptorOf(u)][u]))
<1>0. PFa /\ PFc /\ PFf /\ PFh /\ PFi  BY DEF PF
<1>1. \A m \in DOMAIN messages : m.mtype = AppendStageEntriesRequest => ASEMsg(m)'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages, m.mtype = AppendStageEntriesRequest
               PROVE  ASEMsg(m)'
    OBVIOUS
  <2>1. ASEMsg(m)  BY <1>0 DEF PFf
  <2>2. m.msource \in Server /\ m.mterm \in Nat  BY DEF TypeOK, MsgOK
  <2>3. stageLog[m.msource][m.mterm] \in SetS /\ stageLog'[m.msource][m.mterm] \in SetS
        /\ Ext(stageLog[m.msource][m.mterm], stageLog'[m.msource][m.mterm])
    BY <2>2, <1>0 DEF PFa, Grow
  <2>4. Len(stageLog[m.msource][m.mterm].values) \in Nat /\ Len(stageLog'[m.msource][m.mterm].values) \in Nat
    BY <2>3, SetSFacts
  <2>5. m.mentry.seq \in 1..Len(stageLog[m.msource][m.mterm].values)  BY <2>1, <2>4 DEF ASEMsg
  <2>6. Len(stageLog[m.msource][m.mterm].values) > 0  BY <2>5, <2>4
  <2> QED BY <2>1, <2>3, <2>4, <2>5, <2>6 DEF ASEMsg, Ext
<1>2. \A m \in DOMAIN messages : m.mtype = RequestVoteResponse => RVMsg(m)'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages, m.mtype = RequestVoteResponse
               PROVE  RVMsg(m)'
    OBVIOUS
  <2>1. RVMsg(m)  BY <1>0 DEF PFh
  <2> SUFFICES ASSUME NEW u \in Nat, Ne(m.mstageLog[u])
               PROVE  /\ u < m.mterm
                      /\ ProleptorOf(u) \in Server /\ ProleptorOf(u) # m.msource
                      /\ Ext(m.mstageLog[u], stageLog'[ProleptorOf(u)][u])
                      /\ Ext(m.mstageLog[u], stageLog'[m.msource][u])
    BY <2>1 DEF RVMsg
  <2>2. m.msource \in Server /\ ProleptorOf(u) \in Server  BY <2>1 DEF TypeOK, MsgOK, RVMsg
  <2>3. m.mstageLog[u] \in SetS  BY <2>1 DEF RVMsg
  <2>4. stageLog[ProleptorOf(u)][u] \in SetS /\ stageLog'[ProleptorOf(u)][u] \in SetS
        /\ stageLog[m.msource][u] \in SetS /\ stageLog'[m.msource][u] \in SetS
        /\ Ext(stageLog[ProleptorOf(u)][u], stageLog'[ProleptorOf(u)][u])
        /\ Ext(stageLog[m.msource][u], stageLog'[m.msource][u])
    BY <2>2, <1>0 DEF PFa, Grow
  <2>5. Ext(m.mstageLog[u], stageLog'[ProleptorOf(u)][u])  BY <2>1, <2>3, <2>4, ExtTrans DEF RVMsg
  <2>6. Ext(m.mstageLog[u], stageLog'[m.msource][u])  BY <2>1, <2>3, <2>4, ExtTrans DEF RVMsg
  <2> QED BY <2>1, <2>5, <2>6 DEF RVMsg
<1>3. \A i \in Server : \A u \in Nat : stageLog'[i][u] = stageLog[i][u] =>
               (Ne(stageLog[i][u]) =>
                  /\ ProleptorOf(u) \in Server
                  /\ Ext(stageLog'[i][u], stageLog'[ProleptorOf(u)][u]))
  <2> SUFFICES ASSUME NEW i \in Server, NEW u \in Nat, stageLog'[i][u] = stageLog[i][u], Ne(stageLog[i][u])
               PROVE  ProleptorOf(u) \in Server /\ Ext(stageLog'[i][u], stageLog'[ProleptorOf(u)][u])
    OBVIOUS
  <2>1. ProleptorOf(u) \in Server /\ Ext(stageLog[i][u], stageLog[ProleptorOf(u)][u])  BY <1>0 DEF PFc
  <2>2. stageLog[i][u] \in SetS /\ stageLog[ProleptorOf(u)][u] \in SetS /\ stageLog'[ProleptorOf(u)][u] \in SetS
        /\ Ext(stageLog[ProleptorOf(u)][u], stageLog'[ProleptorOf(u)][u])
    BY <2>1, <1>0 DEF PFa, Grow
  <2>3. Ext(stageLog[i][u], stageLog'[ProleptorOf(u)][u])  BY <2>1, <2>2, ExtTrans
  <2> QED BY <2>1, <2>3
<1>4. \A i \in Server : \A j \in Server : \A u \in Nat :
         (Ne(voterStageLog[i][j][u]) =>
            /\ ProleptorOf(u) \in Server
            /\ Ext(voterStageLog[i][j][u], stageLog'[ProleptorOf(u)][u]))
  <2> SUFFICES ASSUME NEW i \in Server, NEW j \in Server, NEW u \in Nat, Ne(voterStageLog[i][j][u])
               PROVE  ProleptorOf(u) \in Server /\ Ext(voterStageLog[i][j][u], stageLog'[ProleptorOf(u)][u])
    OBVIOUS
  <2>1. ProleptorOf(u) \in Server /\ Ext(voterStageLog[i][j][u], stageLog[ProleptorOf(u)][u])  BY <1>0 DEF PFi
  <2>2. voterStageLog[i][j][u] \in SetS /\ stageLog[ProleptorOf(u)][u] \in SetS /\ stageLog'[ProleptorOf(u)][u] \in SetS
        /\ Ext(stageLog[ProleptorOf(u)][u], stageLog'[ProleptorOf(u)][u])
    BY <2>1, <1>0 DEF PFa, Grow
  <2> QED BY <2>1, <2>2, ExtTrans
<1> QED BY <1>1, <1>2, <1>3, <1>4



-----------------------------------------------------------------------------
(* Preservation of PF in one step *)

\* Conditions on newly sent messages
NewOK(m) == /\ m.mtype = AppendStageEntriesRequest => ASEMsg(m)'
            /\ m.mtype = AppendStageEntriesResponse => m.mmatchSeq \in Nat
            /\ m.mtype = RequestVoteResponse => RVMsg(m)'

\* Steps in which the stage log does not change and the movement of term and state is limited
FrameHyp0 ==
  /\ stageLog' = stageLog
  /\ voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]
  /\ stageMatchSeq' \in [Server -> [Server -> Nat]]
  /\ \A i \in Server : currentTerm'[i] >= currentTerm[i]
  /\ \A p \in Server : state'[p] = Proleptor =>
        \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
        \/ currentTerm'[p] > currentTerm[p] /\ ProleptorOf(currentTerm'[p]) = p

LEMMA PFCore ==
  ASSUME TypeOK, TypeOK', PF, FrameHyp0
  PROVE  PFa' /\ PFb' /\ PFc' /\ PFd' /\ PFe' /\ PFj'
<1>0. PFa /\ PFb /\ PFc /\ PFd /\ PFe /\ PFj  BY DEF PF
<1>1. Grow  BY <1>0, GrowUnchanged DEF FrameHyp0
<1>2. PFa'  BY <1>0 DEF FrameHyp0, PFa
<1>3. PFb'
  <2> SUFFICES ASSUME NEW i \in Server, NEW u \in Nat, u > currentTerm'[i]
               PROVE  stageLog'[i][u].values = << >>
    BY DEF PFb
  <2>1. currentTerm[i] \in Nat /\ currentTerm'[i] \in Nat  BY DEF TypeOK
  <2>2. u > currentTerm[i]  BY <2>1 DEF FrameHyp0
  <2> QED BY <2>2, <1>0 DEF FrameHyp0, PFb
<1>4. PFc'
  <2> SUFFICES ASSUME NEW i \in Server, NEW u \in Nat, Ne(stageLog'[i][u])
               PROVE  ProleptorOf(u) \in Server /\ Ext(stageLog'[i][u], stageLog'[ProleptorOf(u)][u])
    BY DEF PFc
  <2>1. stageLog'[i][u] = stageLog[i][u]  BY DEF FrameHyp0
  <2> QED BY <2>1, <1>1, OldStable, <1>0
<1>5. PFd'
  <2> SUFFICES ASSUME NEW i \in Server, state'[i] = Proleptor
               PROVE  ProleptorOf(currentTerm'[i]) = i
    BY DEF PFd
  <2> QED BY <1>0 DEF FrameHyp0, PFd
<1>6. PFe'
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor, Ne(stageLog'[p][currentTerm'[p]])
               PROVE  /\ stageLog'[p][currentTerm'[p]].baseIndex = Len(log'[p])
                      /\ stageLog'[p][currentTerm'[p]].baseTerm = LastTerm(log'[p])
    BY DEF PFe
  <2>1. currentTerm'[p] \in Nat /\ currentTerm[p] \in Nat  BY DEF TypeOK
  <2>2. CASE state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    BY <2>2, <1>0 DEF FrameHyp0, PFe
  <2>3. CASE currentTerm'[p] > currentTerm[p] /\ ProleptorOf(currentTerm'[p]) = p
    <3>1. stageLog[p][currentTerm'[p]].values = << >>  BY <2>1, <2>3, <1>0 DEF PFb
    <3> QED BY <3>1, <2>1 DEF FrameHyp0, Ne
  <2> QED BY <2>2, <2>3 DEF FrameHyp0
<1>7. PFj'  BY <1>0 DEF FrameHyp0, PFj
<1> QED BY <1>2, <1>3, <1>4, <1>5, <1>6, <1>7

LEMMA PFMsgs ==
  ASSUME TypeOK, PF, Grow, \A m \in DOMAIN messages' : m \in DOMAIN messages \/ NewOK(m)
  PROVE  PFf' /\ PFg' /\ PFh'
<1>0. PFg  BY DEF PF
<1>1. PFf'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendStageEntriesRequest
               PROVE  ASEMsg(m)'
    BY DEF PFf
  <2>1. CASE m \in DOMAIN messages  BY <2>1, OldStable
  <2>2. CASE NewOK(m)  BY <2>2 DEF NewOK
  <2> QED BY <2>1, <2>2
<1>2. PFg'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = AppendStageEntriesResponse
               PROVE  m.mmatchSeq \in Nat
    BY DEF PFg
  <2>1. CASE m \in DOMAIN messages  BY <2>1, <1>0 DEF PFg
  <2>2. CASE NewOK(m)  BY <2>2 DEF NewOK
  <2> QED BY <2>1, <2>2
<1>3. PFh'
  <2> SUFFICES ASSUME NEW m \in DOMAIN messages', m.mtype = RequestVoteResponse
               PROVE  RVMsg(m)'
    BY DEF PFh
  <2>1. CASE m \in DOMAIN messages  BY <2>1, OldStable
  <2>2. CASE NewOK(m)  BY <2>2 DEF NewOK
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3

\* Preservation of voterStageLog: a changed item is a copy of the stage sequence of a response message.
LEMMA PFiStep ==
  ASSUME TypeOK, PF, Grow,
         voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]],
         \A a \in Server : \A b \in Server : \A u \in Nat :
            Ne(voterStageLog'[a][b][u]) =>
               \/ voterStageLog'[a][b][u] = voterStageLog[a][b][u]
               \/ \E m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ voterStageLog'[a][b][u] = m.mstageLog[u]
  PROVE  PFi'
<1>0. PFa /\ PFh /\ PFi  BY DEF PF
<1> SUFFICES ASSUME NEW i \in Server, NEW j \in Server, NEW u \in Nat, Ne(voterStageLog'[i][j][u])
             PROVE  ProleptorOf(u) \in Server /\ Ext(voterStageLog'[i][j][u], stageLog'[ProleptorOf(u)][u])
  BY DEF PFi
<1>1. CASE voterStageLog'[i][j][u] = voterStageLog[i][j][u]
  <2>1. Ne(voterStageLog[i][j][u])  BY <1>1
  <2> QED BY <1>1, <2>1, <1>0, OldStable DEF PFi
<1>2. CASE \E m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ voterStageLog'[i][j][u] = m.mstageLog[u]
  <2>1. PICK m \in DOMAIN messages : m.mtype = RequestVoteResponse /\ voterStageLog'[i][j][u] = m.mstageLog[u]  BY <1>2
  <2>2. RVMsg(m)'  BY <2>1, OldStable, <1>0
  <2>3. Ne(m.mstageLog[u])  BY <2>1
  <2> QED BY <2>1, <2>2, <2>3 DEF RVMsg
<1> QED BY <1>1, <1>2

\* Skeleton-only actions (unrelated to stage)
NSN == \A m \in DOMAIN messages' :
          m \in DOMAIN messages \/ m.mtype \notin {RequestVoteResponse, AppendStageEntriesRequest, AppendStageEntriesResponse}

LEMMA PFFrame ==
  ASSUME TypeOK, TypeOK', PF, FrameHyp0, NSN,
         \A a \in Server : \A b \in Server : \A u \in Nat :
            Ne(voterStageLog'[a][b][u]) => voterStageLog'[a][b][u] = voterStageLog[a][b][u]
  PROVE  PF'
<1>1. Grow  BY GrowUnchanged DEF PF, FrameHyp0
<1>2. PFa' /\ PFb' /\ PFc' /\ PFd' /\ PFe' /\ PFj'  BY PFCore
<1>3. PFf' /\ PFg' /\ PFh'
  <2>1. \A m \in DOMAIN messages' : m \in DOMAIN messages \/ NewOK(m)
    BY MsgDistinct DEF NSN, NewOK
  <2> QED BY <1>1, <2>1, PFMsgs
<1>4. PFi'  BY <1>1, PFiStep DEF FrameHyp0
<1> QED BY <1>2, <1>3, <1>4 DEF PF

-----------------------------------------------------------------------------
(* Types on the log side (the part independent of stage) *)

LMTy(m) ==
  /\ m.msource \in Server
  /\ m.mtype = AppendEntriesRequest =>
       Typed(m.mentries) /\ Typed(m.mlog) /\ m.mprevLogIndex \in Nat
  /\ m.mtype = AppendEntriesResponse => m.mmatchIndex \in Nat

L0 == /\ DOMAIN log = Server
      /\ nextIndex \in [Server -> [Server -> Nat]]
L1 == \A i \in Server : Typed(log[i])
L2 == \A i, j \in Server : nextIndex[i][j] >= 1
L6 == \A m \in DOMAIN messages : LMTy(m)
L7 == \A e \in elections : e.eterm \in Nat /\ e.eleader \in Server /\ Typed(e.elog)
LP == L0 /\ L1 /\ L2 /\ L6 /\ L7
ITN == LP /\ PF

LEMMA TypedLastTerm ==
  ASSUME NEW l, Typed(l)
  PROVE  LastTerm(l) \in Nat
<1>1. Len(l) \in Nat  BY TypedLen
<1>2. CASE Len(l) = 0  BY <1>2 DEF LastTerm
<1>3. CASE Len(l) # 0
  <2>1. Len(l) \in 1..Len(l)  BY <1>1, <1>3
  <2>2. Ent(l[Len(l)])  BY <2>1 DEF Typed
  <2> QED BY <2>2, <1>3 DEF LastTerm, Ent
<1> QED BY <1>2, <1>3

-----------------------------------------------------------------------------
(* Actions that change the stage log *)

\* ClientRequest (proleptor): extend the sequence by one.
LEMMA PFCreate ==
  ASSUME TypeOK, TypeOK', L1, PF,
         NEW i \in Server, NEW v \in Value, state[i] = Proleptor, votedFor[i] = i, ClientRequest(i, v)
  PROVE  PF'
<1> DEFINE u == currentTerm[i]
<1> DEFINE s == stageLog[i][u]
<1> DEFINE new == IF s.values = << >>
                  THEN [baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), values |-> << v >>]
                  ELSE [s EXCEPT !.values = Append(s.values, v)]
<1>0. PFa /\ PFb /\ PFc /\ PFd /\ PFe /\ PFj /\ PFi  BY DEF PF
<1>1. /\ stageLog' = [stageLog EXCEPT ![i][u] = new]
      /\ UNCHANGED <<messages, state, currentTerm, votedFor, log, voterStageLog, stageMatchSeq>>
  BY StateAssm DEF ClientRequest, serverVars, candidateVars, leaderVars, logVars
<1>2. u \in Nat /\ s \in SetS /\ ProleptorOf(u) = i /\ Typed(log[i])
  BY <1>0 DEF TypeOK, PFa, PFd, L1
<1>3. Len(log[i]) \in Nat /\ LastTerm(log[i]) \in Nat /\ Len(s.values) \in Nat
  BY <1>2, TypedLen, TypedLastTerm, SetSFacts
<1>4. new \in SetS /\ Ext(s, new) /\ Len(new.values) = Len(s.values) + 1
      /\ new.baseIndex = Len(log[i]) /\ new.baseTerm = LastTerm(log[i])
  <2>1. CASE s.values = << >>
    <3>1. new = [baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), values |-> << v >>]  BY <2>1
    <3>2. << v >> \in Seq(Value) /\ Len(<< v >>) = 1  BY SingleSeq
    <3>3. new \in SetS  BY <3>1, <3>2, <1>3 DEF SetS
    <3>4. Len(s.values) = 0  BY <2>1
    <3> QED BY <3>1, <3>2, <3>3, <3>4, <1>3 DEF Ext
  <2>2. CASE s.values # << >>
    <3>1. Len(s.values) > 0  BY <2>2, <1>3, EmptySeq, SetSFacts, <1>2
    <3>2. s.baseIndex = Len(log[i]) /\ s.baseTerm = LastTerm(log[i])
      BY <3>1, <1>0, <1>1 DEF PFe, Ne
    <3>3. new = [baseIndex |-> s.baseIndex, baseTerm |-> s.baseTerm, values |-> Append(s.values, v)]
      BY <2>2, <1>2 DEF SetS
    <3>4. s.baseIndex \in Nat /\ s.baseTerm \in Nat  BY <1>2 DEF SetS
    <3>5. new \in SetS /\ Ext(s, new) /\ Len(new.values) = Len(s.values) + 1
      BY <3>3, <3>4, <1>2, AppendStep, <3>1, SMT
    <3> QED BY <3>2, <3>3, <3>5
  <2> QED BY <2>1, <2>2
<1>5. \A a \in Server : \A w \in Nat : stageLog'[a][w] = IF a = i /\ w = u THEN new ELSE stageLog[a][w]
  BY <1>1, <1>0 DEF PFa
<1>6. Grow
  <2> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat
               PROVE  stageLog'[a][w] \in SetS /\ Ext(stageLog[a][w], stageLog'[a][w])
    BY DEF Grow
  <2>1. CASE a = i /\ w = u  BY <2>1, <1>5, <1>4
  <2>2. CASE ~(a = i /\ w = u)
    <3>1. stageLog[a][w] \in SetS  BY <1>0 DEF PFa
    <3> QED BY <2>2, <1>5, <3>1, ExtRefl
  <2> QED BY <2>1, <2>2
<1>7. PFa'  BY <1>0, <1>1, <1>6 DEF PFa, Grow
<1>8. PFb'
  <2> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat, w > currentTerm'[a]
               PROVE  stageLog'[a][w].values = << >>
    BY DEF PFb
  <2>1. currentTerm' = currentTerm  BY <1>1
  <2>2. ~(a = i /\ w = u)  BY <2>1, <1>2
  <2> QED BY <2>1, <2>2, <1>5, <1>0 DEF PFb
<1>9. PFc'
  <2> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat, Ne(stageLog'[a][w])
               PROVE  ProleptorOf(w) \in Server /\ Ext(stageLog'[a][w], stageLog'[ProleptorOf(w)][w])
    BY DEF PFc
  <2>1. CASE a = i /\ w = u
    <3>1. ProleptorOf(w) = i  BY <2>1, <1>2
    <3>2. stageLog'[i][u] \in SetS  BY <1>6, <1>2 DEF Grow
    <3>3. stageLog'[ProleptorOf(w)][w] = stageLog'[a][w]  BY <2>1, <3>1
    <3> QED BY <3>1, <3>2, <3>3, <2>1, ExtRefl
  <2>2. CASE ~(a = i /\ w = u)
    <3>1. stageLog'[a][w] = stageLog[a][w]  BY <2>2, <1>5
    <3> QED BY <3>1, <1>6, OldStable, <1>0
  <2> QED BY <2>1, <2>2
<1>10. PFd'  BY <1>1, <1>0 DEF PFd
<1>11. PFe'
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor, Ne(stageLog'[p][currentTerm'[p]])
               PROVE  /\ stageLog'[p][currentTerm'[p]].baseIndex = Len(log'[p])
                      /\ stageLog'[p][currentTerm'[p]].baseTerm = LastTerm(log'[p])
    BY DEF PFe
  <2>1. state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]  BY <1>1
  <2>2. CASE p = i
    <3>1. stageLog'[p][currentTerm'[p]] = new  BY <2>2, <2>1, <1>5, <1>2
    <3> QED BY <3>1, <2>2, <2>1, <1>4
  <2>3. CASE p # i
    <3>1. stageLog'[p][currentTerm'[p]] = stageLog[p][currentTerm[p]]
      BY <2>3, <2>1, <1>5, <1>0, <1>2 DEF PFa, TypeOK
    <3>2. Ne(stageLog[p][currentTerm[p]])  BY <3>1
    <3>3. stageLog[p][currentTerm[p]].baseIndex = Len(log[p]) /\ stageLog[p][currentTerm[p]].baseTerm = LastTerm(log[p])
      BY <3>2, <2>1, <1>0 DEF PFe
    <3> QED BY <3>1, <3>3, <2>1
  <2> QED BY <2>2, <2>3
<1>12. PFj'
  <2>1. PICK B \in Nat : \A a \in Server : \A w \in Nat : Ne(stageLog[a][w]) =>
          w <= B /\ Len(stageLog[a][w].values) <= B /\ stageLog[a][w].baseIndex <= B
    BY <1>0 DEF PFj
  <2> DEFINE B2 == B + u + Len(log[i]) + Len(s.values) + 1
  <2>2. B2 \in Nat /\ B2 >= B /\ B2 >= u /\ B2 >= Len(log[i]) /\ B2 >= Len(s.values) + 1
    BY <1>2, <1>3, <2>1, SMT DEF B2
  <2>3. \A a \in Server : \A w \in Nat : Ne(stageLog'[a][w]) =>
          w <= B2 /\ Len(stageLog'[a][w].values) <= B2 /\ stageLog'[a][w].baseIndex <= B2
    <3> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat, Ne(stageLog'[a][w])
                 PROVE  w <= B2 /\ Len(stageLog'[a][w].values) <= B2 /\ stageLog'[a][w].baseIndex <= B2
      OBVIOUS
    <3>1. CASE a = i /\ w = u
      BY <3>1, <1>5, <1>4, <2>2, <1>3
    <3>2. CASE ~(a = i /\ w = u)
      <4>1. stageLog'[a][w] = stageLog[a][w]  BY <3>2, <1>5
      <4>2. w <= B /\ Len(stageLog[a][w].values) <= B /\ stageLog[a][w].baseIndex <= B  BY <4>1, <2>1 DEF Ne
      <4>3. stageLog[a][w] \in SetS  BY <1>0 DEF PFa
      <4>4. w \in Nat /\ Len(stageLog[a][w].values) \in Nat /\ stageLog[a][w].baseIndex \in Nat
        BY <4>3, SetSFacts DEF SetS
      <4> QED BY <4>1, <4>2, <4>4, <2>2, SMT
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3 DEF PFj
<1>13. PFi'
  <2>1. voterStageLog' = voterStageLog  BY <1>1
  <2>2. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]  BY <2>1, <1>0 DEF PFa
  <2>3. \A a \in Server : \A b \in Server : \A w \in Nat :
           Ne(voterStageLog'[a][b][w]) => voterStageLog'[a][b][w] = voterStageLog[a][b][w]
    BY <2>1
  <2> QED BY <1>6, <2>2, <2>3, PFiStep
<1>14. PFf' /\ PFg' /\ PFh'
  <2>1. \A m \in DOMAIN messages' : m \in DOMAIN messages \/ NewOK(m)  BY <1>1
  <2> QED BY <1>6, <2>1, PFMsgs
<1> QED BY <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13, <1>14 DEF PF

\* AppendStageEntries: send the k-th entry of the sequence.
LEMMA PFAppendSE ==
  ASSUME TypeOK, TypeOK', PF, NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)
  PROVE  PF'
<1> DEFINE u == currentTerm[i]
<1> DEFINE s == stageLog[i][u]
<1> DEFINE k == stageMatchSeq[i][j] + 1
<1>0. PFa /\ PFd  BY DEF PF
<1>1. PICK m : /\ Send(m) /\ m.mtype = AppendStageEntriesRequest /\ m.msource = i /\ m.mdest = j
               /\ m.mterm = u
               /\ m.mentry = [term |-> u, seq |-> k, baseIndex |-> s.baseIndex, baseTerm |-> s.baseTerm,
                              value |-> s.values[k]]
  BY DEF AppendStageEntries
<1>2. state[i] = Proleptor /\ i # j /\ k <= Len(s.values)  BY DEF AppendStageEntries
<1>3. UNCHANGED <<serverVars, candidateVars, leaderVars, logVars, stageVars>>
  BY DEF AppendStageEntries
<1>4. stageLog' = stageLog /\ voterStageLog' = voterStageLog /\ stageMatchSeq' = stageMatchSeq
      /\ currentTerm' = currentTerm /\ state' = state /\ log' = log
  BY <1>3 DEF serverVars, candidateVars, leaderVars, logVars, stageVars
<1>5. FrameHyp0
  <2>1. \A p \in Server : state'[p] = Proleptor => state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    BY <1>4
  <2>2. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <1>4 DEF TypeOK
  <2> QED BY <1>4, <1>0, <2>1, <2>2 DEF FrameHyp0, PFa
<1>6. Grow  BY <1>4, <1>0, GrowUnchanged DEF PFa
<1>7. PFa' /\ PFb' /\ PFc' /\ PFd' /\ PFe' /\ PFj'  BY <1>5, PFCore
<1>8. PFi'
  <2>1. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]  BY <1>4, <1>0 DEF PFa
  <2> QED BY <1>6, <1>4, <2>1, PFiStep
<1>9. \A m2 \in DOMAIN messages' : m2 \in DOMAIN messages \/ NewOK(m2)
  <2> SUFFICES ASSUME NEW m2 \in DOMAIN messages', m2 \notin DOMAIN messages
               PROVE  NewOK(m2)
    OBVIOUS
  <2>1. m2 = m  BY <1>1, SendDomain
  <2>2. u \in Nat /\ s \in SetS /\ ProleptorOf(u) = i /\ k \in Nat
    BY <1>0, <1>2 DEF TypeOK, PFa, PFd
  <2>3. Len(s.values) \in Nat /\ \A q \in 1..Len(s.values) : s.values[q] \in Value  BY <2>2, SetSFacts
  <2>4. k \in 1..Len(s.values)
    <3>1. stageMatchSeq[i][j] \in Nat  BY <1>0 DEF PFa
    <3> QED BY <2>3, <1>2, <3>1, SMT
  <2>5. m.mentry \in [term : Nat, seq : Nat, baseIndex : Nat, baseTerm : Nat, value : Value]
    BY <1>1, <2>2, <2>3, <2>4 DEF SetS
  <2>6. ASEMsg(m)'
    BY <1>1, <1>2, <1>4, <2>2, <2>3, <2>4, <2>5 DEF ASEMsg
  <2> QED BY <2>1, <2>6, MsgDistinct, <1>1 DEF NewOK
<1>10. PFf' /\ PFg' /\ PFh'  BY <1>6, <1>9, PFMsgs
<1> QED BY <1>7, <1>8, <1>10 DEF PF

\* HandleRequestVoteRequest: report the sequences of past terms.
LEMMA PFHRVReq ==
  ASSUME TypeOK, TypeOK', PF, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, HandleRequestVoteRequest(i, j, m)
  PROVE  PF'
<1>0. PFa /\ PFc  BY DEF PF
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse /\ r.msource = i /\ r.mterm = currentTerm[i]
               /\ r.mstageLog = PastStageLog(i, m.mterm) /\ m.mterm <= currentTerm[i]
  BY DEF HandleRequestVoteRequest
<1>2. UNCHANGED <<state, currentTerm, candidateVars, leaderVars, logVars, stageVars>>
  BY DEF HandleRequestVoteRequest
<1>3. stageLog' = stageLog /\ voterStageLog' = voterStageLog /\ stageMatchSeq' = stageMatchSeq
      /\ currentTerm' = currentTerm /\ state' = state /\ log' = log
  BY <1>2 DEF candidateVars, leaderVars, logVars, stageVars
<1>5. FrameHyp0
  <2>1. \A p \in Server : state'[p] = Proleptor => state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    BY <1>3
  <2>2. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <1>3 DEF TypeOK
  <2> QED BY <1>3, <1>0, <2>1, <2>2 DEF FrameHyp0, PFa
<1>6. Grow  BY <1>3, <1>0, GrowUnchanged DEF PFa
<1>7. PFa' /\ PFb' /\ PFc' /\ PFd' /\ PFe' /\ PFj'  BY <1>5, PFCore
<1>8. PFi'
  <2>1. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]  BY <1>3, <1>0 DEF PFa
  <2> QED BY <1>6, <1>3, <2>1, PFiStep
<1>9. \A m2 \in DOMAIN messages' : m2 \in DOMAIN messages \/ NewOK(m2)
  <2> SUFFICES ASSUME NEW m2 \in DOMAIN messages', m2 \notin DOMAIN messages
               PROVE  NewOK(m2)
    OBVIOUS
  <2>1. m2 = r  BY <1>1, ReplyDomain
  <2>2. m.mterm \in Nat  BY DEF TypeOK, MsgOK
  <2>3. currentTerm[i] \in Nat  BY DEF TypeOK
  <2>4. RVMsg(r)'
    <3>1. r.mstageLog \in [Nat -> SetS]
      <4>1. \A w \in Nat : (IF w < m.mterm /\ ProleptorOf(w) # i THEN stageLog[i][w] ELSE EmptyStage) \in SetS
        BY <1>0, EmptyStageS DEF PFa
      <4> QED BY <1>1, <4>1 DEF PastStageLog, Term
    <3>2. \A w \in Nat : Ne(r.mstageLog[w]) =>
             /\ w < r.mterm
             /\ ProleptorOf(w) \in Server /\ ProleptorOf(w) # r.msource
             /\ Ext(r.mstageLog[w], stageLog'[ProleptorOf(w)][w])
             /\ Ext(r.mstageLog[w], stageLog'[r.msource][w])
      <4> SUFFICES ASSUME NEW w \in Nat, Ne(r.mstageLog[w])
                   PROVE  /\ w < r.mterm
                          /\ ProleptorOf(w) \in Server /\ ProleptorOf(w) # r.msource
                          /\ Ext(r.mstageLog[w], stageLog'[ProleptorOf(w)][w])
                          /\ Ext(r.mstageLog[w], stageLog'[r.msource][w])
        OBVIOUS
      <4>1. w < m.mterm /\ ProleptorOf(w) # i /\ r.mstageLog[w] = stageLog[i][w]
        BY <1>1 DEF PastStageLog, Ne, Term, EmptyStage
      <4>2. Ne(stageLog[i][w])  BY <4>1
      <4>3. ProleptorOf(w) \in Server /\ Ext(stageLog[i][w], stageLog[ProleptorOf(w)][w])  BY <4>2, <1>0 DEF PFc
      <4>4. stageLog[i][w] \in SetS  BY <1>0 DEF PFa
      <4>5. w < r.mterm  BY <4>1, <1>1, <2>2, <2>3
      <4> QED BY <4>1, <4>3, <4>4, <4>5, <1>1, <1>3, ExtRefl
    <3> QED BY <3>1, <3>2, <2>1 DEF RVMsg
  <2> QED BY <2>1, <2>4, MsgDistinct, <1>1 DEF NewOK
<1>10. PFf' /\ PFg' /\ PFh'  BY <1>6, <1>9, PFMsgs
<1> QED BY <1>7, <1>8, <1>10 DEF PF

\* HandleRequestVoteResponse: merge the reported sequences with longer.
LEMMA PFHRVResp ==
  ASSUME TypeOK, TypeOK', PF, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, HandleRequestVoteResponse(i, j, m)
  PROVE  PF'
<1>0. PFa /\ PFh /\ PFi  BY DEF PF
<1>1. voterStageLog' = [voterStageLog EXCEPT ![i][j] =
                         [w \in Nat |-> LongerStage(voterStageLog[i][j][w], m.mstageLog[w])]]
  BY DEF HandleRequestVoteResponse, Term
<1>2. UNCHANGED <<serverVars, leaderVars, logVars, stageVars>>  BY DEF HandleRequestVoteResponse
<1>3. stageLog' = stageLog /\ stageMatchSeq' = stageMatchSeq
      /\ currentTerm' = currentTerm /\ state' = state /\ log' = log
  BY <1>2 DEF serverVars, leaderVars, logVars, stageVars
<1>4. RVMsg(m)  BY <1>0 DEF PFh
<1>5. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]
  <2>1. \A w \in Nat : LongerStage(voterStageLog[i][j][w], m.mstageLog[w]) \in SetS
    BY <1>0, <1>4 DEF PFa, RVMsg, LongerStage
  <2>2. [w \in Nat |-> LongerStage(voterStageLog[i][j][w], m.mstageLog[w])] \in [Nat -> SetS]  BY <2>1
  <2> QED BY <1>1, <1>0, <2>2 DEF PFa
<1>6. FrameHyp0
  <2>1. \A p \in Server : state'[p] = Proleptor => state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    BY <1>3
  <2>2. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <1>3 DEF TypeOK
  <2> QED BY <1>3, <1>5, <1>0, <2>1, <2>2 DEF FrameHyp0, PFa
<1>7. Grow  BY <1>3, <1>0, GrowUnchanged DEF PFa
<1>8. PFa' /\ PFb' /\ PFc' /\ PFd' /\ PFe' /\ PFj'  BY <1>6, PFCore
<1>9a. \A a \in Server : \A b \in Server : \A w \in Nat :
          Ne(voterStageLog'[a][b][w]) =>
             \/ voterStageLog'[a][b][w] = voterStageLog[a][b][w]
             \/ \E m2 \in DOMAIN messages : m2.mtype = RequestVoteResponse /\ voterStageLog'[a][b][w] = m2.mstageLog[w]
  <2> SUFFICES ASSUME NEW a \in Server, NEW b \in Server, NEW w \in Nat, Ne(voterStageLog'[a][b][w])
               PROVE  \/ voterStageLog'[a][b][w] = voterStageLog[a][b][w]
                      \/ \E m2 \in DOMAIN messages : m2.mtype = RequestVoteResponse /\ voterStageLog'[a][b][w] = m2.mstageLog[w]
    OBVIOUS
  <2>1. CASE a = i /\ b = j
    <3>1. voterStageLog'[a][b][w] = LongerStage(voterStageLog[i][j][w], m.mstageLog[w])  BY <2>1, <1>1, <1>0 DEF PFa
    <3>2. voterStageLog'[a][b][w] = voterStageLog[i][j][w] \/ voterStageLog'[a][b][w] = m.mstageLog[w]
      BY <3>1 DEF LongerStage
    <3> QED BY <3>2, <2>1
  <2>2. CASE ~(a = i /\ b = j)
    BY <2>2, <1>1, <1>0 DEF PFa
  <2> QED BY <2>1, <2>2
<1>9. PFi'  BY <1>5, <1>7, <1>9a, PFiStep
<1>10. \A m2 \in DOMAIN messages' : m2 \in DOMAIN messages \/ NewOK(m2)
  BY DiscardDomain DEF HandleRequestVoteResponse
<1>11. PFf' /\ PFg' /\ PFh'  BY <1>7, <1>10, PFMsgs
<1> QED BY <1>8, <1>9, <1>11 DEF PF

\* HandleAppendStageEntriesRequest: extend the sequence by one (or receive a resend).
LEMMA PFHASEReq ==
  ASSUME TypeOK, TypeOK', PF, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesRequest, m.msource = j, m.mdest = i,
         HandleAppendStageEntriesRequest(i, j, m)
  PROVE  PF'
<1>0. PFa /\ PFb /\ PFc /\ PFd /\ PFe /\ PFf /\ PFj  BY DEF PF
<1>1. ASEMsg(m)  BY <1>0 DEF PFf
<1> DEFINE u == m.mterm
<1> DEFINE e == m.mentry
<1> DEFINE s == stageLog[i][u]
<1> DEFINE ps == stageLog[j][u]
<1>2. CASE ~(/\ CanVoteForProleptor(i, j, m.mterm)
             /\ Len(s.values) >= e.seq - 1
             /\ Len(log[i]) = e.baseIndex
             /\ LastTerm(log[i]) = e.baseTerm
             /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, m.mterm)))
  <2>1. Discard(m) /\ UNCHANGED <<votedFor, stageLog>> /\ UNCHANGED <<state, currentTerm, candidateVars, leaderVars, logVars, stageMatchSeq>>
    BY <1>2 DEF HandleAppendStageEntriesRequest
  <2>2. stageLog' = stageLog /\ voterStageLog' = voterStageLog /\ stageMatchSeq' = stageMatchSeq
        /\ currentTerm' = currentTerm /\ state' = state /\ log' = log
    BY <2>1 DEF candidateVars, leaderVars, logVars
  <2>3. FrameHyp0
    <3>1. \A p \in Server : state'[p] = Proleptor => state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
      BY <2>2
    <3>2. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <2>2 DEF TypeOK
    <3> QED BY <2>2, <1>0, <3>1, <3>2 DEF FrameHyp0, PFa
  <2>4. NSN  BY <2>1, DiscardDomain DEF NSN
  <2> QED BY <2>2, <2>3, <2>4, PFFrame
<1>3. CASE /\ CanVoteForProleptor(i, j, m.mterm)
           /\ Len(s.values) >= e.seq - 1
           /\ Len(log[i]) = e.baseIndex
           /\ LastTerm(log[i]) = e.baseTerm
           /\ IsLastLogReadyForNewStage(LastLog(log[i]), PastStageLog(i, m.mterm))
  <2> DEFINE new == IF Len(s.values) = e.seq - 1
                    THEN [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)]
                    ELSE s
  <2>1. PICK r : /\ Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.mmatchSeq = e.seq
                 /\ stageLog' = [stageLog EXCEPT ![i][u] = new]
                 /\ UNCHANGED <<state, currentTerm, candidateVars, leaderVars, logVars, stageMatchSeq>>
    BY <1>3 DEF HandleAppendStageEntriesRequest
  <2>2. voterStageLog' = voterStageLog /\ stageMatchSeq' = stageMatchSeq
        /\ currentTerm' = currentTerm /\ state' = state /\ log' = log
    BY <2>1 DEF candidateVars, leaderVars, logVars
  <2>3. u = currentTerm[i] /\ ProleptorOf(u) = j  BY <1>3 DEF CanVoteForProleptor
  <2>4. u \in Nat /\ i # j /\ s \in SetS /\ ps \in SetS  BY <1>1, <1>0 DEF ASEMsg, TypeOK, MsgOK, PFa
  <2>5. e \in [term : Nat, seq : Nat, baseIndex : Nat, baseTerm : Nat, value : Value]
        /\ 1 <= e.seq /\ e.seq <= Len(ps.values) /\ e.value = ps.values[e.seq]
        /\ e.baseIndex = ps.baseIndex /\ e.baseTerm = ps.baseTerm
    BY <1>1, <2>3 DEF ASEMsg
  <2>6. Len(s.values) \in Nat /\ Len(ps.values) \in Nat  BY <2>4, SetSFacts
  <2>7. Ne(ps)  BY <2>5, <2>6 DEF Ne
  <2>8. Ne(s) => Ext(s, ps)
    <3> SUFFICES ASSUME Ne(s) PROVE Ext(s, ps)  OBVIOUS
    <3>1. u \in Nat  BY <2>4
    <3>2. Ext(s, stageLog[ProleptorOf(u)][u])  BY <3>1, <1>0 DEF PFc
    <3> QED BY <3>2, <2>3
  <2>9. new \in SetS /\ Ext(s, new) /\ (Ne(new) => Ext(new, ps))
    <3>1. CASE Len(s.values) = e.seq - 1
      <4>1. new = [baseIndex |-> e.baseIndex, baseTerm |-> e.baseTerm, values |-> Append(s.values, e.value)]  BY <3>1
      <4>2. Len(s.values) > 0 => s.baseIndex = e.baseIndex /\ s.baseTerm = e.baseTerm
        BY <2>8, <2>5 DEF Ne, Ext
      <4>3. e.baseIndex \in Nat /\ e.baseTerm \in Nat /\ e.value \in Value  BY <2>5
      <4>4. new \in SetS /\ Ext(s, new) /\ Len(new.values) = Len(s.values) + 1
            /\ new.values[Len(s.values) + 1] = e.value /\ \A k \in 1..Len(s.values) : new.values[k] = s.values[k]
        BY <4>1, <4>2, <4>3, <2>4, AppendStep
      <4>5. Ne(new) => Ext(new, ps)
        <5>1. Len(new.values) <= Len(ps.values)  BY <4>4, <3>1, <2>5, <2>6, SMT
        <5>2. \A k \in 1..Len(new.values) : new.values[k] = ps.values[k]
          <6> SUFFICES ASSUME NEW k \in 1..Len(new.values) PROVE new.values[k] = ps.values[k]  OBVIOUS
          <6>1. CASE k <= Len(s.values)
            <7>1. k \in 1..Len(s.values)  BY <6>1, <2>6, <4>4, SMT
            <7>2. Ne(s)  BY <7>1, <2>6 DEF Ne
            <7> QED BY <7>1, <7>2, <4>4, <2>8 DEF Ext
          <6>2. CASE ~(k <= Len(s.values))
            <7>1. k = Len(s.values) + 1  BY <6>2, <4>4, <2>6, SMT
            <7>2. k = e.seq  BY <7>1, <3>1, <2>5, <2>6, SMT
            <7> QED BY <7>1, <7>2, <4>4, <2>5
          <6> QED BY <6>1, <6>2
        <5> QED BY <5>1, <5>2, <4>1, <2>5 DEF Ext
      <4> QED BY <4>4, <4>5
    <3>2. CASE ~(Len(s.values) = e.seq - 1)
      <4>1. new = s  BY <3>2
      <4>2. Len(s.values) >= e.seq  BY <3>2, <1>3, <2>5, <2>6, SMT
      <4>3. Ne(s)  BY <4>2, <2>5, <2>6 DEF Ne
      <4> QED BY <4>1, <4>3, <2>4, <2>8, ExtRefl
    <3> QED BY <3>1, <3>2
  <2>10. \A a \in Server : \A w \in Nat : stageLog'[a][w] = IF a = i /\ w = u THEN new ELSE stageLog[a][w]
    BY <2>1, <1>0 DEF PFa
  <2>11. Grow
    <3> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat
                 PROVE  stageLog'[a][w] \in SetS /\ Ext(stageLog[a][w], stageLog'[a][w])
      BY DEF Grow
    <3>1. CASE a = i /\ w = u  BY <3>1, <2>10, <2>9
    <3>2. CASE ~(a = i /\ w = u)
      <4>1. stageLog[a][w] \in SetS  BY <1>0 DEF PFa
      <4> QED BY <3>2, <2>10, <4>1, ExtRefl
    <3> QED BY <3>1, <3>2
  <2>12. PFa'  BY <1>0, <2>1, <2>2, <2>11 DEF PFa, Grow
  <2>13. PFb'
    <3> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat, w > currentTerm'[a]
                 PROVE  stageLog'[a][w].values = << >>
      BY DEF PFb
    <3>1. ~(a = i /\ w = u)  BY <2>2, <2>3 DEF TypeOK
    <3> QED BY <3>1, <2>2, <2>10, <1>0 DEF PFb
  <2>14. PFc'
    <3> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat, Ne(stageLog'[a][w])
                 PROVE  ProleptorOf(w) \in Server /\ Ext(stageLog'[a][w], stageLog'[ProleptorOf(w)][w])
      BY DEF PFc
    <3>1. CASE a = i /\ w = u
      <4>1. ProleptorOf(w) = j /\ j \in Server  BY <3>1, <2>3
      <4>2. stageLog'[j][u] = ps  BY <2>10, <2>4, <1>0 DEF PFa
      <4>3. Ne(new)  BY <3>1, <2>10
      <4> QED BY <3>1, <4>1, <4>2, <4>3, <2>9, <2>10
    <3>2. CASE ~(a = i /\ w = u)
      <4>1. stageLog'[a][w] = stageLog[a][w]  BY <3>2, <2>10
      <4> QED BY <4>1, <2>11, OldStable, <1>0
    <3> QED BY <3>1, <3>2
  <2>15. PFd'  BY <2>1, <2>2, <1>0 DEF PFd
  <2>16. PFe'
    <3> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor, Ne(stageLog'[p][currentTerm'[p]])
                 PROVE  /\ stageLog'[p][currentTerm'[p]].baseIndex = Len(log'[p])
                        /\ stageLog'[p][currentTerm'[p]].baseTerm = LastTerm(log'[p])
      BY DEF PFe
    <3>1. state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]  BY <2>2
    <3>2. ~(p = i /\ currentTerm[p] = u)
      <4> SUFFICES ASSUME p = i, currentTerm[p] = u PROVE FALSE  OBVIOUS
      <4>1. ProleptorOf(currentTerm[i]) = i  BY <3>1, <1>0 DEF PFd
      <4> QED BY <4>1, <2>3, <2>4
    <3>3. stageLog'[p][currentTerm'[p]] = stageLog[p][currentTerm[p]]
      BY <3>1, <3>2, <2>10, <1>0 DEF PFa, TypeOK
    <3> QED BY <3>1, <3>3, <1>0 DEF PFe, Ne
  <2>17. PFj'
    <3>1. PICK B \in Nat : \A a \in Server : \A w \in Nat : Ne(stageLog[a][w]) =>
            w <= B /\ Len(stageLog[a][w].values) <= B /\ stageLog[a][w].baseIndex <= B
      BY <1>0 DEF PFj
    <3>2. \A a \in Server : \A w \in Nat : Ne(stageLog'[a][w]) =>
            w <= B /\ Len(stageLog'[a][w].values) <= B /\ stageLog'[a][w].baseIndex <= B
      <4> SUFFICES ASSUME NEW a \in Server, NEW w \in Nat, Ne(stageLog'[a][w])
                   PROVE  w <= B /\ Len(stageLog'[a][w].values) <= B /\ stageLog'[a][w].baseIndex <= B
        OBVIOUS
      <4>1. CASE a = i /\ w = u
        <5>1. u <= B /\ Len(ps.values) <= B /\ ps.baseIndex <= B  BY <2>7, <2>4, <3>1
        <5>2. Ne(new)  BY <4>1, <2>10
        <5>3. Ext(new, ps) /\ new \in SetS  BY <5>2, <2>9
        <5>4. Len(new.values) <= Len(ps.values) /\ new.baseIndex = ps.baseIndex  BY <5>2, <5>3 DEF Ext, Ne
        <5>5. stageLog'[a][w] = new  BY <4>1, <2>10
        <5>6. Len(new.values) \in Nat /\ Len(ps.values) \in Nat /\ new.baseIndex \in Nat  BY <5>3, <2>6, SetSFacts DEF SetS
        <5> QED BY <4>1, <5>1, <5>4, <5>5, <5>6, SMT
      <4>2. CASE ~(a = i /\ w = u)
        <5>1. stageLog'[a][w] = stageLog[a][w]  BY <4>2, <2>10
        <5> QED BY <5>1, <3>1 DEF Ne
      <4> QED BY <4>1, <4>2
    <3> QED BY <3>1, <3>2 DEF PFj
  <2>18. PFi'
    <3>1. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]  BY <2>2, <1>0 DEF PFa
    <3>2. \A a \in Server : \A b \in Server : \A w \in Nat :
             Ne(voterStageLog'[a][b][w]) => voterStageLog'[a][b][w] = voterStageLog[a][b][w]
      BY <2>2
    <3>3. \A a \in Server : \A b \in Server : \A w \in Nat :
             Ne(voterStageLog'[a][b][w]) =>
                \/ voterStageLog'[a][b][w] = voterStageLog[a][b][w]
                \/ \E m2 \in DOMAIN messages : m2.mtype = RequestVoteResponse /\ voterStageLog'[a][b][w] = m2.mstageLog[w]
      BY <3>2
    <3> QED BY <2>11, <3>1, <3>3, PFiStep
  <2>19. \A m2 \in DOMAIN messages' : m2 \in DOMAIN messages \/ NewOK(m2)
    <3> SUFFICES ASSUME NEW m2 \in DOMAIN messages', m2 \notin DOMAIN messages
                 PROVE  NewOK(m2)
      OBVIOUS
    <3>1. m2 = r  BY <2>1, ReplyDomain
    <3>2. r.mmatchSeq \in Nat  BY <2>1, <2>5
    <3> QED BY <3>1, <3>2, <2>1, MsgDistinct DEF NewOK
  <2>20. PFf' /\ PFg' /\ PFh'  BY <2>11, <2>19, PFMsgs
  <2> QED BY <2>12, <2>13, <2>14, <2>15, <2>16, <2>17, <2>18, <2>20 DEF PF
<1> QED BY <1>2, <1>3

-----------------------------------------------------------------------------
(* Stage sequences collected by a candidate *)

LEMMA FiniteMax ==
  ASSUME NEW S, IsFiniteSet(S), S # {}, NEW f(_), \A x \in S : f(x) \in Nat
  PROVE  \E x0 \in S : \A y \in S : f(y) <= f(x0)
<1> DEFINE P(T) == T \subseteq S => (T # {} => \E x0 \in T : \A y \in T : f(y) <= f(x0))
<1>1. P({})  OBVIOUS
<1>2. ASSUME NEW T \in SUBSET S, IsFiniteSet(T), P(T), NEW x \in S \ T PROVE P(T \cup {x})
  <2> SUFFICES ASSUME T \cup {x} \subseteq S PROVE \E x0 \in T \cup {x} : \A y \in T \cup {x} : f(y) <= f(x0)
    BY DEF P
  <2>1. CASE T = {}  BY <2>1
  <2>2. CASE T # {}
    <3>1. PICK x1 \in T : \A y \in T : f(y) <= f(x1)  BY <2>2, <1>2 DEF P
    <3>2. f(x) \in Nat /\ f(x1) \in Nat  OBVIOUS
    <3>3. CASE f(x) <= f(x1)  BY <3>1, <3>3
    <3>4. CASE ~(f(x) <= f(x1))
      <4>1. \A y \in T : f(y) <= f(x)  BY <3>1, <3>4, <3>2
      <4> QED BY <4>1, <3>2
    <3> QED BY <3>3, <3>4
  <2> QED BY <2>1, <2>2
<1> HIDE DEF P
<1>3. P(S)  BY <1>1, <1>2, FS_Induction, IsaM("blast")
<1> QED BY <1>3 DEF P

LEMMA LongestProps ==
  ASSUME PFa, NEW i \in Server, NEW u \in Nat
  PROVE  /\ LongestReported(i, u) \in SetS
         /\ \E j \in Server : LongestReported(i, u) = voterStageLog[i][j][u]
         /\ \A j \in Server : Len(voterStageLog[i][j][u].values) <= Len(LongestReported(i, u).values)
<1>1. \A j \in Server : voterStageLog[i][j][u] \in SetS  BY DEF PFa
<1>2. \A j \in Server : Len(voterStageLog[i][j][u].values) \in Nat  BY <1>1, SetSFacts
<1>3. PICK j0 \in Server : \A j \in Server : Len(voterStageLog[i][j][u].values) <= Len(voterStageLog[i][j0][u].values)
  BY <1>2, ServerAssm, FiniteMax
<1>4. \E s \in {voterStageLog[i][j][u] : j \in Server} :
         \A j \in Server : Len(voterStageLog[i][j][u].values) <= Len(s.values)
  BY <1>3
<1>5. LongestReported(i, u) \in {voterStageLog[i][j][u] : j \in Server}
      /\ \A j \in Server : Len(voterStageLog[i][j][u].values) <= Len(LongestReported(i, u).values)
  BY <1>4 DEF LongestReported
<1> QED BY <1>1, <1>5

LEMMA CanonLenProps ==
  ASSUME PFa, NEW i \in Server, NEW u \in Nat
  PROVE  /\ CanonicalizableLen(i, u) \in Nat
         /\ CanonicalizableLen(i, u) <= Len(LongestReported(i, u).values)
         /\ CanonicalizableLen(i, u) >= 1 => StageEntryHolders(i, u, CanonicalizableLen(i, u)) \in Quorum
         /\ \A k \in 1..Len(LongestReported(i, u).values) :
               StageEntryHolders(i, u, k) \in Quorum => k <= CanonicalizableLen(i, u)
<1> DEFINE L == Len(LongestReported(i, u).values)
<1> DEFINE T == {0} \cup {k \in 1..L : StageEntryHolders(i, u, k) \in Quorum}
<1>1. LongestReported(i, u) \in SetS  BY LongestProps
<1>2. L \in Nat  BY <1>1, SetSFacts
<1>3. T \in SUBSET Nat /\ T # {} /\ \A x \in T : x <= L  BY <1>2
<1>4. Max(T) \in T /\ \A x \in T : x <= Max(T)  BY <1>2, <1>3, MaxProps
<1>5. CanonicalizableLen(i, u) = Max(T)  BY DEF CanonicalizableLen
<1> QED BY <1>2, <1>4, <1>5, <1>3

LEMMA CanonStagesProps ==
  ASSUME PFa, NEW i \in Server, NEW u \in Nat
  PROVE  /\ CanonicalizableStages(i)[u] \in SetS
         /\ Len(CanonicalizableStages(i)[u].values) = CanonicalizableLen(i, u)
         /\ CanonicalizableStages(i)[u].baseIndex = LongestReported(i, u).baseIndex
         /\ CanonicalizableStages(i)[u].baseTerm = LongestReported(i, u).baseTerm
         /\ \A k \in 1..CanonicalizableLen(i, u) :
               CanonicalizableStages(i)[u].values[k] = LongestReported(i, u).values[k]
<1> DEFINE s == LongestReported(i, u)
<1> DEFINE c == CanonicalizableLen(i, u)
<1>1. s \in SetS  BY LongestProps
<1>2. c \in Nat /\ c <= Len(s.values)  BY CanonLenProps
<1>3. Len(s.values) \in Nat /\ s.values \in Seq(Value) /\ \A k \in 1..Len(s.values) : s.values[k] \in Value
  BY <1>1, SetSFacts
<1>4. CanonicalizableStages(i)[u] = [baseIndex |-> s.baseIndex, baseTerm |-> s.baseTerm, values |-> SubSeq(s.values, 1, c)]
  BY DEF CanonicalizableStages, Term
<1>5. \A k \in 1..c : s.values[k] \in Value  BY <1>2, <1>3
<1>6. SubSeq(s.values, 1, c) \in Seq(Value) /\ Len(SubSeq(s.values, 1, c)) = c
      /\ \A k \in 1..c : SubSeq(s.values, 1, c)[k] = s.values[k]
  <2>1. \A k \in 1..c : s.values[k] \in Value  BY <1>5
  <2> QED BY <1>2, <1>3, <2>1, SubSeqProperties, SMT
<1>7. s.baseIndex \in Nat /\ s.baseTerm \in Nat  BY <1>1 DEF SetS
<1> QED BY <1>4, <1>6, <1>7 DEF SetS

-----------------------------------------------------------------------------
(* Preservation of the log-side LP in one step *)

LEMMA L6Pres ==
  ASSUME L6, NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : LMTy(m)'
  PROVE  L6'
<1> SUFFICES ASSUME NEW m \in DOMAIN messages' PROVE LMTy(m)'  BY DEF L6
<1>1. CASE m \in S  BY <1>1
<1>2. CASE m \in DOMAIN messages  BY <1>2 DEF L6, LMTy
<1> QED BY <1>1, <1>2

LEMMA LPMsgOnly ==
  ASSUME LP, UNCHANGED <<log, nextIndex, elections>>,
         NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S, \A m \in S : LMTy(m)'
  PROVE  LP'
<1>1. L6'  BY L6Pres DEF LP
<1> QED BY <1>1 DEF LP, L0, L1, L2, L7

LEMMA LPSend ==
  ASSUME LP, UNCHANGED <<log, nextIndex, elections>>, NEW m, Send(m), LMTy(m)'
  PROVE  LP'
<1>1. DOMAIN messages' = DOMAIN messages \cup {m}  BY SendDomain
<1> QED BY <1>1, LPMsgOnly

LEMMA LPReply ==
  ASSUME LP, UNCHANGED <<log, nextIndex, elections>>, NEW m, NEW r, Reply(m, r), LMTy(m)'
  PROVE  LP'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {m}  BY ReplyDomain
<1> QED BY <1>1, LPMsgOnly

LEMMA LPDiscard ==
  ASSUME LP, UNCHANGED <<log, nextIndex, elections>>, NEW m, Discard(m)
  PROVE  LP'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain
<1> QED BY <1>1, LPMsgOnly

LEMMA LPRestart ==
  ASSUME LP, NEW i \in Server, Restart(i)
  PROVE  LP'
<1>0. UNCHANGED <<messages, log, elections>>  BY DEF Restart
<1>1. nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> 1]]  BY DEF Restart
<1>3. nextIndex' \in [Server -> [Server -> Nat]]  BY <1>1 DEF LP, L0
<1>6. L2'  BY <1>1, <1>3 DEF LP, L0, L2
<1>8. L6'  BY <1>0 DEF LP, L6, LMTy
<1> QED BY <1>0, <1>3, <1>6, <1>8 DEF LP, L0, L1, L7

LEMMA LPTimeout ==
  ASSUME LP, NEW i \in Server, Timeout(i)
  PROVE  LP'
<1>0. UNCHANGED <<messages, log, elections, nextIndex>>  BY DEF Timeout, leaderVars, logVars
<1>8. L6'  BY <1>0 DEF LP, L6, LMTy
<1> QED BY <1>0, <1>8 DEF LP, L0, L1, L2, L7

LEMMA LPRequestVote ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, RequestVote(i, j)
  PROVE  LP'
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest /\ m.msource = i  BY DEF RequestVote
<1>2. LMTy(m)'  BY <1>1, MsgDistinct DEF LMTy
<1> QED BY <1>1, <1>2, LPSend DEF RequestVote, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPRequestLeadership ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, RequestLeadership(i, j)
  PROVE  LP'
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest /\ m.msource = i  BY DEF RequestLeadership
<1>2. LMTy(m)'  BY <1>1, MsgDistinct DEF LMTy
<1> QED BY <1>1, <1>2, LPSend DEF RequestLeadership, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPAppendStageEntries ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)
  PROVE  LP'
<1>1. PICK m : Send(m) /\ m.mtype = AppendStageEntriesRequest /\ m.msource = i  BY DEF AppendStageEntries
<1>2. LMTy(m)'  BY <1>1, MsgDistinct DEF LMTy
<1> QED BY <1>1, <1>2, LPSend DEF AppendStageEntries, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPAdvanceCommitIndex ==
  ASSUME LP, NEW i \in Server, AdvanceCommitIndex(i)
  PROVE  LP'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF AdvanceCommitIndex
<1> QED BY LPMsgOnly, <1>1 DEF AdvanceCommitIndex, serverVars, candidateVars, leaderVars, stageVars

LEMMA LPDuplicate ==
  ASSUME LP, NEW m \in DOMAIN messages, DuplicateMessage(m)
  PROVE  LP'
<1>1. LMTy(m)'  BY DEF LP, L6, LMTy
<1> QED BY <1>1, LPSend DEF DuplicateMessage, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPDrop ==
  ASSUME LP, NEW m \in DOMAIN messages, DropMessage(m)
  PROVE  LP'
BY LPDiscard DEF DropMessage, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPDropStale ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m, DropStaleResponse(i, j, m)
  PROVE  LP'
BY LPDiscard DEF DropStaleResponse, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPHandleRVReq ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestVoteRequest(i, j, m)
  PROVE  LP'
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestVoteResponse /\ r.msource = i  BY DEF HandleRequestVoteRequest
<1>3. LMTy(r)'  BY <1>1, MsgDistinct DEF LMTy
<1> QED BY <1>1, <1>3, LPReply DEF HandleRequestVoteRequest, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPHandleRLReq ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m)
  PROVE  LP'
<1>1. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse /\ r.msource = i
  BY DEF HandleRequestLeadershipRequest
<1>3. LMTy(r)'  BY <1>1, MsgDistinct DEF LMTy
<1> QED BY <1>1, <1>3, LPReply DEF HandleRequestLeadershipRequest, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPHandleRLResp ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m)
  PROVE  LP'
BY LPDiscard DEF HandleRequestLeadershipResponse, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPHandleASEResp ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m, HandleAppendStageEntriesResponse(i, j, m)
  PROVE  LP'
BY LPDiscard DEF HandleAppendStageEntriesResponse, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPUpdateTerm ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m, UpdateTerm(i, j, m)
  PROVE  LP'
<1>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DEF UpdateTerm
<1> QED BY <1>1, LPMsgOnly DEF UpdateTerm, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPHandleRVResp ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, m.msource = j, m.mdest = i,
         HandleRequestVoteResponse(i, j, m)
  PROVE  LP'
BY LPDiscard DEF HandleRequestVoteResponse, serverVars, leaderVars, logVars, stageVars

LEMMA LPHandleASEReq ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesRequest, m.msource = j,
         HandleAppendStageEntriesRequest(i, j, m)
  PROVE  LP'
<1>0. UNCHANGED <<log, nextIndex, elections>>
  BY DEF HandleAppendStageEntriesRequest, serverVars, candidateVars, leaderVars, logVars, stageVars
<1>1. CASE Discard(m)  BY <1>0, <1>1, LPDiscard
<1>2. CASE \E r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i
  <2>1. PICK r : Reply(r, m) /\ r.mtype = AppendStageEntriesResponse /\ r.msource = i  BY <1>2
  <2>2. LMTy(r)'  BY <2>1, MsgDistinct DEF LMTy
  <2> QED BY <1>0, <2>1, <2>2, LPReply
<1> QED BY <1>1, <1>2 DEF HandleAppendStageEntriesRequest


LEMMA LPAppendEntries ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, AppendEntries(i, j)
  PROVE  LP'
<1> USE DEF AppendEntries
<1>0. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1 /\ Typed(log[i])  BY DEF LP, L0, L1, L2
<1>1. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest /\ m.msource = i
       /\ m.mlog = log[i] /\ m.mprevLogIndex = nextIndex[i][j] - 1
       /\ m.mentries = SubSeq(log[i], nextIndex[i][j], Min({Len(log[i]), nextIndex[i][j]}))
  OBVIOUS
<1>2. Len(log[i]) \in Nat  BY <1>0, TypedLen
<1>3. Min({Len(log[i]), nextIndex[i][j]}) \in Nat /\ Min({Len(log[i]), nextIndex[i][j]}) <= Len(log[i])
  BY <1>0, <1>2, MinTwo
<1>4. Typed(m.mentries)
  BY <1>0, <1>1, <1>3, TypedSubSeq
<1>5. LMTy(m)'
  <2>1. UNCHANGED <<log>>  BY DEF AppendEntries, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2> QED BY <1>0, <1>1, <1>4, <2>1, MsgDistinct DEF LMTy
<1> QED BY <1>1, <1>5, LPSend DEF serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA LPHandleAEReq ==
  ASSUME LP, TypeOK, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(i, j, m)
  PROVE  LP'
<1>0. UNCHANGED <<nextIndex, elections>>
  BY DEF HandleAppendEntriesRequest, candidateVars, leaderVars, stageVars
<1>1. Typed(m.mentries) /\ Typed(m.mlog) /\ m.mprevLogIndex \in Nat  BY DEF LP, L6, LMTy
<1>2. Typed(log[i])  BY DEF LP, L1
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
    <3>2. LMTy(r)'  BY <3>1, MsgDistinct DEF LMTy
    <3>3. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <2>1, <3>1, ReplyDomain
    <3>4. UNCHANGED <<log, nextIndex, elections>>  BY <1>0, <1>4
    <3> QED BY <3>2, <3>3, <3>4, LPMsgOnly
  <2>2. CASE Reply([mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                    mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j], m)
    <3>1. PICK r : r = [mtype |-> AppendEntriesResponse, mterm |-> currentTerm[i], msuccess |-> TRUE,
                        mmatchIndex |-> m.mprevLogIndex + Len(m.mentries), msource |-> i, mdest |-> j]
      OBVIOUS
    <3>2. r.mmatchIndex \in Nat  BY <1>1, <3>1, TypedLen
    <3>3. LMTy(r)'  BY <3>1, <3>2, MsgDistinct DEF LMTy
    <3>4. DOMAIN messages' \subseteq DOMAIN messages \cup {r}  BY <2>2, <3>1, ReplyDomain
    <3>5. UNCHANGED <<log, nextIndex, elections>>  BY <1>0, <1>4
    <3> QED BY <3>3, <3>4, <3>5, LPMsgOnly
  <2>3. CASE UNCHANGED messages
    <3>1. UNCHANGED <<log, nextIndex, elections>>  BY <1>0, <1>4
    <3>2. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <2>3
    <3> QED BY <3>1, <3>2, LPMsgOnly
  <2> QED BY <1>3, <1>4, <2>1, <2>2, <2>3
<1>5. CASE ~UNCHANGED log
  <2>1. UNCHANGED messages  BY <1>3, <1>5
  <2>2. DOMAIN log' = Server /\ DOMAIN log = Server  BY <1>3, <1>5 DEF LP, L0
  <2>3. CASE m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
              /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
    <3>1. Len(log[i]) \in Nat /\ Len(log[i]) >= 1  BY <1>2, <1>1, <2>3, TypedLen
    <3>2. Typed([k \in 1..(Len(log[i]) - 1) |-> log[i][k]])  BY <3>1, <1>2, TypedPrefix
    <3>3. L1'  BY <2>3, <3>2, <2>2 DEF LP, L0, L1
    <3> QED BY <2>1, <2>2, <3>3, <1>0 DEF LP, L0, L2, L6, L7, LMTy
  <2>4. CASE m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex
              /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
    <3>1. Len(m.mentries) \in Nat /\ Len(m.mentries) >= 1
      <4>1. PICK S : m.mentries \in Seq(S)  BY <1>1 DEF Typed, IsSeq
      <4> QED BY <4>1, <2>4, EmptySeq, <1>1, TypedLen
    <3>2. Ent(m.mentries[1])  BY <3>1, <1>1 DEF Typed
    <3>3. Typed(Append(log[i], m.mentries[1]))  BY <1>2, <3>2, TypedAppend
    <3>4. L1'  BY <2>4, <3>3, <2>2 DEF LP, L0, L1
    <3> QED BY <2>1, <2>2, <3>4, <1>0 DEF LP, L0, L2, L6, L7, LMTy
  <2> QED BY <1>3, <1>5, <2>3, <2>4
<1> QED BY <1>4, <1>5


LEMMA LPHandleAEResp ==
  ASSUME LP, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesResponse, HandleAppendEntriesResponse(i, j, m)
  PROVE  LP'
<1>0. UNCHANGED <<log, elections>>
  BY DEF HandleAppendEntriesResponse, serverVars, candidateVars, logVars, stageVars, leaderVars
<1>1. DOMAIN messages' \subseteq DOMAIN messages  BY DiscardDomain DEF HandleAppendEntriesResponse
<1>2. nextIndex[i][j] \in Nat /\ nextIndex[i][j] >= 1  BY DEF LP, L0, L2
<1>3. nextIndex'[i][j] \in Nat /\ nextIndex'[i][j] >= 1
  <2>1. CASE m.msuccess
    <3>1. m.mmatchIndex \in Nat  BY DEF LP, L6, LMTy
    <3> QED BY <2>1, <3>1 DEF HandleAppendEntriesResponse, LP, L0
  <2>2. CASE ~m.msuccess
    <3>1. Max({nextIndex[i][j] - 1, 1}) \in Nat /\ Max({nextIndex[i][j] - 1, 1}) >= 1
      BY <1>2, MaxTwo
    <3> QED BY <2>2, <3>1 DEF HandleAppendEntriesResponse, LP, L0
  <2> QED BY <2>1, <2>2
<1>4. nextIndex' \in [Server -> [Server -> Nat]]
  BY <1>3 DEF HandleAppendEntriesResponse, LP, L0
<1>5. \A a, b \in Server : nextIndex'[a][b] >= 1
  BY <1>3, <1>4 DEF HandleAppendEntriesResponse, LP, L0, L2
<1>6. L6'  BY <1>1, L6Pres DEF LP
<1> QED BY <1>0, <1>4, <1>5, <1>6 DEF LP, L0, L1, L2, L7


-----------------------------------------------------------------------------
(* Types of the log in the actions that make a server leader *)

LEMMA CLEN ==
  ASSUME NEW Z, NEW u \in Nat, Z[u] \in SetS
  PROVE  /\ Typed(CanonicalLogEntries(Z, u))
         /\ Len(CanonicalLogEntries(Z, u)) = Len(Z[u].values)
<1> DEFINE n == Len(Z[u].values)
<1> DEFINE g(k) == [term |-> u, value |-> Z[u].values[k], canonicalized |-> TRUE]
<1>1. n \in Nat  BY SetSFacts
<1>2. \A k \in 1..n : Ent(g(k))  BY DEF Ent
<1>3. CanonicalLogEntries(Z, u) = [k \in 1..n |-> g(k)]  BY DEF CanonicalLogEntries
<1>4. Typed([k \in 1..n |-> g(k)]) /\ Len([k \in 1..n |-> g(k)]) = n  BY <1>1, <1>2, TypedFun
<1> QED BY <1>3, <1>4

LEMMA CanonTypedN ==
  ASSUME NEW l, NEW Z, Typed(l), Z \in [Nat -> SetS],
         \E B \in Nat : \A u \in Nat : Ne(Z[u]) => u <= B,
         IsLogReadyForLeadership(l, Z)
  PROVE  Typed(Canonicalize(l, Z))
<1>1. CASE ~IsLogBehindStages(l, Z)  BY <1>1 DEF Canonicalize
<1>2. CASE IsLogBehindStages(l, Z)
  <2>0. PICK B \in Nat : \A u \in Nat : Ne(Z[u]) => u <= B  OBVIOUS
  <2> DEFINE S == {u \in Nat : Len(Z[u].values) > 0}
  <2>1. HasStage(Z)  BY <1>2 DEF IsLogBehindStages
  <2>2. S # {} /\ S \in SUBSET Nat /\ \A x \in S : x <= B  BY <2>1, <2>0 DEF HasStage, Term, Ne
  <2>3. Max(S) \in S  BY <2>2, MaxProps
  <2> DEFINE lt == LatestStageTerm(Z)
  <2>4. lt = Max(S)  BY DEF LatestStageTerm, Term
  <2>5. lt \in Nat /\ Z[lt] \in SetS /\ Len(Z[lt].values) > 0  BY <2>3, <2>4, <2>2 DEF SetS
  <2>6. Z[lt].baseIndex \in Nat  BY <2>5 DEF SetS
  <2>7. Len(l) \in Nat  BY TypedLen
  <2>8. Z[lt].baseIndex <= Len(l)
    <3>1. Z[lt].baseIndex = 0 \/ (Z[lt].baseIndex > 0 /\ Z[lt].baseIndex <= Len(l))
      BY <1>2 DEF IsLogReadyForLeadership
    <3> QED BY <3>1, <2>7
  <2>9. Typed(SubSeq(l, 1, Z[lt].baseIndex))  BY <2>6, <2>8, TypedSubSeq
  <2>10. Typed(CanonicalLogEntries(Z, lt))  BY <2>5, CLEN
  <2>11. Canonicalize(l, Z) = SubSeq(l, 1, Z[lt].baseIndex) \o CanonicalLogEntries(Z, lt)
    BY <1>2 DEF Canonicalize
  <2> QED BY <2>9, <2>10, <2>11, TypedConcat
<1> QED BY <1>1, <1>2

LEMMA CanonSupport ==
  ASSUME PF, NEW i \in Server
  PROVE  /\ CanonicalizableStages(i) \in [Nat -> SetS]
         /\ \E B \in Nat : \A u \in Nat : Ne(CanonicalizableStages(i)[u]) => u <= B
<1>0. PFa /\ PFc /\ PFi /\ PFj  BY DEF PF
<1>1. \A u \in Nat : CanonicalizableStages(i)[u] \in SetS  BY <1>0, CanonStagesProps
<1>2. CanonicalizableStages(i) \in [Nat -> SetS]
  BY <1>1 DEF CanonicalizableStages, Term
<1>3. PICK B \in Nat : \A a \in Server : \A u \in Nat : Ne(stageLog[a][u]) =>
         u <= B /\ Len(stageLog[a][u].values) <= B /\ stageLog[a][u].baseIndex <= B
  BY <1>0 DEF PFj
<1>4. \A u \in Nat : Ne(CanonicalizableStages(i)[u]) => u <= B
  <2> SUFFICES ASSUME NEW u \in Nat, Ne(CanonicalizableStages(i)[u]) PROVE u <= B  OBVIOUS
  <2>1. Len(CanonicalizableStages(i)[u].values) = CanonicalizableLen(i, u)
        /\ CanonicalizableLen(i, u) <= Len(LongestReported(i, u).values)
    BY <1>0, CanonStagesProps, CanonLenProps
  <2>2. PICK j \in Server : LongestReported(i, u) = voterStageLog[i][j][u]  BY <1>0, LongestProps
  <2>2a. LongestReported(i, u) \in SetS /\ voterStageLog[i][j][u] \in SetS
    BY <2>2, <1>0, LongestProps DEF PFa
  <2>2b. Len(LongestReported(i, u).values) \in Nat /\ CanonicalizableLen(i, u) \in Nat
         /\ Len(voterStageLog[i][j][u].values) \in Nat
    BY <2>2a, <2>2, <1>0, CanonLenProps, SetSFacts
  <2>3. Ne(voterStageLog[i][j][u])  BY <2>1, <2>2, <2>2b DEF Ne
  <2>4. ProleptorOf(u) \in Server /\ Ext(voterStageLog[i][j][u], stageLog[ProleptorOf(u)][u])  BY <2>3, <1>0 DEF PFi
  <2>2c. stageLog[ProleptorOf(u)][u] \in SetS /\ Len(stageLog[ProleptorOf(u)][u].values) \in Nat
    BY <2>4, <1>0, SetSFacts DEF PFa
  <2>5. Ne(stageLog[ProleptorOf(u)][u])  BY <2>3, <2>4, <2>2b, <2>2c DEF Ne, Ext
  <2> QED BY <2>4, <2>5, <1>3
<1> QED BY <1>2, <1>4

LEMMA LPStart ==
  ASSUME LP, TypeOK, NEW i \in Server, NEW xlog, Typed(xlog), StartLeadership(i, xlog)
  PROVE  LP'
<1>0. UNCHANGED <<messages>>
  BY DEF StartLeadership, candidateVars, stageVars
<1>1. log' = [log EXCEPT ![i] = xlog]  BY DEF StartLeadership
<1>2. nextIndex' = [nextIndex EXCEPT ![i] = [j \in Server |-> Len(xlog) + 1]]  BY DEF StartLeadership
<1>3. elections' = elections \cup
        {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
          evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
  BY DEF StartLeadership
<1>4. Len(xlog) \in Nat  BY TypedLen
<1>5. currentTerm[i] \in Nat  BY DEF TypeOK
<1>6. L0'  BY <1>0, <1>1, <1>2, <1>4 DEF LP, L0
<1>7. L1'  BY <1>1, <1>6 DEF LP, L0, L1
<1>8. L2'  BY <1>2, <1>4, <1>6 DEF LP, L0, L2
<1>9. L7'
  <2> SUFFICES ASSUME NEW e \in elections' PROVE e.eterm \in Nat /\ e.eleader \in Server /\ Typed(e.elog)
    BY DEF L7
  <2>1. CASE e \in elections  BY <2>1 DEF LP, L7
  <2>2. CASE e = [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                  evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
    BY <2>2, <1>5
  <2> QED BY <2>1, <2>2, <1>3
<1>10. L6'
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <1>0
  <2> QED BY <2>1, L6Pres DEF LP
<1> QED BY <1>6, <1>7, <1>8, <1>9, <1>10 DEF LP

LEMMA LPBecomeLeaderFromProleptor ==
  ASSUME LP, PF, TypeOK, NEW i \in Server, BecomeLeaderFromProleptor(i)
  PROVE  LP'
<1>1. PICK xlog : xlog = log[i] \o CanonicalLogEntries(stageLog[i], currentTerm[i])
                  /\ StartLeadership(i, xlog)
  BY DEF BecomeLeaderFromProleptor
<1>2. currentTerm[i] \in Nat /\ stageLog[i][currentTerm[i]] \in SetS  BY DEF TypeOK, PF, PFa
<1>3. Typed(CanonicalLogEntries(stageLog[i], currentTerm[i]))  BY <1>2, CLEN
<1>4. Typed(log[i])  BY DEF LP, L1
<1>5. Typed(xlog)  BY <1>1, <1>3, <1>4, TypedConcat
<1> QED BY <1>1, <1>5, LPStart

LEMMA LPBecomeLeaderFromCandidate ==
  ASSUME LP, PF, TypeOK, NEW i \in Server, BecomeLeaderFromCandidate(i)
  PROVE  LP'
<1> DEFINE Z == CanonicalizableStages(i)
<1>1. PICK xlog : xlog = Canonicalize(log[i], Z) /\ IsLogReadyForLeadership(log[i], Z)
                  /\ StartLeadership(i, xlog)
  BY DEF BecomeLeaderFromCandidate
<1>2. Z \in [Nat -> SetS] /\ \E B \in Nat : \A u \in Nat : Ne(Z[u]) => u <= B  BY CanonSupport
<1>3. Typed(log[i])  BY DEF LP, L1
<1>4. Typed(xlog)  BY <1>1, <1>2, <1>3, CanonTypedN
<1> QED BY <1>1, <1>4, LPStart

LEMMA LPClientRequest ==
  ASSUME LP, TypeOK, NEW i \in Server, NEW v \in Value, ClientRequest(i, v)
  PROVE  LP'
<1>1. CASE state[i] = Leader
  <2> DEFINE entry == [term |-> currentTerm[i], value |-> v, canonicalized |-> FALSE]
  <2>0. UNCHANGED <<messages, nextIndex, elections>>
    BY <1>1, StateAssm DEF ClientRequest, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2>1. log' = [log EXCEPT ![i] = Append(log[i], entry)]  BY <1>1, StateAssm DEF ClientRequest
  <2>2. Typed(log[i]) /\ Ent(entry)  BY DEF LP, L1, TypeOK, Ent
  <2>3. Typed(Append(log[i], entry))  BY <2>2, TypedAppend
  <2>4. DOMAIN log' = Server  BY <2>1 DEF LP, L0
  <2>5. L1'  BY <2>1, <2>3, <2>4 DEF LP, L0, L1
  <2>6. L6'
    <3>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <2>0
    <3> QED BY <3>1, L6Pres DEF LP
  <2> QED BY <2>0, <2>4, <2>5, <2>6 DEF LP, L0, L2, L7
<1>2. CASE state[i] = Proleptor
  <2>0. UNCHANGED <<messages, nextIndex, log, elections>>
    BY <1>2, StateAssm DEF ClientRequest, serverVars, candidateVars, leaderVars, logVars, stageVars
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY <2>0
  <2> QED BY <2>0, <2>1, LPMsgOnly
<1> QED BY <1>1, <1>2 DEF ClientRequest

-----------------------------------------------------------------------------
(* Preservation of ITN in one step (per action) *)

ProlCond ==
  /\ \A i \in Server : currentTerm'[i] >= currentTerm[i]
  /\ \A p \in Server : state'[p] = Proleptor =>
        \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
        \/ currentTerm'[p] > currentTerm[p] /\ ProleptorOf(currentTerm'[p]) = p

LEMMA PFGen ==
  ASSUME TypeOK, TypeOK', PF, UNCHANGED <<stageLog, voterStageLog>>,
         stageMatchSeq' \in [Server -> [Server -> Nat]], ProlCond, NSN
  PROVE  PF'
<1>1. FrameHyp0
  <2>1. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]  BY DEF PF, PFa
  <2> QED BY <2>1 DEF FrameHyp0, ProlCond
<1> QED BY <1>1, PFFrame DEF PF

\* Actions in which state changes at at most one server, and that server does not become Proleptor
LEMMA ProlOK ==
  ASSUME TypeOK, TypeOK', NEW i \in Server, currentTerm' = currentTerm,
         \/ state' = state
         \/ state' = [state EXCEPT ![i] = Follower]
         \/ state' = [state EXCEPT ![i] = Leader],
         \A p \in Server : p # i => log'[p] = log[p],
         state'[i] = Proleptor => log'[i] = log[i] /\ state[i] = Proleptor
  PROVE  ProlCond
<1>1. \A p \in Server : state'[p] = Proleptor => state[p] = Proleptor /\ log'[p] = log[p]
  <2> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor PROVE state[p] = Proleptor /\ log'[p] = log[p]  OBVIOUS
  <2>1. CASE p = i  BY <2>1
  <2>2. CASE p # i  BY <2>2, StateAssm DEF TypeOK
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1 DEF ProlCond, TypeOK

LEMMA ITNRestart ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, Restart(i)
  PROVE  ITN'
<1>1. LP'  BY LPRestart DEF ITN
<1>2. PF'
  <2>1. UNCHANGED <<stageLog, voterStageLog>> => TRUE  OBVIOUS
  <2>2. voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]]
    BY DEF Restart, Term
  <2>3. stageMatchSeq' = [stageMatchSeq EXCEPT ![i] = [j \in Server |-> 0]]  BY DEF Restart
  <2>4. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]  BY <2>2, EmptyStageS DEF ITN, PF, PFa
  <2>5. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <2>3 DEF ITN, PF, PFa
  <2>6. ProlCond
    <3>1. currentTerm' = currentTerm /\ state' = [state EXCEPT ![i] = Follower]
          /\ \A p \in Server : log'[p] = log[p]
      BY DEF Restart
    <3>2. state'[i] = Follower  BY <3>1 DEF ITN, TypeOK
    <3> QED BY <3>1, <3>2, ProlOK, StateAssm
  <2>7. NSN  BY DEF Restart, NSN
  <2>2a. \A a \in Server : \A b \in Server : \A u \in Nat :
           voterStageLog'[a][b][u] = IF a = i THEN EmptyStage ELSE voterStageLog[a][b][u]
    BY <2>2 DEF ITN, PF, PFa
  <2>8. \A a \in Server : \A b \in Server : \A u \in Nat :
           Ne(voterStageLog'[a][b][u]) => voterStageLog'[a][b][u] = voterStageLog[a][b][u]
    BY <2>2a DEF Ne, EmptyStage
  <2>9. stageLog' = stageLog  BY DEF Restart
  <2>10. FrameHyp0
    <3> QED BY <2>4, <2>5, <2>6, <2>9 DEF FrameHyp0, ProlCond
  <2> QED BY <2>10, <2>7, <2>8, PFFrame DEF ITN
<1> QED BY <1>1, <1>2 DEF ITN

LEMMA NSNFrom ==
  ASSUME NEW S, DOMAIN messages' \subseteq DOMAIN messages \cup S,
         \A x \in S : x.mtype \notin {RequestVoteResponse, AppendStageEntriesRequest, AppendStageEntriesResponse}
  PROVE  NSN
BY DEF NSN

LEMMA PFStatic ==
  ASSUME TypeOK, TypeOK', PF, UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog>>,
         stageMatchSeq' \in [Server -> [Server -> Nat]], NSN
  PROVE  PF'
<1>1. ProlCond  BY DEF ProlCond, TypeOK
<1> QED BY <1>1, PFGen

\* Actions that only send one message whose type is unrelated to stage
LEMMA ITNSendOnly ==
  ASSUME TypeOK, TypeOK', ITN, NEW m, Send(m),
         m.mtype \notin {RequestVoteResponse, AppendStageEntriesRequest, AppendStageEntriesResponse},
         LMTy(m)',
         UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog, stageMatchSeq, nextIndex, elections>>
  PROVE  ITN'
<1>1. LP'  BY LPSend DEF ITN
<1>2. NSN  BY SendDomain, NSNFrom
<1>3. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY DEF ITN, PF, PFa
<1>4. PF'  BY <1>2, <1>3, PFStatic DEF ITN
<1> QED BY <1>1, <1>4 DEF ITN

LEMMA ITNRequestVote ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, RequestVote(i, j)
  PROVE  ITN'
<1>1. PICK m : Send(m) /\ m.mtype = RequestVoteRequest /\ m.msource = i  BY DEF RequestVote
<1>2. LMTy(m)'  BY <1>1, MsgDistinct DEF LMTy
<1>3. m.mtype \notin {RequestVoteResponse, AppendStageEntriesRequest, AppendStageEntriesResponse}  BY <1>1, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3, ITNSendOnly DEF RequestVote, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITNRequestLeadership ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, RequestLeadership(i, j)
  PROVE  ITN'
<1>1. PICK m : Send(m) /\ m.mtype = RequestLeadershipRequest /\ m.msource = i  BY DEF RequestLeadership
<1>2. LMTy(m)'  BY <1>1, MsgDistinct DEF LMTy
<1>3. m.mtype \notin {RequestVoteResponse, AppendStageEntriesRequest, AppendStageEntriesResponse}  BY <1>1, MsgDistinct
<1> QED BY <1>1, <1>2, <1>3, ITNSendOnly DEF RequestLeadership, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITNAppendEntries ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, AppendEntries(i, j)
  PROVE  ITN'
<1>1. LP'  BY LPAppendEntries DEF ITN
<1>2. PICK m : Send(m) /\ m.mtype = AppendEntriesRequest  BY DEF AppendEntries
<1>3. NSN  BY <1>2, SendDomain, MsgDistinct, NSNFrom
<1>4. UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog, stageMatchSeq>>
  BY DEF AppendEntries, serverVars, candidateVars, leaderVars, logVars, stageVars
<1>5. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>4 DEF ITN, PF, PFa
<1>6. PF'  BY <1>3, <1>4, <1>5, PFStatic DEF ITN
<1> QED BY <1>1, <1>6 DEF ITN

LEMMA ITNAdvanceCommitIndex ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, AdvanceCommitIndex(i)
  PROVE  ITN'
<1>1. LP'  BY LPAdvanceCommitIndex DEF ITN
<1>2. UNCHANGED <<messages, currentTerm, state, log, stageLog, voterStageLog, stageMatchSeq>>
  BY DEF AdvanceCommitIndex, serverVars, candidateVars, leaderVars, stageVars
<1>3. NSN  BY <1>2 DEF NSN
<1>4. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>2 DEF ITN, PF, PFa
<1>5. PF'  BY <1>2, <1>3, <1>4, PFStatic DEF ITN
<1> QED BY <1>1, <1>5 DEF ITN

LEMMA ITNDuplicate ==
  ASSUME TypeOK, TypeOK', ITN, NEW m \in DOMAIN messages, DuplicateMessage(m)
  PROVE  ITN'
<1>1. LP'  BY LPDuplicate DEF ITN
<1>2. UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog, stageMatchSeq>>
  BY DEF DuplicateMessage, serverVars, candidateVars, leaderVars, logVars, stageVars
<1>3. NSN  BY SendDomain, NSNFrom DEF DuplicateMessage
<1>4. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>2 DEF ITN, PF, PFa
<1>5. PF'  BY <1>2, <1>3, <1>4, PFStatic DEF ITN
<1> QED BY <1>1, <1>5 DEF ITN

LEMMA ITNDiscardStatic ==
  ASSUME TypeOK, TypeOK', ITN, NEW m, Discard(m),
         UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog, stageMatchSeq, nextIndex, elections>>
  PROVE  ITN'
<1>1. LP'  BY LPDiscard DEF ITN
<1>2. NSN
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain
  <2> QED BY <2>1, NSNFrom
<1>3. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY DEF ITN, PF, PFa
<1>4. PF'  BY <1>2, <1>3, PFStatic DEF ITN
<1> QED BY <1>1, <1>4 DEF ITN

LEMMA ITNDrop ==
  ASSUME TypeOK, TypeOK', ITN, NEW m \in DOMAIN messages, DropMessage(m)
  PROVE  ITN'
BY ITNDiscardStatic DEF DropMessage, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITNDropStale ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m, DropStaleResponse(i, j, m)
  PROVE  ITN'
BY ITNDiscardStatic DEF DropStaleResponse, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITNHandleRLResp ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipResponse(i, j, m)
  PROVE  ITN'
BY ITNDiscardStatic DEF HandleRequestLeadershipResponse, serverVars, candidateVars, leaderVars, logVars, stageVars

LEMMA ITNHandleRLReq ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m, HandleRequestLeadershipRequest(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPHandleRLReq DEF ITN
<1>2. PICK r : Reply(r, m) /\ r.mtype = RequestLeadershipResponse  BY DEF HandleRequestLeadershipRequest
<1>3. NSN  BY <1>2, ReplyDomain, MsgDistinct, NSNFrom
<1>4. UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog, stageMatchSeq>>
  BY DEF HandleRequestLeadershipRequest, candidateVars, leaderVars, logVars, stageVars
<1>5. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>4 DEF ITN, PF, PFa
<1>6. PF'  BY <1>3, <1>4, <1>5, PFStatic DEF ITN
<1> QED BY <1>1, <1>6 DEF ITN

LEMMA ITNHandleAEResp ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesResponse, HandleAppendEntriesResponse(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPHandleAEResp DEF ITN
<1>2. UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog, stageMatchSeq>>
  BY DEF HandleAppendEntriesResponse, serverVars, candidateVars, leaderVars, logVars, stageVars
<1>3. NSN
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendEntriesResponse
  <2> QED BY <2>1, NSNFrom
<1>4. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>2 DEF ITN, PF, PFa
<1>5. PF'  BY <1>2, <1>3, <1>4, PFStatic DEF ITN
<1> QED BY <1>1, <1>5 DEF ITN

LEMMA ITNHandleASEResp ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesResponse, HandleAppendStageEntriesResponse(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPHandleASEResp DEF ITN
<1>2. m.mmatchSeq \in Nat  BY DEF ITN, PF, PFg
<1>3. stageMatchSeq' = [stageMatchSeq EXCEPT ![i][j] = Max({stageMatchSeq[i][j], m.mmatchSeq})]
  BY DEF HandleAppendStageEntriesResponse
<1>4. stageMatchSeq' \in [Server -> [Server -> Nat]]
  <2>1. stageMatchSeq[i][j] \in Nat  BY DEF ITN, PF, PFa
  <2>2. Max({stageMatchSeq[i][j], m.mmatchSeq}) \in Nat  BY <2>1, <1>2, MaxTwo
  <2> QED BY <1>3, <2>2 DEF ITN, PF, PFa
<1>5. UNCHANGED <<currentTerm, state, log, stageLog, voterStageLog>>
  BY DEF HandleAppendStageEntriesResponse, serverVars, candidateVars, leaderVars, logVars
<1>6. NSN
  <2>1. DOMAIN messages' \subseteq DOMAIN messages \cup {}  BY DiscardDomain DEF HandleAppendStageEntriesResponse
  <2> QED BY <2>1, NSNFrom
<1>7. PF'  BY <1>4, <1>5, <1>6, PFStatic DEF ITN
<1> QED BY <1>1, <1>7 DEF ITN

LEMMA ITNHandleRVReq ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         HandleRequestVoteRequest(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPHandleRVReq DEF ITN
<1>2. PF'  BY PFHRVReq DEF ITN
<1> QED BY <1>1, <1>2 DEF ITN

LEMMA ITNHandleRVResp ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = RequestVoteResponse, m.msource = j, m.mdest = i,
         HandleRequestVoteResponse(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPHandleRVResp DEF ITN
<1>2. PF'  BY PFHRVResp DEF ITN
<1> QED BY <1>1, <1>2 DEF ITN

LEMMA ITNHandleASEReq ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendStageEntriesRequest, m.msource = j, m.mdest = i,
         HandleAppendStageEntriesRequest(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPHandleASEReq DEF ITN
<1>2. PF'  BY PFHASEReq DEF ITN
<1> QED BY <1>1, <1>2 DEF ITN

LEMMA ITNAppendStageEntries ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, AppendStageEntries(i, j)
  PROVE  ITN'
<1>1. LP'  BY LPAppendStageEntries DEF ITN
<1>2. PF'  BY PFAppendSE DEF ITN
<1> QED BY <1>1, <1>2 DEF ITN

LEMMA ITNTimeout ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, Timeout(i)
  PROVE  ITN'
<1>1. LP'  BY LPTimeout DEF ITN
<1>2. voterStageLog' = [voterStageLog EXCEPT ![i] = [j \in Server |-> [u \in Nat |-> EmptyStage]]]
      /\ stageMatchSeq' = [stageMatchSeq EXCEPT ![i] = [j \in Server |-> 0]]
      /\ stageLog' = stageLog /\ log' = log /\ messages' = messages
  BY DEF Timeout, logVars, Term
<1>3. voterStageLog' \in [Server -> [Server -> [Nat -> SetS]]]  BY <1>2, EmptyStageS DEF ITN, PF, PFa
<1>4. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>2 DEF ITN, PF, PFa
<1>5. ProlCond
  <2>1. currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]
        /\ state' = [state EXCEPT ![i] = IF state[i] = Follower /\ ProleptorOf(currentTerm[i] + 1) = i
                                         THEN Proleptor ELSE Candidate]
    BY DEF Timeout
  <2>2. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <2>1 DEF TypeOK
  <2>3. \A p \in Server : state'[p] = Proleptor =>
          \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
          \/ currentTerm'[p] > currentTerm[p] /\ ProleptorOf(currentTerm'[p]) = p
    <3> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
                 PROVE  \/ state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
                        \/ currentTerm'[p] > currentTerm[p] /\ ProleptorOf(currentTerm'[p]) = p
      OBVIOUS
    <3>1. CASE p = i
      <4>1. state[i] = Follower /\ ProleptorOf(currentTerm[i] + 1) = i  BY <3>1, <2>1, StateAssm DEF TypeOK
      <4>2. currentTerm'[i] = currentTerm[i] + 1 /\ currentTerm[i] \in Nat  BY <2>1 DEF TypeOK
      <4> QED BY <3>1, <4>1, <4>2, SMT
    <3>2. CASE p # i  BY <3>2, <2>1, <1>2 DEF TypeOK
    <3> QED BY <3>1, <3>2
  <2> QED BY <2>2, <2>3 DEF ProlCond
<1>6. NSN  BY <1>2 DEF NSN
<1>7. \A a \in Server : \A b \in Server : \A u \in Nat :
         Ne(voterStageLog'[a][b][u]) => voterStageLog'[a][b][u] = voterStageLog[a][b][u]
  <2>1. \A a \in Server : \A b \in Server : \A u \in Nat :
           voterStageLog'[a][b][u] = IF a = i THEN EmptyStage ELSE voterStageLog[a][b][u]
    BY <1>2 DEF ITN, PF, PFa
  <2> QED BY <2>1 DEF Ne, EmptyStage
<1>8. FrameHyp0  BY <1>2, <1>3, <1>4, <1>5 DEF FrameHyp0, ProlCond
<1>9. PF'  BY <1>8, <1>6, <1>7, PFFrame DEF ITN
<1> QED BY <1>1, <1>9 DEF ITN

LEMMA ITNUpdateTerm ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages, UpdateTerm(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPUpdateTerm DEF ITN
<1>2. m.mterm \in Nat  BY DEF TypeOK, MsgOK
<1>3. currentTerm' = [currentTerm EXCEPT ![i] = m.mterm] /\ state' = [state EXCEPT ![i] = Follower]
      /\ m.mterm > currentTerm[i]
  BY DEF UpdateTerm
<1>4. UNCHANGED <<messages, log, stageLog, voterStageLog, stageMatchSeq>>
  BY DEF UpdateTerm, candidateVars, leaderVars, logVars, stageVars
<1>5. ProlCond
  <2>1. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <1>2, <1>3 DEF TypeOK
  <2>2. \A p \in Server : state'[p] = Proleptor => state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    <3> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
                 PROVE  state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
      OBVIOUS
    <3>1. p # i  BY <1>3, StateAssm DEF TypeOK
    <3> QED BY <3>1, <1>3, <1>4 DEF TypeOK
  <2> QED BY <2>1, <2>2 DEF ProlCond
<1>6. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>4 DEF ITN, PF, PFa
<1>7. NSN  BY <1>4 DEF NSN
<1>8. PF'  BY <1>4, <1>5, <1>6, <1>7, PFGen DEF ITN
<1> QED BY <1>1, <1>8 DEF ITN

LEMMA ITNBecomeLeader ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, BecomeLeader(i)
  PROVE  ITN'
<1>1. LP'  BY LPBecomeLeaderFromProleptor, LPBecomeLeaderFromCandidate DEF ITN, BecomeLeader
<1>2. PICK xlog : StartLeadership(i, xlog)
  BY DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
<1>3. state' = [state EXCEPT ![i] = Leader] /\ log' = [log EXCEPT ![i] = xlog]
      /\ UNCHANGED <<messages, currentTerm, stageLog, voterStageLog, stageMatchSeq>>
  BY <1>2 DEF StartLeadership, candidateVars, stageVars
<1>4. ProlCond
  <2>1. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <1>3 DEF TypeOK
  <2>2. \A p \in Server : state'[p] = Proleptor => state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    <3> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
                 PROVE  state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
      OBVIOUS
    <3>1. p # i  BY <1>3, StateAssm DEF TypeOK
    <3> QED BY <3>1, <1>3 DEF TypeOK, ITN, LP, L0
  <2> QED BY <2>1, <2>2 DEF ProlCond
<1>5. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>3 DEF ITN, PF, PFa
<1>6. NSN  BY <1>3 DEF NSN
<1>7. PF'  BY <1>3, <1>4, <1>5, <1>6, PFGen DEF ITN
<1> QED BY <1>1, <1>7 DEF ITN

LEMMA ITNClientRequest ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW v \in Value, ClientRequest(i, v)
  PROVE  ITN'
<1>1. LP'  BY LPClientRequest DEF ITN
<1>2. CASE state[i] = Leader
  <2>1. state' = state /\ currentTerm' = currentTerm /\ UNCHANGED <<messages, stageLog, voterStageLog, stageMatchSeq>>
        /\ \A p \in Server : p # i => log'[p] = log[p]
    BY <1>2, StateAssm DEF ClientRequest, serverVars, candidateVars, leaderVars, logVars, stageVars, TypeOK, ITN, LP, L0
  <2>2. ProlCond
    <3>0. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <2>1 DEF TypeOK
    <3>1. \A p \in Server : state'[p] = Proleptor =>
            state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
      <4> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
                   PROVE  state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
        OBVIOUS
      <4>1. p # i  BY <1>2, <2>1, StateAssm
      <4> QED BY <4>1, <2>1
    <3> QED BY <3>0, <3>1 DEF ProlCond
  <2>3. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <2>1 DEF ITN, PF, PFa
  <2>4. NSN  BY <2>1 DEF NSN
  <2>5. PF'  BY <2>1, <2>2, <2>3, <2>4, PFGen DEF ITN
  <2> QED BY <1>1, <2>5 DEF ITN
<1>3. CASE state[i] = Proleptor
  <2>1. votedFor[i] = i  BY <1>3, StateAssm DEF ClientRequest
  <2>2. PF'  BY <2>1, <1>3, PFCreate DEF ITN, LP
  <2> QED BY <1>1, <2>2 DEF ITN
<1> QED BY <1>2, <1>3 DEF ClientRequest

LEMMA ITNHandleAEReq ==
  ASSUME TypeOK, TypeOK', ITN, NEW i \in Server, NEW j \in Server, NEW m \in DOMAIN messages,
         m.mtype = AppendEntriesRequest, HandleAppendEntriesRequest(i, j, m)
  PROVE  ITN'
<1>1. LP'  BY LPHandleAEReq DEF ITN, LP
<1>2. UNCHANGED <<stageLog, voterStageLog, stageMatchSeq>>
  BY DEF HandleAppendEntriesRequest, candidateVars, leaderVars, stageVars
<1>3. \/ /\ state' = state /\ currentTerm' = currentTerm /\ log' = log
      \/ /\ state' = [state EXCEPT ![i] = Follower] /\ currentTerm' = currentTerm /\ log' = log
      \/ /\ state' = state /\ currentTerm' = currentTerm /\ state[i] = Follower
         /\ \E lg : log' = [log EXCEPT ![i] = lg]
  BY DEF HandleAppendEntriesRequest, serverVars, logVars
<1>4. NSN
  <2>1. \/ UNCHANGED messages
        \/ \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
    BY DEF HandleAppendEntriesRequest
  <2>2. CASE UNCHANGED messages  BY <2>2 DEF NSN
  <2>3. CASE \E r : Reply(r, m) /\ r.mtype = AppendEntriesResponse
    <3>1. PICK r : Reply(r, m) /\ r.mtype = AppendEntriesResponse  BY <2>3
    <3> QED BY <3>1, ReplyDomain, MsgDistinct, NSNFrom
  <2> QED BY <2>1, <2>2, <2>3
<1>5. ProlCond
  <2>1. \A p \in Server : currentTerm'[p] >= currentTerm[p]  BY <1>3 DEF TypeOK
  <2>2. \A p \in Server : state'[p] = Proleptor =>
          state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
    <3> SUFFICES ASSUME NEW p \in Server, state'[p] = Proleptor
                 PROVE  state[p] = Proleptor /\ currentTerm'[p] = currentTerm[p] /\ log'[p] = log[p]
      OBVIOUS
    <3>1. CASE state' = state /\ currentTerm' = currentTerm /\ log' = log  BY <3>1
    <3>2. CASE state' = [state EXCEPT ![i] = Follower] /\ currentTerm' = currentTerm /\ log' = log
      <4>1. p # i  BY <3>2, StateAssm DEF TypeOK
      <4> QED BY <4>1, <3>2 DEF TypeOK
    <3>3. CASE state' = state /\ currentTerm' = currentTerm /\ state[i] = Follower /\ \E lg : log' = [log EXCEPT ![i] = lg]
      <4>1. PICK lg : log' = [log EXCEPT ![i] = lg]  BY <3>3
      <4>2. p # i  BY <3>3, StateAssm
      <4> QED BY <3>3, <4>1, <4>2 DEF ITN, LP, L0
    <3> QED BY <1>3, <3>1, <3>2, <3>3
  <2> QED BY <2>1, <2>2 DEF ProlCond
<1>6. stageMatchSeq' \in [Server -> [Server -> Nat]]  BY <1>2 DEF ITN, PF, PFa
<1>7. PF'  BY <1>2, <1>4, <1>5, <1>6, PFGen DEF ITN
<1> QED BY <1>1, <1>7 DEF ITN

THEOREM ITNStep == TypeOK /\ TypeOK' /\ ITN /\ PNext => ITN'
<1> SUFFICES ASSUME TypeOK, TypeOK', ITN, PNext PROVE ITN'  OBVIOUS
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
<1>2. CASE \E i \in Server : Restart(i)  BY <1>2, ITNRestart
<1>3. CASE \E i \in Server : Timeout(i)  BY <1>3, ITNTimeout
<1>4. CASE \E i, j \in Server : RequestVote(i, j)  BY <1>4, ITNRequestVote
<1>5. CASE \E i, j \in Server : RequestLeadership(i, j)  BY <1>5, ITNRequestLeadership
<1>6. CASE \E i \in Server : BecomeLeader(i)  BY <1>6, ITNBecomeLeader
<1>7. CASE \E i \in Server, v \in Value : ClientRequest(i, v)  BY <1>7, ITNClientRequest
<1>8. CASE \E i, j \in Server : AppendStageEntries(i, j)  BY <1>8, ITNAppendStageEntries
<1>9. CASE \E i \in Server : AdvanceCommitIndex(i)  BY <1>9, ITNAdvanceCommitIndex
<1>10. CASE \E i, j \in Server : AppendEntries(i, j)  BY <1>10, ITNAppendEntries
<1>11. CASE \E m \in DOMAIN messages : DuplicateMessage(m)  BY <1>11, ITNDuplicate
<1>12. CASE \E m \in DOMAIN messages : DropMessage(m)  BY <1>12, ITNDrop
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
  <2>5. UpdateTerm(m.mdest, m.msource, m) => ITN'  BY <2>1, <2>2, ITNUpdateTerm
  <2>6. HandleRequestVoteRequest(m.mdest, m.msource, m) => ITN'  BY <2>1, <2>2, ITNHandleRVReq
  <2>7. m.mtype = RequestVoteResponse /\ HandleRequestVoteResponse(m.mdest, m.msource, m) => ITN'
    BY <2>1, <2>2, ITNHandleRVResp
  <2>8. DropStaleResponse(m.mdest, m.msource, m) => ITN'  BY <2>2, ITNDropStale
  <2>9. HandleRequestLeadershipRequest(m.mdest, m.msource, m) => ITN'  BY <2>2, ITNHandleRLReq
  <2>10. HandleRequestLeadershipResponse(m.mdest, m.msource, m) => ITN'  BY <2>2, ITNHandleRLResp
  <2>11. m.mtype = AppendEntriesRequest /\ HandleAppendEntriesRequest(m.mdest, m.msource, m) => ITN'
    BY <2>1, <2>2, ITNHandleAEReq
  <2>12. m.mtype = AppendEntriesResponse /\ HandleAppendEntriesResponse(m.mdest, m.msource, m) => ITN'
    BY <2>1, <2>2, ITNHandleAEResp
  <2>13. m.mtype = AppendStageEntriesRequest /\ HandleAppendStageEntriesRequest(m.mdest, m.msource, m) => ITN'
    BY <2>1, <2>2, ITNHandleASEReq
  <2>14. m.mtype = AppendStageEntriesResponse /\ HandleAppendStageEntriesResponse(m.mdest, m.msource, m) => ITN'
    BY <2>1, <2>2, ITNHandleASEResp
  <2> QED BY <2>1, <2>3, <2>5, <2>6, <2>7, <2>8, <2>9, <2>10, <2>11, <2>12, <2>13, <2>14
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11, <1>12, <1>13

ITNa == ITN /\ \A l \in allLogs : Typed(l)

THEOREM InitITN == PInit => TypeOK /\ ITNa
<1> SUFFICES ASSUME PInit PROVE TypeOK /\ ITNa  OBVIOUS
<1>1. stageLog = [i \in Server |-> [u \in Nat |-> EmptyStage]]
      /\ voterStageLog = [i \in Server |-> [j \in Server |-> [u \in Nat |-> EmptyStage]]]
      /\ stageMatchSeq = [i \in Server |-> [j \in Server |-> 0]]
      /\ currentTerm = [i \in Server |-> 1] /\ state = [i \in Server |-> Follower]
      /\ log = [i \in Server |-> << >>] /\ nextIndex = [i \in Server |-> [j \in Server |-> 1]]
      /\ elections = {} /\ allLogs = {} /\ DOMAIN messages = {}
  BY DEF PInit, Init, InitStageVars, InitServerVars, InitCandidateVars, InitHistoryVars, InitLogVars, InitLeaderVars, Term
<1>2. TypeOK  BY InitInv
<1>3. \A i \in Server : \A u \in Nat : stageLog[i][u] = EmptyStage  BY <1>1
<1>4. \A i, j \in Server : \A u \in Nat : voterStageLog[i][j][u] = EmptyStage  BY <1>1
<1>5. PFa  BY <1>1, EmptyStageS DEF PFa
<1>6. PFb  BY <1>3 DEF PFb, EmptyStage
<1>7. PFc  BY <1>3 DEF PFc, Ne, EmptyStage
<1>8. PFd  BY <1>1, StateAssm DEF PFd
<1>9. PFe  BY <1>1, <1>3 DEF PFe, Ne, EmptyStage
<1>10. PFi  BY <1>4 DEF PFi, Ne, EmptyStage
<1>11. PFj  BY <1>3 DEF PFj, Ne, EmptyStage
<1>12. PF  BY <1>1, <1>5, <1>6, <1>7, <1>8, <1>9, <1>10, <1>11 DEF PF, PFf, PFg, PFh
<1>13. LP
  <2>1. L0  BY <1>1 DEF L0
  <2>2. L1  BY <1>1, TypedEmpty DEF L1
  <2>3. L2  BY <1>1 DEF L2
  <2>4. L6  BY <1>1 DEF L6
  <2>5. L7  BY <1>1 DEF L7
  <2> QED BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF LP
<1> QED BY <1>2, <1>12, <1>13, <1>1 DEF ITNa, ITN

THEOREM ITNaStep == TypeOK /\ TypeOK' /\ ITNa /\ PNext => ITNa'
<1> SUFFICES ASSUME TypeOK, TypeOK', ITNa, PNext PROVE ITNa'  OBVIOUS
<1>1. ITN'  BY ITNStep DEF ITNa
<1>2. \A l \in allLogs' : Typed(l)
  <2>1. allLogs' = allLogs \cup {log[i] : i \in Server}  BY DEF PNext, Next
  <2> QED BY <2>1 DEF ITNa, ITN, LP, L1
<1> QED BY <1>1, <1>2 DEF ITNa

THEOREM ITNThm == PSpec => [](TypeOK /\ Inv /\ ITNa)
<1>1. PInit => TypeOK /\ Inv /\ ITNa
  BY InitInv, InitITN
<1>2. TypeOK /\ Inv /\ ITNa /\ [PNext]_<<vars, vh>> => (TypeOK /\ Inv /\ ITNa)'
  <2> SUFFICES ASSUME TypeOK, Inv, ITNa, [PNext]_<<vars, vh>> PROVE (TypeOK /\ Inv /\ ITNa)'  OBVIOUS
  <2>1. CASE PNext
    <3>1. (TypeOK /\ Inv)'  BY <2>1, StepInv
    <3>2. ITNa'  BY <2>1, <3>1, ITNaStep
    <3> QED BY <3>1, <3>2
  <2>2. CASE UNCHANGED <<vars, vh>>
    BY <2>2 DEF TypeOK, Inv, ITNa, ITN, LP, L0, L1, L2, L6, L7, LMTy, PF, PFa, PFb, PFc, PFd, PFe, PFf, PFg, PFh, PFi, PFj, ASEMsg, RVMsg, vars, serverVars, candidateVars, leaderVars, logVars, stageVars, MsgOK, IsGrant
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, PTL DEF PSpec
=============================================================================
