------------------------------ MODULE ProlepsisD1 ------------------------------
(***************************************************************************)
(* Lemma 8, step 1: the retention invariant KEEP.  If a server's log (at   *)
(* any time) had a prefix l[1..x] then, now, either the server's log still *)
(* has this prefix, or some election of a term between the term of l[x]    *)
(* and the server's current term does not have it.  This is the prophecy-  *)
(* free form of Claim D (Ongaro's step 7) in main.tex.                     *)
(***************************************************************************)
EXTENDS ProlepsisC6

Agr(l, x, f) == \A k \in 1..x : k <= Len(f) => l[k] = f[k]

KeepAt(l, x, f, T, EL) ==
  \/ PreP(l, x, f)
  \/ \E e \in EL : l[x].term < e.eterm /\ e.eterm <= T /\ ~PreP(l, x, e.elog)

KEEP == \A a \in htl : \A x \in 1..Len(a[3]) :
          KeepAt(a[3], x, log[a[1]], currentTerm[a[1]], elections)

LEMMA AgreeOrWit ==
  ASSUME R14, AB5, NEW j \in Server, NEW m \in DOMAIN messages, m.mtype = AppendEntriesRequest,
         m.mterm = currentTerm[j], NEW l, Typed(l), NEW x \in Nat, x >= 1, x <= Len(l),
         PreP(l, x, log[j])
  PROVE  Agr(l, x, m.mlog)
         \/ \E e \in elections : l[x].term < e.eterm /\ e.eterm <= currentTerm[j] /\ ~PreP(l, x, e.elog)
<1>0. /\ <<m.mterm, m.mlog>> \in hl /\ (\E e \in elections : e.eterm = m.mterm /\ e.eleader = m.msource)
      /\ Typed(m.mlog)
      /\ LB /\ JB1 /\ L1 /\ L3 /\ L5 /\ H1 /\ H3 /\ H5 /\ R10 /\ Typed(log[j])
  <2>1. <<m.mterm, m.mlog>> \in hl /\ (\E e \in elections : e.eterm = m.mterm /\ e.eleader = m.msource)
    BY DEF R14, R13, R12, GA, G2
  <2>2. L1 /\ L3 /\ L5  BY DEF R14, R13, R12, R11, R10, R9, HLB
  <2>3. Typed(m.mlog)  BY <2>1, <2>2 DEF L1
  <2> QED BY <2>1, <2>2, <2>3 DEF R14, R13, R12, R11, R10, R9, B7, HB, JB, IT, ITb, I1
<1>1. PICK e0 \in elections : e0.eterm = m.mterm /\ Pre(e0.elog, m.mlog)  BY <1>0 DEF L5
<1>1b. Typed(e0.elog)  BY <1>1 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
<1>1a. e0.eterm = currentTerm[j] /\ Typed(e0.elog) /\ Len(e0.elog) \in Nat /\ currentTerm[j] \in Nat
  BY <1>1, <1>1b, TypedLen DEF R14, R13, R12, R11, R10, R9, B7, TypeOK
<1>2. Len(log[j]) \in Nat /\ x <= Len(log[j]) /\ \A k \in 1..x : l[k] = log[j][k]  BY <1>0, TypedLen DEF PreP
<1>3. l[x].term = log[j][x].term /\ l[x].term <= currentTerm[j]  BY <1>2, <1>0 DEF JB1
<1>4. CASE PreP(l, x, e0.elog)
  <2>1. \A k \in 1..x : k <= Len(m.mlog) => l[k] = m.mlog[k]
    <3> SUFFICES ASSUME NEW k \in 1..x, k <= Len(m.mlog) PROVE l[k] = m.mlog[k]  OBVIOUS
    <3>1. k <= Len(e0.elog) /\ l[k] = e0.elog[k]  BY <1>4, <1>1a DEF PreP
    <3>2. k \in 1..Len(e0.elog)  BY <3>1, <1>2, <1>1a
    <3> QED BY <3>1, <3>2, <1>1 DEF Pre
  <2> QED BY <2>1 DEF Agr
<1>5. CASE ~PreP(l, x, e0.elog)
  <2>1. CASE l[x].term < currentTerm[j]
    <3>1. l[x].term < e0.eterm /\ e0.eterm <= currentTerm[j]  BY <2>1, <1>1a, SMT
    <3> QED BY <3>1, <1>5
  <2>2. CASE l[x].term = currentTerm[j]
    <3>1. log[j] \in AL  BY DEF AL
    <3>2. CASE ~log[j][x].canonicalized
      <4>1. PICK a \in hl : a[1] = log[j][x].term /\ PreP(log[j], x, a[2])
        BY <3>1, <3>2, <1>2, <1>0 DEF LB, LA, LAone, LApos
      <4>2. Typed(a[2]) /\ a[1] = m.mterm  BY <4>1, <1>3, <2>2, <1>0 DEF L1
      <4>3. Pre(a[2], m.mlog) \/ Pre(m.mlog, a[2])  BY <4>2, <1>0 DEF L3
      <4>4. Len(a[2]) \in Nat /\ Len(m.mlog) \in Nat  BY <4>2, <1>0, TypedLen
      <4>5. CASE Pre(a[2], m.mlog)
        <5> SUFFICES ASSUME NEW k \in 1..x, k <= Len(m.mlog) PROVE l[k] = m.mlog[k]  BY DEF Agr
        <5>1. k <= Len(a[2]) /\ log[j][k] = a[2][k]  BY <4>1, <4>4 DEF PreP
        <5> QED BY <5>1, <4>5, <1>2, <4>4 DEF Pre
      <4>6. CASE Pre(m.mlog, a[2])
        <5> SUFFICES ASSUME NEW k \in 1..x, k <= Len(m.mlog) PROVE l[k] = m.mlog[k]  BY DEF Agr
        <5>1. k <= Len(a[2]) /\ log[j][k] = a[2][k]  BY <4>1, <4>4 DEF PreP
        <5>2. k \in 1..Len(m.mlog) /\ m.mlog[k] = a[2][k]  BY <4>6, <4>4, <5>1, <1>2 DEF Pre
        <5> QED BY <5>1, <5>2, <1>2
      <4> QED BY <4>3, <4>5, <4>6
    <3>3. CASE log[j][x].canonicalized
      <4>1. PICK b \in hb : b[2] = log[j][x].term /\ PreP(log[j], x, Sx(b))
        BY <3>1, <3>3, <1>2, <1>0 DEF LB, LBb, LBone, LBpos
      <4>2. e0.eterm = log[j][x].term  BY <1>1, <1>3, <2>2
      <4>3. PICK a2 \in hb : a2[1] = e0.eleader /\ a2[2] = e0.eterm
        BY <3>1, <3>3, <1>2, <4>2, <1>0, ElecOfCanonTerm DEF R10, LB
      <4>4. b[1] = a2[1]  BY <4>1, <4>2, <4>3, <1>0 DEF H1
      <4>5. b = a2  BY <4>1, <4>2, <4>3, <4>4, <1>0 DEF H3
      <4>6. e0.elog = a2[3] \o CanonicalLogEntries(stageEntries[e0.eleader], e0.eterm)  BY <4>3, <1>0 DEF H5
      <4>7. e0.elog = Sx(b)  BY <4>5, <4>6, <4>3 DEF Sx
      <4>8. PreP(l, x, e0.elog)
        <5>1. x <= Len(Sx(b)) /\ \A k \in 1..x : log[j][k] = Sx(b)[k]  BY <4>1 DEF PreP
        <5> QED BY <5>1, <4>7, <1>2 DEF PreP
      <4> QED BY <4>8, <1>5
    <3> QED BY <3>2, <3>3
  <2> QED BY <1>3, <2>1, <2>2
<1> QED BY <1>4, <1>5

LEMMA TermMono ==
  ASSUME TypeOK, Inv, IT, PNext
  PROVE  \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ currentTerm[k] <= currentTerm'[k]
<1>0. TypeOK'  BY StepInv
<1>1. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat  BY <1>0 DEF TypeOK
<1>2. TermCls  BY TermCls
<1>3. CASE currentTerm' = currentTerm  BY <1>3, <1>1
<1>4. CASE \E i \in Server : Timeout(i)
  <2>1. PICK i \in Server : Timeout(i)  BY <1>4
  <2>2. currentTerm' = [currentTerm EXCEPT ![i] = currentTerm[i] + 1]  BY <2>1 DEF Timeout
  <2> QED BY <2>2, <1>1 DEF TypeOK
<1>5. CASE \E i, j \in Server : \E m \in DOMAIN messages : UpdateTerm(i, j, m)
  <2>1. PICK i \in Server, j \in Server, m \in DOMAIN messages : UpdateTerm(i, j, m)  BY <1>5
  <2>2. m.mterm > currentTerm[i] /\ currentTerm' = [currentTerm EXCEPT ![i] = m.mterm]  BY <2>1 DEF UpdateTerm
  <2> QED BY <2>2, <1>1 DEF TypeOK
<1> QED BY <1>2, <1>3, <1>4, <1>5 DEF TermCls

LEMMA HAER2 ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW m, HandleAppendEntriesRequest(i, j, m)
  PROVE  \/ UNCHANGED log
         \/ /\ m.mterm = currentTerm[i] /\ m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
            /\ log[i][m.mprevLogIndex + 1].term # m.mentries[1].term
            /\ log' = [log EXCEPT ![i] = [k \in 1..(Len(log[i]) - 1) |-> log[i][k]]]
         \/ /\ m.mterm = currentTerm[i] /\ m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex
            /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
BY DEF HandleAppendEntriesRequest, serverVars, logVars

THEOREM KeepInit == TInit => KEEP
<1> SUFFICES ASSUME TInit PROVE KEEP  OBVIOUS
<1>1. log = [i \in Server |-> << >>] /\ htl = {<<k, currentTerm[k], log[k]>> : k \in Server}
  BY DEF TInit, SInit, RInit, QInit, PInit, Init, InitLogVars
<1> QED BY <1>1 DEF KEEP

THEOREM KeepStep ==
  ASSUME R14, AB5, KEEP, TNext
  PROVE  KEEP'
<1>P. PNext  BY DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT /\ JB1  BY DEF R14, R13, R12, R11, R10, R9, B7, JB
<1>1. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ currentTerm[k] <= currentTerm'[k]
  BY <1>P, <1>0, TermMono
<1>2. elections \subseteq elections'  BY <1>P, <1>0, ElecMono
<1>3. htl' = htl \cup {<<k, currentTerm'[k], log'[k]>> : k \in Server}  BY DEF TNext, SNext
<1>3a. \A a \in htl : a[1] \in Server /\ a[2] \in Nat /\ Typed(a[3])  BY DEF R14, R13, R12, GA, G1c
<1>0a. IT'  BY <1>P, ITStep DEF R14, R13, R12, R11, R10, R9, B7
<1>0b. DOMAIN log = Server /\ DOMAIN log' = Server  BY <1>0, <1>0a DEF IT, ITb, I0
<1>2b. \A e \in elections : e.eterm \in Nat  BY <1>0 DEF IT, ITb, I7
<1>3b. \A k \in Server : Typed(log[k]) /\ Typed(log'[k])  BY <1>0, <1>0a DEF IT, ITb, I1
<1>4. LogCases  BY <1>P, <1>0, LogStep
<1> SUFFICES ASSUME NEW a \in htl', NEW x \in 1..Len(a[3])
             PROVE  KeepAt(a[3], x, log'[a[1]], currentTerm'[a[1]], elections')
  BY DEF KEEP
<1>5. CASE a \notin htl
  <2>1. PICK k \in Server : a = <<k, currentTerm'[k], log'[k]>>  BY <1>3, <1>5
  <2>2. PreP(log'[k], x, log'[k])
    <3>1. Len(log'[k]) \in Nat  BY <2>1, <1>3b, TypedLen
    <3> QED BY <2>1, <3>1 DEF PreP
  <2> QED BY <2>1, <2>2 DEF KeepAt
<1>6. CASE a \in htl
  <2>1a. PICK k \in Server : k = a[1]  BY <1>6, <1>3a
  <2>1b. PICK l : l = a[3]  OBVIOUS
  <2>1. k = a[1] /\ l = a[3] /\ Typed(l) /\ a[2] \in Nat  BY <1>6, <1>3a, <2>1a, <2>1b
  <2>1a. Len(l) \in Nat /\ x \in Nat /\ x >= 1 /\ x <= Len(l)  BY <2>1, TypedLen
  <2>2. KeepAt(l, x, log[k], currentTerm[k], elections)  BY <2>1, <1>6 DEF KEEP
  <2>3. CASE \E e \in elections : l[x].term < e.eterm /\ e.eterm <= currentTerm[k] /\ ~PreP(l, x, e.elog)
    <3>1. PICK e \in elections : l[x].term < e.eterm /\ e.eterm <= currentTerm[k] /\ ~PreP(l, x, e.elog)  BY <2>3
    <3>2. e \in elections' /\ e.eterm <= currentTerm'[k]  BY <3>1, <1>1, <1>2, <1>2b, <2>1, SMT
    <3> QED BY <3>1, <3>2, <2>1 DEF KeepAt
  <2>4. CASE PreP(l, x, log[k])
    <3>0. Len(log[k]) \in Nat /\ \A kk \in 1..x : l[kk] = log[k][kk]  BY <2>4, <1>3b, TypedLen DEF PreP
    <3>1. CASE log' = log  BY <3>1, <2>4, <2>1 DEF KeepAt
    <3>2. CASE \E i \in Server, v \in Value : state[i] = Leader /\ ClientRequest(i, v)
      <4>1. PICK i \in Server, v \in Value : state[i] = Leader /\ ClientRequest(i, v)  BY <3>2
      <4>2. StepL  BY <4>1, <1>0, LClientRequest
      <4>3. CASE k = i
        <5>1. state'[k] = Leader  BY <4>1, <4>3 DEF ClientRequest, serverVars
        <5>2. Pre(log[k], log'[k])  BY <4>2, <5>1, <4>1, <4>3, StateAssm DEF StepL
        <5>3. PreP(l, x, log'[k])
          <6>1. Len(log[k]) \in Nat /\ Len(log'[k]) \in Nat  BY <1>3b, TypedLen
          <6> QED BY <5>2, <2>4, <3>0, <6>1, <2>1a DEF PreP, Pre
        <5> QED BY <5>3, <2>1 DEF KeepAt
      <4>4. CASE k # i
        <5>0. log' = log \/ \E ll : log' = [log EXCEPT ![i] = ll]  BY <4>1 DEF ClientRequest, logVars
        <5>1. log'[k] = log[k]  BY <5>0, <4>4, <1>0b
        <5> QED BY <5>1, <2>4, <2>1 DEF KeepAt
      <4> QED BY <4>3, <4>4
    <3>3. CASE \E i \in Server : BecomeLeader(i)
      <4>1. PICK i \in Server : BecomeLeader(i)  BY <3>3
      <4>2. state[i] \in {Candidate, Proleptor} /\ (\E xlog : StartLeadership(i, xlog))
        BY <4>1 DEF BecomeLeader, BecomeLeaderFromCandidate, BecomeLeaderFromProleptor
      <4>3. PICK xlog : StartLeadership(i, xlog)  BY <4>2
      <4>4. log' = [log EXCEPT ![i] = xlog] /\ currentTerm' = currentTerm
            /\ elections' = elections \cup {[eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog,
                                              evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]}
        BY <4>3 DEF StartLeadership
      <4>5. CASE k # i
        <5>1. log'[k] = log[k]  BY <4>4, <4>5, <1>0b
        <5> QED BY <5>1, <2>4, <2>1 DEF KeepAt
      <4>6. CASE k = i
        <5>0. log'[k] = xlog  BY <4>4, <4>6, <1>0b
        <5>1. CASE PreP(l, x, xlog)  BY <5>1, <5>0, <2>1 DEF KeepAt
        <5>2. CASE ~PreP(l, x, xlog)
          <6>1. l[x].term < currentTerm[i]
            <7>1. l[x] = log[i][x] /\ x \in 1..Len(log[i])  BY <3>0, <4>6, <2>1a, <2>4 DEF PreP
            <7> QED BY <7>1, <4>2, <4>6, <1>0 DEF JB1
          <6>2. LET en == [eterm |-> currentTerm[i], eleader |-> i, elog |-> xlog, evotes |-> votesGranted[i], evoterLog |-> voterLog[i]]
                IN /\ en \in elections' /\ l[x].term < en.eterm /\ en.eterm <= currentTerm'[k] /\ ~PreP(l, x, en.elog)
            BY <6>1, <5>2, <4>4, <4>6, <1>1 DEF TypeOK
          <6> QED BY <6>2, <2>1 DEF KeepAt
        <5> QED BY <5>1, <5>2
      <4> QED BY <4>5, <4>6
    <3>4. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
                 m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)
      <4>1. PICK i \in Server, j \in Server, m \in DOMAIN messages :
                 m.mtype = AppendEntriesRequest /\ m.mdest = i /\ HandleAppendEntriesRequest(i, j, m)  BY <3>4
      <4>2. \/ UNCHANGED log
            \/ /\ m.mterm = currentTerm[i] /\ m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
               /\ log[i][m.mprevLogIndex + 1].term # m.mentries[1].term
               /\ log' = [log EXCEPT ![i] = [kk \in 1..(Len(log[i]) - 1) |-> log[i][kk]]]
            \/ /\ m.mterm = currentTerm[i] /\ m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex
               /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
        BY <4>1, HAER2
      <4>3. CASE UNCHANGED log  BY <4>3, <2>4, <2>1 DEF KeepAt
      <4>4. CASE k # i /\ ~(UNCHANGED log)
        <5>1. log'[k] = log[k]  BY <4>2, <4>4, <1>0 DEF IT, ITb, I0
        <5> QED BY <5>1, <2>4, <2>1 DEF KeepAt
      <4>5. CASE k = i /\ ~(UNCHANGED log)
        <5>0. m.mterm = currentTerm[i]  BY <4>2, <4>5
        <5>1. Agr(l, x, m.mlog) \/ \E e \in elections : l[x].term < e.eterm /\ e.eterm <= currentTerm[i] /\ ~PreP(l, x, e.elog)
          BY <4>1, <4>5, <5>0, <2>1, <2>1a, <2>4, AgreeOrWit
        <5>2. CASE \E e \in elections : l[x].term < e.eterm /\ e.eterm <= currentTerm[i] /\ ~PreP(l, x, e.elog)
          <6>1. PICK e \in elections : l[x].term < e.eterm /\ e.eterm <= currentTerm[i] /\ ~PreP(l, x, e.elog)  BY <5>2
          <6>2. e \in elections' /\ e.eterm <= currentTerm'[k]  BY <6>1, <1>1, <1>2, <1>2b, <4>5, SMT
          <6> QED BY <6>1, <6>2, <2>1 DEF KeepAt
        <5>3. CASE Agr(l, x, m.mlog)
          <6>0. m.mprevLogIndex \in Nat /\ (m.mentries # << >> => m.mprevLogIndex + 1 <= Len(m.mlog))
                /\ (m.mentries # << >> => m.mentries[1] = m.mlog[m.mprevLogIndex + 1])
            BY <4>1 DEF R14, AB5, AE2, R13, R12, R11, R10, R9, B7, MB, M2, M2one
          <6>1. CASE m.mterm = currentTerm[i] /\ m.mentries # << >> /\ Len(log[i]) >= m.mprevLogIndex + 1
                     /\ log[i][m.mprevLogIndex + 1].term # m.mentries[1].term
                     /\ log' = [log EXCEPT ![i] = [kk \in 1..(Len(log[i]) - 1) |-> log[i][kk]]]
            <7>1. x <= Len(log[i]) - 1
              <8> SUFFICES ASSUME ~(x <= Len(log[i]) - 1) PROVE FALSE  OBVIOUS
              <8>1. x = Len(log[i])  BY <3>0, <2>4, <2>1a, <4>5 DEF PreP
              <8>2. m.mprevLogIndex + 1 \in 1..x  BY <6>0, <6>1, <8>1, <3>0
              <8>3. l[m.mprevLogIndex + 1] = m.mlog[m.mprevLogIndex + 1]  BY <8>2, <6>0, <6>1, <5>3 DEF Agr
              <8>4. l[m.mprevLogIndex + 1] = log[i][m.mprevLogIndex + 1]  BY <8>2, <3>0, <4>5
              <8> QED BY <8>3, <8>4, <6>0, <6>1
            <7>2a. Len(log[i]) - 1 \in Nat /\ Len(log[i]) - 1 <= Len(log[i]) /\ Typed(log[i])  BY <6>0, <6>1, <3>0, <4>5, <1>3b, SMT
            <7>2b. Typed([kk \in 1..(Len(log[i]) - 1) |-> log[i][kk]]) /\ Len([kk \in 1..(Len(log[i]) - 1) |-> log[i][kk]]) = Len(log[i]) - 1
                   /\ \A kk \in 1..(Len(log[i]) - 1) : [k2 \in 1..(Len(log[i]) - 1) |-> log[i][k2]][kk] = log[i][kk]
              BY <7>2a, TypedPrefix
            <7>2. Typed(log'[i]) /\ Len(log'[i]) = Len(log[i]) - 1 /\ \A kk \in 1..(Len(log[i]) - 1) : log'[i][kk] = log[i][kk]
              BY <6>1, <7>2b, <1>0b
            <7>3. PreP(l, x, log'[k])  BY <7>1, <7>2, <3>0, <4>5, <2>1a DEF PreP
            <7> QED BY <7>3, <2>1 DEF KeepAt
          <6>2. CASE m.mterm = currentTerm[i] /\ m.mentries # << >> /\ Len(log[i]) = m.mprevLogIndex
                     /\ log' = [log EXCEPT ![i] = Append(log[i], m.mentries[1])]
            <7>1a. Typed(m.mentries)  BY <4>1 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I6, MTy
            <7>1c. Len(m.mentries) \in Nat  BY <7>1a, TypedLen
            <7>1d. PICK S : m.mentries \in Seq(S)  BY <7>1a DEF Typed, IsSeq
            <7>1b. Len(m.mentries) \in Nat /\ Len(m.mentries) >= 1  BY <7>1c, <7>1d, <6>2, EmptySeq, SMT
            <7>1. Ent(m.mentries[1])  BY <7>1a, <7>1b DEF Typed
            <7>2a. Typed(Append(log[i], m.mentries[1])) /\ Len(Append(log[i], m.mentries[1])) = Len(log[i]) + 1
                   /\ \A kk \in 1..Len(log[i]) : Append(log[i], m.mentries[1])[kk] = log[i][kk]
              BY <1>3b, <4>5, <7>1, TypedAppend
            <7>2. Typed(log'[i]) /\ Len(log'[i]) = Len(log[i]) + 1 /\ \A kk \in 1..Len(log[i]) : log'[i][kk] = log[i][kk]
              BY <6>2, <7>2a, <1>0b
            <7>3a. x <= Len(log[i]) /\ \A kk \in 1..x : l[kk] = log[i][kk]  BY <2>4, <4>5 DEF PreP
            <7>3e. Len(log[i]) \in Nat  BY <3>0, <4>5
            <7>3c. x <= Len(log'[i])  BY <7>2, <7>3a, <7>3e, <2>1a, SMT
            <7>3d. \A kk \in 1..x : l[kk] = log'[i][kk]
              <8> SUFFICES ASSUME NEW kk \in 1..x PROVE l[kk] = log'[i][kk]  OBVIOUS
              <8>1. kk \in 1..Len(log[i])  BY <7>3a, <7>3e, <2>1a, SMT
              <8> QED BY <8>1, <7>2, <7>3a
            <7>3b. x <= Len(log'[i]) /\ \A kk \in 1..x : l[kk] = log'[i][kk]  BY <7>3c, <7>3d
            <7>3. PreP(l, x, log'[k])  BY <7>3b, <4>5 DEF PreP
            <7> QED BY <7>3, <2>1 DEF KeepAt
          <6> QED BY <4>2, <4>5, <6>1, <6>2
        <5> QED BY <5>1, <5>2, <5>3
      <4> QED BY <4>3, <4>4, <4>5
    <3> QED BY <1>4, <3>1, <3>2, <3>3, <3>4 DEF LogCases
  <2> QED BY <2>2, <2>3, <2>4 DEF KeepAt
<1> QED BY <1>5, <1>6

THEOREM FactKeep == TSpec => [](R14 /\ AB5 /\ KEEP)
<1>1. TSpec => [](R14 /\ AB5)  BY FactAB5
<1>2. TInit => KEEP  BY KeepInit
<1>3. R14 /\ AB5 /\ KEEP /\ [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> => KEEP'
  <2> SUFFICES ASSUME R14, AB5, KEEP, [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>> PROVE KEEP'  OBVIOUS
  <2>1. CASE TNext  BY <2>1, KeepStep
  <2>2. CASE UNCHANGED <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>
    <3>1. UNCHANGED <<log, currentTerm, elections, htl>>
      BY <2>2 DEF vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF KEEP, KeepAt
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF TSpec

=============================================================================
