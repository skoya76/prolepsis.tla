------------------------------ MODULE ProlepsisH4 ------------------------------
(***************************************************************************)
(* Lemma H part 4: certificates for commitIndex, stability of IC, transfer *)
(* of certificates along steps.                                            *)
(***************************************************************************)
EXTENDS ProlepsisH3

CP(l, c, P) == c <= Len(l) /\ \A k \in 1..c : l[k] = P[k]
Cert(l, c, T) == \E x \in Nat, t \in Nat, P \in AL :
                    IC(x, t) /\ Has(P, x, t) /\ c <= x /\ t <= T /\ CP(l, c, P)
dt(i) == IF state[i] \in {Candidate, Proleptor} THEN currentTerm[i] - 1 ELSE currentTerm[i]

SM1 == \A i \in Server : commitIndex[i] <= Len(log[i])
SM2 == \A i \in Server : commitIndex[i] > 0 => Cert(log[i], commitIndex[i], dt(i))
SM3 == \A m \in DOMAIN messages : (m.mtype = AppendEntriesRequest /\ m.mcommitIndex > 0) =>
                                   Cert(m.mlog, m.mcommitIndex, m.mterm)
LHB == SM1 /\ SM2 /\ SM3

LEMMA StepMono ==
  ASSUME R14, AB5, TNext
  PROVE  /\ hm \subseteq hm' /\ hl \subseteq hl' /\ hb \subseteq hb' /\ elections \subseteq elections'
         /\ (\A k \in Server : stageEntries[k] \subseteq stageEntries'[k])
         /\ (\A l : l \in AL => l \in AL')
         /\ PNext
<1>0. PNext /\ hm \subseteq hm' /\ hl \subseteq hl' /\ elections \subseteq elections'  BY StepFacts
<1>1. hb \subseteq hb'  BY DEF TNext, SNext, RNext, QNext
<1>2. \A k \in Server : stageEntries[k] \subseteq stageEntries'[k]
  <2>0. TypeOK /\ IT  BY DEF R14, R13, R12, R11, R10, R9, B7
  <2>1. SStepCases  BY <1>0, <2>0, SStep
  <2>2. CASE stageEntries' = stageEntries  BY <2>2
  <2>3. CASE \E i \in Server, v \in Value : state[i] = Proleptor /\ votedFor[i] = i /\ ClientRequest(i, v)
              /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup
              {[term |-> currentTerm[i],
                seq |-> MaxStageEntrySeq(stageEntries[i], currentTerm[i]) + 1,
                baseIndex |-> Len(log[i]), baseTerm |-> LastTerm(log[i]), value |-> v]}]
    BY <2>3 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I0
  <2>4. CASE \E i \in Server, j \in Server : \E m \in DOMAIN messages :
       /\ m.mtype = AppendStageEntriesRequest /\ m.mdest = i /\ m.msource = j
       /\ m.mterm <= currentTerm[i] /\ ASEAcc(i, j, m)
       /\ votedFor' = [votedFor EXCEPT ![i] = j]
       /\ stageEntries' = [stageEntries EXCEPT ![i] = stageEntries[i] \cup {m.mentry}]
       /\ UNCHANGED <<state, currentTerm, log>>
    BY <2>4 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I0
  <2> QED BY <2>1, <2>2, <2>3, <2>4 DEF SStepCases
<1>3. \A l : l \in AL => l \in AL'
  <2> SUFFICES ASSUME NEW l, l \in AL PROVE l \in AL'  OBVIOUS
  <2>1. allLogs' = allLogs \cup {log[i] : i \in Server}  BY <1>0 DEF PNext, Next
  <2> QED BY <2>1 DEF AL
<1> QED BY <1>0, <1>1, <1>2, <1>3

LEMMA ICMono ==
  ASSUME R14, AB5, TNext, NEW x, NEW t, IC(x, t)
  PROVE  IC(x, t)'
<1>0. hm \subseteq hm' /\ hl \subseteq hl' /\ hb \subseteq hb' /\ elections \subseteq elections'
      /\ (\A k \in Server : stageEntries[k] \subseteq stageEntries'[k])  BY StepMono
<1>1. CASE ICa(x, t)
  <2>1. PICK e \in elections : /\ e.eterm = t /\ (\E lg : /\ <<t, lg>> \in hl /\ Has(lg, x, t))
         /\ \E sub \in SUBSET Server : (sub \cup {e.eleader}) \in Quorum
              /\ \A j \in sub : \E r \in hm : r.mtype = AppendEntriesResponse /\ r.msuccess
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchIndex >= x
    BY <1>1 DEF ICa
  <2>2. PICK lg : <<t, lg>> \in hl /\ Has(lg, x, t)  BY <2>1
  <2>3. PICK sub \in SUBSET Server : (sub \cup {e.eleader}) \in Quorum
              /\ \A j \in sub : \E r \in hm : r.mtype = AppendEntriesResponse /\ r.msuccess
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchIndex >= x
    BY <2>1
  <2>4. e \in elections' /\ <<t, lg>> \in hl'  BY <2>1, <2>2, <1>0
  <2>5. \A j \in sub : \E r \in hm' : r.mtype = AppendEntriesResponse /\ r.msuccess
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchIndex >= x
    BY <2>3, <1>0
  <2>6. ICa(x, t)'  BY <2>1, <2>2, <2>3, <2>4, <2>5 DEF ICa
  <2> QED BY <2>6 DEF IC
<1>2. CASE ICb(x, t)
  <2>1. PICK e \in elections : /\ e.eterm = t /\ (\E b \in hb : b[1] = e.eleader /\ b[2] = t)
         /\ \E se \in stageEntries[e.eleader] : /\ se.term = t /\ x = se.baseIndex + se.seq
              /\ \E R \in SUBSET Server : (R \cup {e.eleader}) \in SuperQuorum
                /\ \A j \in R \ {e.eleader} : \E r \in hm : r.mtype = AppendStageEntriesResponse
                      /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
    BY <1>2 DEF ICb
  <2>2. e.eleader \in Server  BY <2>1 DEF R14, R13, R12, R11, R10, R9, B7, IT, ITb, I7
  <2>3. PICK b \in hb : b[1] = e.eleader /\ b[2] = t  BY <2>1
  <2>4. PICK se \in stageEntries[e.eleader] : /\ se.term = t /\ x = se.baseIndex + se.seq
              /\ \E R \in SUBSET Server : (R \cup {e.eleader}) \in SuperQuorum
                /\ \A j \in R \ {e.eleader} : \E r \in hm : r.mtype = AppendStageEntriesResponse
                      /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
    BY <2>1
  <2>5. PICK R \in SUBSET Server : (R \cup {e.eleader}) \in SuperQuorum
                /\ \A j \in R \ {e.eleader} : \E r \in hm : r.mtype = AppendStageEntriesResponse
                      /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
    BY <2>4
  <2>5a. stageEntries[e.eleader] \subseteq stageEntries'[e.eleader]  BY <2>2, <1>0
  <2>6. e \in elections' /\ b \in hb' /\ se \in stageEntries'[e.eleader]  BY <2>1, <2>3, <2>4, <2>5a, <1>0
  <2>7. \A j \in R \ {e.eleader} : \E r \in hm' : r.mtype = AppendStageEntriesResponse
                      /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq
    BY <2>5, <1>0
  <2>8. ICb(x, t)'  BY <2>1, <2>3, <2>4, <2>5, <2>6, <2>7 DEF ICb
  <2> QED BY <2>8 DEF IC
<1> QED BY <1>1, <1>2 DEF IC

\* transfer of a certificate: same witness P, smaller index, larger bound, retained prefix
LEMMA CertXfer ==
  ASSUME R14, AB5, TNext, NEW l, NEW c \in Nat, NEW T \in Int, Cert(l, c, T),
         NEW l2, NEW c2 \in Nat, NEW T2 \in Int, c2 <= c, T <= T2, c2 <= Len(l2), \A k \in 1..c2 : l2[k] = l[k]
  PROVE  Cert(l2, c2, T2)'
<1>1. PICK x \in Nat, t \in Nat, P \in AL : IC(x, t) /\ Has(P, x, t) /\ c <= x /\ t <= T /\ CP(l, c, P)  BY DEF Cert
<1>2. IC(x, t)'  BY <1>1, ICMono
<1>3. P \in AL'  BY <1>1, StepMono
<1>4. CP(l2, c2, P)
  <2>1. \A k \in 1..c2 : l2[k] = P[k]
    <3> SUFFICES ASSUME NEW k \in 1..c2 PROVE l2[k] = P[k]  OBVIOUS
    <3>1. k \in 1..c  BY <1>1, SMT
    <3>2. l2[k] = l[k]  OBVIOUS
    <3>3. l[k] = P[k]  BY <3>1, <1>1 DEF CP
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1 DEF CP
<1>5a. c2 <= x  BY <1>1, SMT
<1>5b. t <= T2  BY <1>1, SMT
<1>5. Has(P, x, t)' /\ CP(l2, c2, P)'  BY <1>1, <1>4 DEF Has, CP
<1> QED BY <1>1, <1>2, <1>3, <1>5, <1>5a, <1>5b DEF Cert

\* Log Matching corollary as a state predicate (so that it can be assumed in the next state)
LMAg == \A l1 \in AL, l2 \in AL : \A x \in Nat :
          (x >= 1 /\ x <= Len(l1) /\ x <= Len(l2) /\ l1[x].term = l2[x].term) => \A k \in 1..x : l1[k] = l2[k]

THEOREM LMAgFact == R14 => LMAg
BY LMAgree DEF LMAg

=============================================================================
