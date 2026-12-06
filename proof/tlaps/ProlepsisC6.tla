------------------------------ MODULE ProlepsisC6 ------------------------------
(***************************************************************************)
(* Commit part, step 6: the definition of "immediately committed" (main.tex*)
(* section "commit") over the history variables, the statement of Lemma 8  *)
(* (Leader Completeness) as a state predicate L8, and the final property.  *)
(***************************************************************************)
EXTENDS ProlepsisC5

\* the log l has an entry of term t at position x  (the entry <x,t> of main.tex)
Has(l, x, t) == x \in Nat /\ x >= 1 /\ x <= Len(l) /\ l[x].term = t

\* (a) quorum of matching logs: E_t exists, <x,t> was in the leader's log during term t,
\*     and a set sub with sub \cup {leader} a Quorum sent successful responses with mmatchIndex >= x.
ICa(x, t) ==
  \E e \in elections :
    /\ e.eterm = t
    /\ \E lg : /\ <<t, lg>> \in hl /\ Has(lg, x, t)
    /\ \E sub \in SUBSET Server :
         /\ (sub \cup {e.eleader}) \in Quorum
         /\ \A j \in sub : \E r \in hm :
              /\ r.mtype = AppendEntriesResponse /\ r.msuccess
              /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchIndex >= x

\* (b) n-1 acknowledgements of a stage entry: E_t is the proleption of p_t, <k,t> is a created
\*     stage entry (x = baseIndex + k) and R \cup {p_t} is a SuperQuorum of acknowledging servers.
ICb(x, t) ==
  \E e \in elections :
    /\ e.eterm = t
    /\ \E b \in hb : b[1] = e.eleader /\ b[2] = t
    /\ \E se \in stageEntries[e.eleader] :
         /\ se.term = t /\ x = se.baseIndex + se.seq
         /\ \E R \in SUBSET Server :
              /\ (R \cup {e.eleader}) \in SuperQuorum
              /\ \A j \in R \ {e.eleader} : \E r \in hm :
                   /\ r.mtype = AppendStageEntriesResponse
                   /\ r.msource = j /\ r.mdest = e.eleader /\ r.mterm = t /\ r.mmatchSeq >= se.seq

IC(x, t) == ICa(x, t) \/ ICb(x, t)

\* Lemma 8 (Leader Completeness): an immediately committed entry <x,t> is in the log E.elog of every
\* election of a larger term.
L8 == \A x \in Nat, t \in Nat : IC(x, t) => \A e \in elections : e.eterm > t => Has(e.elog, x, t)

\* State Machine Safety (same-time form; the stronger SM1..SM4 of Lemma H are the ingredients).
SMS == \A i, j \in Server : \A x \in Nat : (x >= 1 /\ x <= commitIndex[i] /\ x <= commitIndex[j]) =>
          (x <= Len(log[i]) /\ x <= Len(log[j]) /\ log[i][x] = log[j][x])

=============================================================================
