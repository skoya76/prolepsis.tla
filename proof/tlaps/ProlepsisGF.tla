------------------------------ MODULE ProlepsisGF ------------------------------
(***************************************************************************)
(* Lemma 8, step 3: the ghost facts GF used by the static proof of Lemma 8.*)
(* Each GFxx is an invariant of USpec (to be proved in its own module that *)
(* EXTENDS ProlepsisGF and proves  USpec => [](R15 /\ HKB /\ GFxx)).       *)
(***************************************************************************)
EXTENDS ProlepsisD2

\* the set of stage entries a candidate canonicalizes, from a voter-stage-entry table VS
ZOfVS(VS) == {entry \in UNION {VS[j] : j \in Server} :
                 ({j \in Server : entry \in VS[j]} \cup {ProleptorOf(entry.term)}) \in Quorum}

\* A1, A2: the elog of an election has only canonicalized entries of its own term or later-than-base
\* ordinary entries of smaller terms; its votes are a quorum.
GFA1 == \A e \in elections : \A k \in 1..Len(e.elog) :
          ~e.elog[k].canonicalized => e.elog[k].term < e.eterm
GFA2 == \A e \in elections : e.evotes \in Quorum

\* A3: a candidate election e has its base-log record a in hc, a voter-table record z in hz,
\* and elog = Canonicalize(log, Z).
GFA3 == \A e \in elections : (\E a \in hc : a[1] = e.eleader /\ a[2] = e.eterm) =>
          \E a \in hc : \E z \in hz :
             /\ a[1] = e.eleader /\ a[2] = e.eterm /\ z[1] = e.eleader /\ z[2] = e.eterm
             /\ IsLogReadyForLeadership(a[3], ZOfVS(z[3]))
             /\ e.elog = Canonicalize(a[3], ZOfVS(z[3]))

\* A4: every voter counted for a candidate election reported all of its past stage entries; the
\* candidate recorded them in the table z[3] of the election.
GFA4 == \A e \in elections : (\E a \in hc : a[1] = e.eleader /\ a[2] = e.eterm) =>
          \A z \in hz : (z[1] = e.eleader /\ z[2] = e.eterm) =>
            \A j \in e.evotes : PastStageEntries(j, e.eterm) \subseteq z[3][j]

\* A5: the voter tables of the hz records are typed, their entries are stage entries held by the voter, have
\* terms smaller than the election term, and are seq-closed per voter (C1 of ProlepsisCanon at election time).
GFA5 == \A z \in hz : /\ z[1] \in Server /\ z[2] \in Nat /\ DOMAIN z[3] = Server
                       /\ \A j \in Server : \A s \in z[3][j] : s \in stageEntries[j] /\ s.term < z[2]
                       /\ \A j \in Server : \A s \in z[3][j] : \A n \in 1..s.seq :
                            \E s2 \in z[3][j] : s2.term = s.term /\ s2.seq = n

\* B1: every AppendStageEntriesResponse comes from a server that holds the entry it acknowledges,
\* sent to the proleptor of that term.
GFB1 == \A r \in hm : r.mtype = AppendStageEntriesResponse =>
          /\ r.msource \in Server /\ r.mdest \in Server
          /\ \E s \in stageEntries[r.msource] : s.term = r.mterm /\ s.seq = r.mmatchSeq
          /\ ProleptorOf(r.mterm) = r.mdest /\ ProleptorOf(r.mterm) # r.msource

\* B2: every accepted stage entry (not created by the server itself) has an acceptance record with the
\* server's log at that moment, a hk record of the same server/term/log, and the acceptance guards.
GFB2 == \A k \in Server : \A s \in stageEntries[k] : ProleptorOf(s.term) # k =>
          \E c \in hacc : \E h \in hk :
             /\ c[1] = k /\ c[2] = s /\ h[1] = k /\ h[2] = s.term /\ h[3] = c[3]
             /\ Typed(c[3]) /\ c[3] \in AL
             /\ Len(c[3]) = s.baseIndex /\ LastTerm(c[3]) = s.baseTerm
             /\ \A s2 \in PastStageEntries(k, s.term) : LastLog(c[3]) \succeq LastLogIfCanonicalized(s2)

\* B3: a stage entry created by its proleptor p (votedFor[p] = p, i.e. p granted its own RequestLeadership)
\* has a base-log record b whose log end is not older than any past stage entry of p.
GFB3 == \A p \in Server : \A s \in stageEntries[p] : ProleptorOf(s.term) = p =>
          \E b \in hb : /\ b[1] = p /\ b[2] = s.term
                         /\ \A s2 \in PastStageEntries(p, s.term) : LastLog(b[3]) \succeq LastLogIfCanonicalized(s2)

\* C1, C2: every leader-log record <<term, log>> is the snapshot (term, log) of the leader of that term's
\* election; the elog of an election is a leader log record.
GFC1 == \A b \in hl : \E e \in elections : e.eterm = b[1] /\ <<e.eleader, b[1], b[2]>> \in htl
GFC2 == \A e \in elections : <<e.eterm, e.elog>> \in hl

\* C3: every snapshot log is in AL (allLogs \cup current logs).
GFC3 == \A a \in htl : a[3] \in AL

\* D: every log of AL has non-decreasing terms (Fact 7 for all logs ever)
GFD == \A l \in AL : Mono(l)

\* E: every election is a candidate election (hc record) or a proleption (hb record)
GFE == \A e \in elections : (\E a \in hc : a[1] = e.eleader /\ a[2] = e.eterm) \/ (\E b \in hb : b[1] = e.eleader /\ b[2] = e.eterm)

R16 == R15 /\ HKB

GF == GFA1 /\ GFA2 /\ GFA3 /\ GFA4 /\ GFA5 /\ GFB1 /\ GFB2 /\ GFB3 /\ GFC1 /\ GFC2 /\ GFC3 /\ GFD /\ GFE
R17 == R16 /\ GF

=============================================================================
