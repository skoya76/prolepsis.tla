------------------------------ MODULE ProlepsisD2 ------------------------------
(***************************************************************************)
(* Lemma 8, step 2: the ghost history hk = records <<k, term, log, htl,    *)
(* elections>> of every server at every step.  Together with KEEP, a record*)
(* of a past moment tells which earlier prefixes of the server's logs are  *)
(* still present (HK2), and which earlier snapshots are before it (HK3).   *)
(* Links: every vote grant (hv) and every base-log record (hb) has a       *)
(* record.                                                                 *)
(***************************************************************************)
EXTENDS ProlepsisD1

VARIABLE hk

UInit == TInit /\ hk = {<<k, currentTerm[k], log[k], htl, elections>> : k \in Server}
UNext == TNext /\ hk' = hk \cup {<<k, currentTerm'[k], log'[k], htl', elections'>> : k \in Server}
UVars == <<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz, hk>>
USpec == UInit /\ [][UNext]_UVars

THEOREM UImpliesT == USpec => TSpec
<1>1. UInit => TInit  BY DEF UInit
<1>2. [UNext]_UVars => [TNext]_<<vars, vh, hb, hl, hm, htl, hc, hv, hacc, hz>>  BY DEF UNext, UVars
<1> QED BY <1>1, <1>2, PTL DEF USpec, TSpec, UVars

HK1 == \A rec \in hk : /\ rec[1] \in Server /\ rec[2] \in Nat /\ Typed(rec[3])
                       /\ rec[4] \subseteq htl /\ rec[5] \subseteq elections /\ rec[2] <= currentTerm[rec[1]]
HK2 == \A rec \in hk : \A a \in rec[4] : a[1] = rec[1] =>
         \A x \in 1..Len(a[3]) : KeepAt(a[3], x, rec[3], rec[2], rec[5])
HK3 == \A rec \in hk : \A a \in htl : (a[1] = rec[1] /\ a[2] < rec[2]) => a \in rec[4]
HK4 == \A k \in Server : <<k, currentTerm[k], log[k], htl, elections>> \in hk
HKv == \A rec \in hv : \E h \in hk : /\ h[1] = rec[1].msource /\ h[2] = rec[1].mterm /\ h[3] = rec[2]
                                     /\ \A e \in h[5] : e.eterm # rec[1].mterm
HKb == \A b \in hb : \E h \in hk : h[1] = b[1] /\ h[2] = b[2] /\ h[3] = b[3]
HKB == HK1 /\ HK2 /\ HK3 /\ HK4 /\ HKv /\ HKb

R15 == R14 /\ AB5 /\ KEEP

THEOREM HKInit == UInit => HKB
<1> SUFFICES ASSUME UInit PROVE HKB  OBVIOUS
<1>1. hv = {} /\ hb = {} /\ htl = {<<k, currentTerm[k], log[k]>> : k \in Server}
  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars
<1>2a. TypeOK  BY InitInv DEF UInit, TInit, SInit, RInit, QInit
<1>2b. log = [i \in Server |-> << >>]  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitLogVars
<1>2c. elections = {}  BY DEF UInit, TInit, SInit, RInit, QInit, PInit, Init, InitHistoryVars
<1>2d. \A k \in Server : currentTerm[k] \in Nat  BY <1>2a DEF TypeOK
<1>2. log = [i \in Server |-> << >>] /\ elections = {}  BY <1>2b, <1>2c
<1>3. HK1 /\ HK2 /\ HK3 /\ HK4
  <2>1. \A k \in Server : Typed(log[k])  BY <1>2, TypedEmpty
  <2> QED BY <1>1, <1>2, <1>2d, <2>1 DEF HK1, HK2, HK3, HK4, UInit
<1> QED BY <1>1, <1>3 DEF HKB, HKv, HKb

THEOREM HKStep ==
  ASSUME R15, HKB, UNext
  PROVE  HKB'
<1>T. TNext  BY DEF UNext
<1>P. PNext  BY <1>T DEF TNext, SNext, RNext, QNext
<1>0. TypeOK /\ Inv /\ IT  BY DEF R15, R14, R13, R12, R11, R10, R9, B7
<1>0a. IT'  BY <1>P, <1>0, ITStep
<1>1. \A k \in Server : currentTerm[k] \in Nat /\ currentTerm'[k] \in Nat /\ currentTerm[k] <= currentTerm'[k]
  BY <1>P, <1>0, TermMono
<1>2. elections \subseteq elections'  BY <1>P, <1>0, ElecMono
<1>3. htl \subseteq htl'  BY <1>T DEF TNext, SNext
<1>4. hk \subseteq hk' /\ \A rec : rec \in hk' => (rec \in hk \/ \E k \in Server : rec = <<k, currentTerm'[k], log'[k], htl', elections'>>)
  BY DEF UNext
<1>5. KEEP'  BY <1>T, KeepStep DEF R15
<1>6. \A k \in Server : Typed(log'[k])  BY <1>0a DEF IT, ITb, I1
<1>7. \A k \in Server : <<k, currentTerm'[k], log'[k], htl', elections'>> \in hk'  BY DEF UNext
<1>8. HK1'
  <2> SUFFICES ASSUME NEW rec \in hk'
               PROVE  /\ rec[1] \in Server /\ rec[2] \in Nat /\ Typed(rec[3])
                      /\ rec[4] \subseteq htl' /\ rec[5] \subseteq elections' /\ rec[2] <= currentTerm'[rec[1]]
    BY DEF HK1
  <2>1. CASE rec \in hk
    <3>1. rec[1] \in Server /\ rec[2] \in Nat /\ Typed(rec[3]) /\ rec[4] \subseteq htl /\ rec[5] \subseteq elections /\ rec[2] <= currentTerm[rec[1]]
      BY <2>1 DEF HKB, HK1
    <3> QED BY <3>1, <1>1, <1>2, <1>3, SMT
  <2>2. CASE rec \notin hk
    <3>1. PICK k \in Server : rec = <<k, currentTerm'[k], log'[k], htl', elections'>>  BY <2>2, <1>4
    <3> QED BY <3>1, <1>1, <1>6
  <2> QED BY <2>1, <2>2
<1>9. HK2'
  <2> SUFFICES ASSUME NEW rec \in hk', NEW a \in rec[4], a[1] = rec[1], NEW x \in 1..Len(a[3])
               PROVE  KeepAt(a[3], x, rec[3], rec[2], rec[5])
    BY DEF HK2
  <2>1. CASE rec \in hk  BY <2>1 DEF HKB, HK2
  <2>2. CASE rec \notin hk
    <3>1. PICK k \in Server : rec = <<k, currentTerm'[k], log'[k], htl', elections'>>  BY <2>2, <1>4
    <3> QED BY <3>1, <1>5 DEF KEEP
  <2> QED BY <2>1, <2>2
<1>10. HK3'
  <2> SUFFICES ASSUME NEW rec \in hk', NEW a \in htl', a[1] = rec[1], a[2] < rec[2]
               PROVE  a \in rec[4]
    BY DEF HK3
  <2>1. CASE rec \notin hk
    <3>1. PICK k \in Server : rec = <<k, currentTerm'[k], log'[k], htl', elections'>>  BY <2>1, <1>4
    <3> QED BY <3>1
  <2>2. CASE rec \in hk
    <3>1. rec[1] \in Server /\ rec[2] \in Nat /\ rec[2] <= currentTerm[rec[1]]  BY <2>2 DEF HKB, HK1
    <3>2. CASE a \in htl  BY <3>2, <2>2 DEF HKB, HK3
    <3>3. CASE a \notin htl
      <4>1. PICK k \in Server : a = <<k, currentTerm'[k], log'[k]>>
        BY <3>3, <1>T DEF TNext, SNext
      <4>2. k = rec[1] /\ a[2] = currentTerm'[k]  BY <4>1
      <4> QED BY <4>2, <3>1, <1>1, SMT
    <3> QED BY <3>2, <3>3
  <2> QED BY <2>1, <2>2
<1>11. HK4'  BY <1>7 DEF HK4
<1>12. HKv'
  <2> SUFFICES ASSUME NEW rec \in hv'
               PROVE  \E h \in hk' : /\ h[1] = rec[1].msource /\ h[2] = rec[1].mterm /\ h[3] = rec[2]
                                     /\ \A e \in h[5] : e.eterm # rec[1].mterm
    BY DEF HKv
  <2>1. CASE rec \in hv
    <3>1. PICK h \in hk : h[1] = rec[1].msource /\ h[2] = rec[1].mterm /\ h[3] = rec[2] /\ \A e \in h[5] : e.eterm # rec[1].mterm
      BY <2>1 DEF HKB, HKv
    <3> QED BY <3>1, <1>4
  <2>2. CASE rec \notin hv
    <3>0. \A rr : rr \in hv' <=> (rr \in hv \/ \E r \in NewGrants : rr = <<r, log[r.msource]>>)  BY <1>T DEF TNext
    <3>1. PICK r \in NewGrants : rec = <<r, log[r.msource]>>  BY <2>2, <3>0
    <3>2. r \in DOMAIN messages' /\ r \notin DOMAIN messages /\ IsGrant(r) /\ \A e \in elections : e.eterm # r.mterm
      BY DEF NewGrants
    <3>3. NewSh  BY <1>P, <1>0, NewShThm DEF R15, R14, R13, R12, R11, R10, R9, B7
    <3>4. Sh(r)  BY <3>2, <3>3 DEF NewSh
    <3>5a. PICK i \in Server : \E req \in DOMAIN messages : r.msource = i /\ r.mterm = currentTerm[i]
      BY <3>2, <3>4 DEF Sh, IsGrant
    <3>5. r.msource = i /\ r.mterm = currentTerm[i]  BY <3>5a
    <3>6. <<i, currentTerm[i], log[i], htl, elections>> \in hk  BY <3>5 DEF HKB, HK4
    <3> QED BY <3>1, <3>2, <3>5, <3>6, <1>4
  <2> QED BY <2>1, <2>2
<1>13. HKb'
  <2> SUFFICES ASSUME NEW b \in hb' PROVE \E h \in hk' : h[1] = b[1] /\ h[2] = b[2] /\ h[3] = b[3]  BY DEF HKb
  <2>1. CASE b \in hb
    <3>1. PICK h \in hk : h[1] = b[1] /\ h[2] = b[2] /\ h[3] = b[3]  BY <2>1 DEF HKB, HKb
    <3> QED BY <3>1, <1>4
  <2>2. CASE b \notin hb
    <3>1. PICK k \in Server : b = <<k, currentTerm'[k], log'[k]>>
      BY <2>2, <1>T DEF TNext, SNext, RNext, QNext, NewProl
    <3> QED BY <3>1, <1>7
  <2> QED BY <2>1, <2>2
<1> QED BY <1>8, <1>9, <1>10, <1>11, <1>12, <1>13 DEF HKB

THEOREM FactHK == USpec => [](R15 /\ HKB)
<1>1. USpec => [](R15)  BY UImpliesT, FactKeep DEF R15
<1>2. UInit => HKB  BY HKInit
<1>3. R15 /\ HKB /\ [UNext]_UVars => HKB'
  <2> SUFFICES ASSUME R15, HKB, [UNext]_UVars PROVE HKB'  OBVIOUS
  <2>1. CASE UNext  BY <2>1, HKStep
  <2>2. CASE UNCHANGED UVars
    <3>1. UNCHANGED <<hk, hv, hb, currentTerm, log, htl, elections>>
      BY <2>2 DEF UVars, vars, serverVars, logVars, leaderVars, candidateVars, stageVars
    <3> QED BY <3>1 DEF HKB, HK1, HK2, HK3, HK4, HKv, HKb
  <2> QED BY <2>1, <2>2
<1> QED BY <1>1, <1>2, <1>3, PTL DEF USpec, UVars

=============================================================================
