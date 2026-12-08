------------------------------ MODULE SLBag ------------------------------
(***************************************************************************)
(* The message bag mapping MapBag (which turns the sequences in RequestVote responses into sets) *)
(* is injective and commutes with WithMessage / WithoutMessage. *)
(***************************************************************************)
EXTENDS SLView

GM(m) == EXm(m) /\ (m.mtype = RequestVoteResponse => m.mstageLog \in [Nat -> SetS])
BagOK(B) == \A m \in DOMAIN B : GM(m)

LEMMA FcnEq ==
  ASSUME NEW f, NEW g, f = [x \in DOMAIN f |-> f[x]], g = [x \in DOMAIN g |-> g[x]],
         DOMAIN f = DOMAIN g, \A x \in DOMAIN f : f[x] = g[x]
  PROVE  f = g
<1>1. [x \in DOMAIN f |-> f[x]] = [x \in DOMAIN f |-> g[x]]  OBVIOUS
<1> QED BY <1>1

LEMMA AtAtEta ==
  ASSUME NEW f, NEW a, f = [x \in DOMAIN f |-> f[x]]
  PROVE  f @@ (a :> 1) = [x \in DOMAIN (f @@ (a :> 1)) |-> (f @@ (a :> 1))[x]]
BY DEF @@, :>

LEMMA MBEta == ASSUME NEW B PROVE MapBag(B) = [x \in DOMAIN MapBag(B) |-> MapBag(B)[x]]
BY DEF MapBag

LEMMA FmInj ==
  ASSUME NEW m1, NEW m2, GM(m1), GM(m2), Fm(m1) = Fm(m2)
  PROVE  m1 = m2
<1>1. CASE m1.mtype = RequestVoteResponse /\ m2.mtype = RequestVoteResponse
  <2>1. Fm(m1) = [mtype |-> m1.mtype, mterm |-> m1.mterm, mvoteGranted |-> m1.mvoteGranted, mlog |-> m1.mlog,
                  mstageEntries |-> View(m1.mstageLog), msource |-> m1.msource, mdest |-> m1.mdest]
    BY <1>1 DEF Fm
  <2>2. Fm(m2) = [mtype |-> m2.mtype, mterm |-> m2.mterm, mvoteGranted |-> m2.mvoteGranted, mlog |-> m2.mlog,
                  mstageEntries |-> View(m2.mstageLog), msource |-> m2.msource, mdest |-> m2.mdest]
    BY <1>1 DEF Fm
  <2>3. m1.mtype = m2.mtype /\ m1.mterm = m2.mterm /\ m1.mvoteGranted = m2.mvoteGranted /\ m1.mlog = m2.mlog
        /\ View(m1.mstageLog) = View(m2.mstageLog) /\ m1.msource = m2.msource /\ m1.mdest = m2.mdest
    BY <2>1, <2>2
  <2>4. m1.mstageLog = m2.mstageLog
    BY <1>1, <2>3, ViewInj DEF GM, EXm
  <2>5. m1 = [mtype |-> m1.mtype, mterm |-> m1.mterm, mvoteGranted |-> m1.mvoteGranted, mlog |-> m1.mlog,
              mstageLog |-> m1.mstageLog, msource |-> m1.msource, mdest |-> m1.mdest]
    BY <1>1 DEF GM, EXm, RVShape
  <2>6. m2 = [mtype |-> m2.mtype, mterm |-> m2.mterm, mvoteGranted |-> m2.mvoteGranted, mlog |-> m2.mlog,
              mstageLog |-> m2.mstageLog, msource |-> m2.msource, mdest |-> m2.mdest]
    BY <1>1 DEF GM, EXm, RVShape
  <2> QED BY <2>3, <2>4, <2>5, <2>6
<1>2. CASE m1.mtype # RequestVoteResponse /\ m2.mtype # RequestVoteResponse  BY <1>2 DEF Fm
<1>3. CASE m1.mtype = RequestVoteResponse /\ m2.mtype # RequestVoteResponse
  <2>1. Fm(m1).mtype = RequestVoteResponse  BY <1>3 DEF Fm
  <2>2. Fm(m2) = m2  BY <1>3 DEF Fm
  <2> QED BY <2>1, <2>2, <1>3
<1>4. CASE m1.mtype # RequestVoteResponse /\ m2.mtype = RequestVoteResponse
  <2>1. Fm(m2).mtype = RequestVoteResponse  BY <1>4 DEF Fm
  <2>2. Fm(m1) = m1  BY <1>4 DEF Fm
  <2> QED BY <2>1, <2>2, <1>4
<1> QED BY <1>1, <1>2, <1>3, <1>4

LEMMA MBDom ==
  ASSUME NEW B
  PROVE  DOMAIN MapBag(B) = {Fm(m) : m \in DOMAIN B}
BY DEF MapBag

LEMMA MBVal ==
  ASSUME NEW B, BagOK(B), NEW m \in DOMAIN B
  PROVE  /\ Fm(m) \in DOMAIN MapBag(B)
         /\ MapBag(B)[Fm(m)] = B[m]
<1>1. Fm(m) \in DOMAIN MapBag(B)  BY MBDom
<1>2. (CHOOSE m2 \in DOMAIN B : Fm(m2) = Fm(m)) = m
  <2>1. \A m2 \in DOMAIN B : Fm(m2) = Fm(m) => m2 = m  BY FmInj DEF BagOK
  <2> QED BY <2>1
<1> QED BY <1>1, <1>2 DEF MapBag

\* Add a new message (one not in the bag)
LEMMA MapWithNew ==
  ASSUME NEW B, BagOK(B), NEW x, GM(x), x \notin DOMAIN B
  PROVE  MapBag(WithMessage(x, B)) = WithMessage(Fm(x), MapBag(B))
<1>1. Fm(x) \notin DOMAIN MapBag(B)
  <2> SUFFICES ASSUME Fm(x) \in DOMAIN MapBag(B) PROVE FALSE  OBVIOUS
  <2>1. PICK m \in DOMAIN B : Fm(x) = Fm(m)  BY MBDom
  <2> QED BY <2>1, FmInj DEF BagOK
<1>2. WithMessage(x, B) = B @@ (x :> 1)  BY <1>1 DEF WithMessage
<1> DEFINE B2 == B @@ (x :> 1)
<1>3. DOMAIN B2 = DOMAIN B \cup {x}  OBVIOUS
<1>4. BagOK(B2)  BY <1>3 DEF BagOK
<1>5. DOMAIN MapBag(B2) = DOMAIN (MapBag(B) @@ (Fm(x) :> 1))
  BY <1>3, MBDom, MBDom
<1>6. \A y \in DOMAIN MapBag(B2) : MapBag(B2)[y] = (MapBag(B) @@ (Fm(x) :> 1))[y]
  <2> SUFFICES ASSUME NEW y \in DOMAIN MapBag(B2) PROVE MapBag(B2)[y] = (MapBag(B) @@ (Fm(x) :> 1))[y]  OBVIOUS
  <2>1. PICK m \in DOMAIN B2 : y = Fm(m)  BY MBDom
  <2>2. MapBag(B2)[y] = B2[m]  BY <2>1, <1>4, MBVal
  <2>3. CASE m = x
    <3>1. B2[m] = 1  BY <2>3, <1>1, <1>3
    <3>2. (MapBag(B) @@ (Fm(x) :> 1))[y] = 1  BY <2>1, <2>3, <1>1
    <3> QED BY <2>2, <3>1, <3>2
  <2>4. CASE m # x
    <3>1. m \in DOMAIN B  BY <2>4, <1>3
    <3>2. B2[m] = B[m]  BY <3>1, <1>3
    <3>3. y \in DOMAIN MapBag(B) /\ MapBag(B)[y] = B[m]  BY <2>1, <3>1, MBVal
    <3>4. y # Fm(x)  BY <3>3, <1>1
    <3>5. (MapBag(B) @@ (Fm(x) :> 1))[y] = MapBag(B)[y]  BY <3>3, <3>4
    <3> QED BY <2>2, <3>2, <3>3, <3>5
  <2> QED BY <2>3, <2>4
<1>7. WithMessage(Fm(x), MapBag(B)) = MapBag(B) @@ (Fm(x) :> 1)  BY <1>1 DEF WithMessage
<1>8. MapBag(B2) = MapBag(B) @@ (Fm(x) :> 1)
  <2>1. MapBag(B) @@ (Fm(x) :> 1) = [y \in DOMAIN (MapBag(B) @@ (Fm(x) :> 1)) |-> (MapBag(B) @@ (Fm(x) :> 1))[y]]
    BY MBEta, AtAtEta
  <2> QED BY <1>5, <1>6, <2>1, MBEta, FcnEq
<1> QED BY <1>2, <1>7, <1>8

LEMMA MBEx ==
  ASSUME NEW B, BagOK(B), NEW x \in DOMAIN B, NEW B2, DOMAIN B2 = DOMAIN B,
         B2 = [y \in DOMAIN B |-> IF y = x THEN B[x] + 1 ELSE B[y]]
  PROVE  MapBag(B2) = [MapBag(B) EXCEPT ![Fm(x)] = MapBag(B)[Fm(x)] + 1]
<1>0. DOMAIN B2 = DOMAIN B  OBVIOUS
<1>1. BagOK(B2)  BY <1>0 DEF BagOK
<1>2. DOMAIN MapBag(B2) = DOMAIN MapBag(B)  BY MBDom
<1>3. \A y \in DOMAIN MapBag(B2) : MapBag(B2)[y] = IF y = Fm(x) THEN MapBag(B)[Fm(x)] + 1 ELSE MapBag(B)[y]
  <2> SUFFICES ASSUME NEW y \in DOMAIN MapBag(B2)
               PROVE  MapBag(B2)[y] = IF y = Fm(x) THEN MapBag(B)[Fm(x)] + 1 ELSE MapBag(B)[y]
    OBVIOUS
  <2>1. PICK m \in DOMAIN B2 : y = Fm(m)  BY MBDom
  <2>2. MapBag(B2)[y] = B2[m] /\ MapBag(B)[y] = B[m]  BY <2>1, <1>1, MBVal
  <2>3. CASE m = x  BY <2>3, <2>1, <2>2
  <2>4. CASE m # x
    <3>1. y # Fm(x)  BY <2>4, <2>1, FmInj DEF BagOK
    <3> QED BY <2>4, <2>2, <3>1
  <2> QED BY <2>3, <2>4
<1>4. [MapBag(B) EXCEPT ![Fm(x)] = MapBag(B)[Fm(x)] + 1]
      = [y \in DOMAIN MapBag(B) |-> IF y = Fm(x) THEN MapBag(B)[Fm(x)] + 1 ELSE MapBag(B)[y]]
  BY MBVal, MBEta
<1> QED BY <1>2, <1>3, <1>4, MBEta, FcnEq

LEMMA MapWith ==
  ASSUME NEW B, BagOK(B), NEW x, GM(x)
  PROVE  MapBag(WithMessage(x, B)) = WithMessage(Fm(x), MapBag(B))
<1>1. CASE x \notin DOMAIN B  BY <1>1, MapWithNew
<1>2. CASE x \in DOMAIN B
  <2>1. Fm(x) \in DOMAIN MapBag(B) /\ MapBag(B)[Fm(x)] = B[x]  BY <1>2, MBVal
  <2>2. WithMessage(x, B) = [B EXCEPT ![x] = B[x] + 1]  BY <1>2 DEF WithMessage
  <2>3. WithMessage(Fm(x), MapBag(B)) = [MapBag(B) EXCEPT ![Fm(x)] = MapBag(B)[Fm(x)] + 1]
    BY <2>1 DEF WithMessage
  <2>4. [B EXCEPT ![x] = B[x] + 1] = [y \in DOMAIN B |-> IF y = x THEN B[x] + 1 ELSE B[y]]  OBVIOUS
  <2>5. DOMAIN [B EXCEPT ![x] = B[x] + 1] = DOMAIN B  OBVIOUS
  <2> QED BY <1>2, <2>2, <2>3, <2>4, <2>5, MBEx
<1> QED BY <1>1, <1>2

LEMMA MapWithoutAbs ==
  ASSUME NEW B, BagOK(B), NEW x, GM(x), x \notin DOMAIN B
  PROVE  MapBag(WithoutMessage(x, B)) = WithoutMessage(Fm(x), MapBag(B))
<1>1. Fm(x) \notin DOMAIN MapBag(B)
  <2> SUFFICES ASSUME Fm(x) \in DOMAIN MapBag(B) PROVE FALSE  OBVIOUS
  <2>1. PICK m \in DOMAIN B : Fm(x) = Fm(m)  BY MBDom
  <2> QED BY <2>1, FmInj DEF BagOK
<1> QED BY <1>1 DEF WithoutMessage

LEMMA MapWithoutDec ==
  ASSUME NEW B, BagOK(B), NEW x \in DOMAIN B
  PROVE  MapBag([B EXCEPT ![x] = B[x] - 1]) = [MapBag(B) EXCEPT ![Fm(x)] = MapBag(B)[Fm(x)] - 1]
<1> DEFINE B2 == [y \in DOMAIN B |-> IF y = x THEN B[x] - 1 ELSE B[y]]
<1>1. [B EXCEPT ![x] = B[x] - 1] = B2  OBVIOUS
<1>2a. DOMAIN B2 = DOMAIN B  OBVIOUS
<1>2. BagOK(B2)  BY <1>2a DEF BagOK
<1>3. DOMAIN MapBag(B2) = DOMAIN MapBag(B)  BY MBDom
<1>4. \A y \in DOMAIN MapBag(B2) : MapBag(B2)[y] = IF y = Fm(x) THEN MapBag(B)[Fm(x)] - 1 ELSE MapBag(B)[y]
  <2> SUFFICES ASSUME NEW y \in DOMAIN MapBag(B2)
               PROVE  MapBag(B2)[y] = IF y = Fm(x) THEN MapBag(B)[Fm(x)] - 1 ELSE MapBag(B)[y]
    OBVIOUS
  <2>1. PICK m \in DOMAIN B2 : y = Fm(m)  BY MBDom
  <2>2. MapBag(B2)[y] = B2[m] /\ MapBag(B)[y] = B[m]  BY <2>1, <1>2, MBVal
  <2>3. CASE m = x  BY <2>3, <2>1, <2>2
  <2>4. CASE m # x
    <3>1. y # Fm(x)  BY <2>4, <2>1, FmInj DEF BagOK
    <3> QED BY <2>4, <2>2, <3>1
  <2> QED BY <2>3, <2>4
<1>5. [MapBag(B) EXCEPT ![Fm(x)] = MapBag(B)[Fm(x)] - 1]
      = [y \in DOMAIN MapBag(B) |-> IF y = Fm(x) THEN MapBag(B)[Fm(x)] - 1 ELSE MapBag(B)[y]]
  BY MBVal, MBEta
<1> QED BY <1>1, <1>3, <1>4, <1>5, MBEta, FcnEq

LEMMA MapWithoutDel ==
  ASSUME NEW B, BagOK(B), NEW x \in DOMAIN B
  PROVE  MapBag([y \in DOMAIN B \ {x} |-> B[y]]) = [y \in DOMAIN MapBag(B) \ {Fm(x)} |-> MapBag(B)[y]]
<1> DEFINE B2 == [y \in DOMAIN B \ {x} |-> B[y]]
<1>0. DOMAIN B2 = DOMAIN B \ {x}  OBVIOUS
<1>1. BagOK(B2)  BY <1>0 DEF BagOK
<1>2. DOMAIN MapBag(B2) = DOMAIN MapBag(B) \ {Fm(x)}
  <2>1. DOMAIN MapBag(B2) = {Fm(m) : m \in DOMAIN B \ {x}}  BY MBDom
  <2>2. \A y \in DOMAIN MapBag(B2) : y \in DOMAIN MapBag(B) /\ y # Fm(x)
    <3> SUFFICES ASSUME NEW m \in DOMAIN B \ {x} PROVE Fm(m) \in DOMAIN MapBag(B) /\ Fm(m) # Fm(x)  BY <2>1
    <3> QED BY MBDom, FmInj DEF BagOK
  <2>3. \A y \in DOMAIN MapBag(B) \ {Fm(x)} : y \in DOMAIN MapBag(B2)
    <3> SUFFICES ASSUME NEW y \in DOMAIN MapBag(B), y # Fm(x) PROVE y \in DOMAIN MapBag(B2)  OBVIOUS
    <3>1. PICK m \in DOMAIN B : y = Fm(m)  BY MBDom
    <3>2. m # x  BY <3>1
    <3> QED BY <3>1, <3>2, <2>1
  <2> QED BY <2>2, <2>3
<1>3. \A y \in DOMAIN MapBag(B2) : MapBag(B2)[y] = MapBag(B)[y]
  <2> SUFFICES ASSUME NEW y \in DOMAIN MapBag(B2) PROVE MapBag(B2)[y] = MapBag(B)[y]  OBVIOUS
  <2>1. PICK m \in DOMAIN B2 : y = Fm(m)  BY MBDom
  <2> QED BY <2>1, <1>1, MBVal
<1> QED BY <1>2, <1>3, MBEta, FcnEq

LEMMA MapWithout ==
  ASSUME NEW B, BagOK(B), NEW x, GM(x)
  PROVE  MapBag(WithoutMessage(x, B)) = WithoutMessage(Fm(x), MapBag(B))
<1>1. CASE x \notin DOMAIN B  BY <1>1, MapWithoutAbs
<1>2. CASE x \in DOMAIN B
  <2>1. Fm(x) \in DOMAIN MapBag(B) /\ MapBag(B)[Fm(x)] = B[x]  BY <1>2, MBVal
  <2>2. CASE B[x] <= 1
    <3>1. WithoutMessage(x, B) = [y \in DOMAIN B \ {x} |-> B[y]]  BY <1>2, <2>2 DEF WithoutMessage
    <3>2. WithoutMessage(Fm(x), MapBag(B)) = [y \in DOMAIN MapBag(B) \ {Fm(x)} |-> MapBag(B)[y]]
      BY <2>1, <2>2 DEF WithoutMessage
    <3> QED BY <3>1, <3>2, <1>2, MapWithoutDel
  <2>3. CASE ~(B[x] <= 1)
    <3>1. WithoutMessage(x, B) = [B EXCEPT ![x] = B[x] - 1]  BY <1>2, <2>3 DEF WithoutMessage
    <3>2. WithoutMessage(Fm(x), MapBag(B)) = [MapBag(B) EXCEPT ![Fm(x)] = MapBag(B)[Fm(x)] - 1]
      BY <2>1, <2>3 DEF WithoutMessage
    <3> QED BY <3>1, <3>2, <1>2, MapWithoutDec
  <2> QED BY <2>2, <2>3
<1> QED BY <1>1, <1>2

LEMMA MapReply ==
  ASSUME NEW B, BagOK(B), NEW r, GM(r), NEW q, GM(q)
  PROVE  MapBag(WithoutMessage(q, WithMessage(r, B))) = WithoutMessage(Fm(q), WithMessage(Fm(r), MapBag(B)))
<1>1. BagOK(WithMessage(r, B))
  <2>1. DOMAIN WithMessage(r, B) = DOMAIN B \cup {r}  BY BagDomain
  <2> QED BY <2>1 DEF BagOK
<1>2. MapBag(WithoutMessage(q, WithMessage(r, B))) = WithoutMessage(Fm(q), MapBag(WithMessage(r, B)))
  BY <1>1, MapWithout
<1> QED BY <1>2, MapWith
=============================================================================
