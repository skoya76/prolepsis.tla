------------------------------ MODULE ProlepsisFinal ------------------------------
(***************************************************************************)
(* Assembly: Lemma 8 (L8) and State Machine Safety (SMS) for the spec with  *)
(* the history variables of ProlepsisD2 (USpec).                            *)
(***************************************************************************)
EXTENDS ProlepsisL10, ProlepsisGFa, ProlepsisGFb, ProlepsisGFc, ProlepsisGFd, ProlepsisGFe, ProlepsisH8

THEOREM FactGF == USpec => [](R17)
<1>1. USpec => [](R16 /\ GFA1 /\ GFA2 /\ GFC1 /\ GFC2 /\ GFC3)  BY FactGFa
<1>2. USpec => [](R16 /\ GFA3 /\ GFA4 /\ GFA5)  BY FactGFb
<1>3. USpec => [](R16 /\ GFB1 /\ GFB2 /\ GFB3)  BY FactGFc
<1>4. USpec => [](R16 /\ GFD)  BY FactGFd
<1>5. USpec => [](R16 /\ GFE)  BY FactGFe
<1> QED BY <1>1, <1>2, <1>3, <1>4, <1>5, PTL DEF R17, GF

THEOREM FactL8 == USpec => [](L8)
<1>1. USpec => [](R17)  BY FactGF
<1>2. R17 => L8  BY L8Static
<1> QED BY <1>1, <1>2, PTL

THEOREM FinalSMS == USpec => [](SMS)
<1>1. USpec => TSpec  BY UImpliesT
<1>2. USpec => [](L8)  BY FactL8
<1>3. TSpec /\ [](L8) => [](SMS)  BY HCond
<1> QED BY <1>1, <1>2, <1>3, PTL

=============================================================================
