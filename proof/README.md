# proof: TLAPS proof of State Machine Safety

This directory has a machine-checked TLAPS proof of State Machine Safety for `../prolepsis.tla` (the Prolepsis specification).
It follows the structure of the manual proof in the paper (`tex/proof-section` in the paper repository), and the lemma names correspond.

## What is proved

The following two theorems are proved by `tlapm` with no OMITTED step (`tlaps/new/SLBridge.tla`).

```tla
THEOREM FinalSMSNew == NUSpec => [](O!SMS)
THEOREM SMSSeparateTimesNew ==
  ASSUME NEW i \in Server, NEW j \in Server, NEW x, NEW e1, NEW e2
  PROVE  NUSpec => ((<>Com(i, x, e1) /\ <>Com(j, x, e2)) => e1 = e2)
```

- `SMS` (same time): for any two servers i, j and any x with `1 <= x <= min(commitIndex[i], commitIndex[j])`, `log[i][x] = log[j][x]`.
- `SMSSeparateTimes` (the form in the paper; the times may differ): even if entry x is committed at different times at i and at j, the two values e1 and e2 are equal.
  `Com(i, x, e)` means `x <= commitIndex[i]` and `log[i][x] = e`.
- `NUSpec` is `Init /\ [][Next]` of `../prolepsis.tla` extended with the updates of the proof's history variables (`HNext`).
  The history variables do not change the behavior of the specification (they are determined by the states before and after each step of `Next`).

## Assumptions

There are five assumptions, all about the types and distinctness of constants. No protocol property is assumed.

- `ServerAssm`: `Server` is finite and non-empty.
- `NilAssm`: `Nil` is not an element of `Server`.
- `MsgTypeAssm`, `MsgDistinct`: the 8 constants naming message types are pairwise distinct.
- `StateAssm`: the 4 constants naming server states are pairwise distinct.

## Structure

There are two specifications.

- `../prolepsis.tla`: the current specification. Stage entries are kept as a per-term sequence `stageLog[i][u]`.
- `spec/prolepsisold.tla`: the previous specification, in which stage entries are kept as a set `stageEntries`. It is otherwise the same, except that in the conflict branch of
  HandleAppendEntriesRequest a function expression that was bound in a LET is written inline, to avoid a `tlapm` INSTANCE bug (the meaning is the same).

The proof has two stages.

1. The **old chain** (`tlaps/Prolepsis*.tla`, 52 modules) proves `FinalSMS` and `SMSSeparateTimes` for the old specification.
   It corresponds to the lemmas of the manual proof: `Facts` (counting) → `Election`, `Types`, `IT` (invariants) → … → `L1..L10` (Lemma 8) → `H1..H8` (Lemma H) → `Final`, `Sep`.
2. The **new chain** (`tlaps/new/`, 15 modules) shows that the current specification refines the old one through a mapping.
   The mapping replaces `stageEntries` by a set built from `stageLog`, and the message bag by the bag obtained by converting each message.
   `SLBridge.tla` takes the final theorems of the old chain through INSTANCE and derives the two theorems above.

On the side of the current specification, the proof covers that the mapping preserves steps (`SLSim*`) and the structural invariants of the stage sequences (`SLIT`, `SLExtra`).
The old chain was not rewritten.

## How to check

You need `tlapm` (TLAPS 1.5 series) and the z3 backend. Run one module at a time (running them in parallel makes some obligations time out).

```bash
cd tlaps
TLAPM=/path/to/tlapm ./check-all.sh        # everything; takes hours
TLAPM=/path/to/tlapm ./new/run.sh SLBridge # only the last theorem (does not recheck the old chain)
```

Summaries are written to `tlaps/logs/summary.txt` and `tlaps/logs-new/summary.txt` (both are in `.gitignore`).
`SLBridge` takes about 7 minutes and has 86 obligations, all of which pass.

## Number of obligations (all proved)

New chain: SLFacts 163, SLElection 485, SLTypes 180, SLIT 2256, SLExtra 491, SLView 812, SLBag 313, SLSim0 230, SLSim1 157, SLSim2 216,
SLSim3 111, SLSim4 445, SLSim4b 84, SLSim5 307, SLBridge 86 (6336 in total).

Old chain: Facts 162, Election 485, Types 180, IT 936, Lao 654, Term 913, Stage 847, Mono 860, Base 499, Canon 530, HL 275, LM1 360, LM2 178, LM3 197,
LM4 334, LM5 534, LM6 116, LM7 230, C1 322, C2 275, C3 408, C4 533, C5 877, C6 0, D1 533, D2 191, GF 0, GFa 335, GFb 837, GFc 1056, GFd 49, GFe 70,
L1 238, L2 171, L3 229, L4 167, L5 235, L6 21, L7 234, L8 203, L9 551, L10 81, H1 315, H2 711, H3 236, H4 124, H5 403, H6 408, H7 274, H8 69, Final 36, Sep 157.

## Notes

- `../prolepsis.tla` still has the variables that exist only for the proof (`elections`, `allLogs`, `voterLog`, the `mlog` field of messages, and the `canonicalized` flag of log entries),
  because the proof uses them. The version with them removed for model checking is in `../mc/`.
- No action reads `canonicalized`. It is not used to compare how up to date logs are.
