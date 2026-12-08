# mc: Prolepsis specification for model checking

`prolepsis_mc.tla` is a TLC version of `../prolepsis.tla` (the Prolepsis specification) with the variables that exist only for the proof removed.
`../prolepsis.tla` is unchanged. All changes for TLC are inside this directory.

## What was removed

- The history variables `elections`, `allLogs` and `voterLog`.
- The `mlog` field of messages (RequestVote responses and AppendEntries requests).
- The `canonicalized` flag of log entries.
- The corresponding updates in `Next` (`allLogs'`) and in `StartLeadership` (`elections'`).

The protocol actions (all other definitions of `prolepsis.tla`) are unchanged. A log entry is `[term, value]`.

## What was added

- Ghost variables `committed` (the longest committed log seen so far) and `violated` (whether a committed prefix has ever conflicted with it).
  `McNext` updates them at every step from the `commitIndex` prefixes. State Machine Safety in its cross-time form (the form in the paper) is checked with them.
- Invariants: `SMS` (`~violated`; it also implies agreement at a single time), `CommitBound` and `LeaderUnique`.
- Definitions for a finite model: `Bound` (limits on terms, log length, number of messages, and copies of one message), `TermSet` (`Term <- TermSet`) and `PCycle` (the proleptor rotates; works for any number of servers).
- Variants of `Next`: `McNext` (everything), `McNextNoDup` (no message duplication) and `McNextNoFault` (no Restart, and no message duplication or loss). A smaller variant allows a subset of the behaviors of a larger one, so a counterexample found in it is also a counterexample of the full specification.

## Usage

```bash
# Example: 4 workers, 8g heap
JAR=/path/to/tla2tools.jar ./run.sh full_T3_L2.cfg
# Random exploration
JAR=/path/to/tla2tools.jar ./run.sh full_T4_L3_v2.cfg -simulate num=100000 -depth 200
```

`mkcfg.sh` generates a `.cfg` with other bounds; its last argument is the number of servers (default 3).
`smoke5.cfg` and `nofault_T2_L1_n5.cfg` are the smallest 5-server models. The n-1 super-quorum differs from a majority only from 5 servers on, so checking the fast path needs 5 servers.
Logs go to `out/` and TLC state to `states/` (both are in `.gitignore`).

## Checked so far

`SANY` parses both specifications, and `smoke.cfg`, `full_T3_L2.cfg` and `smoke5.cfg` run without a violation in a few seconds of random exploration.
No exhaustive run has been done yet.
