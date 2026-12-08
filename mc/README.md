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

## Files

`prolepsis_mc.tla` is the specification, `prolepsis_mc.cfg` is the model (3 servers, terms up to 3, logs up to 2, everything enabled), and this file is the instructions.

## Usage

```bash
# Exhaustive search (breadth-first). Needs Java and tla2tools.jar.
java -Xmx8g -XX:+UseParallelGC -cp /path/to/tla2tools.jar tlc2.TLC \
  -workers auto -metadir /tmp/prolepsis_mc_states -config prolepsis_mc.cfg -deadlock prolepsis_mc.tla

# Random exploration instead (fast, not exhaustive)
java -Xmx8g -cp /path/to/tla2tools.jar tlc2.TLC -config prolepsis_mc.cfg -deadlock \
  -simulate num=100000 -depth 200 prolepsis_mc.tla
```

To change the model, edit `prolepsis_mc.cfg`:

- `NEXT`: `McNext` (everything), `McNextNoDup` (no message duplication) or `McNextNoFault` (no Restart, no duplication or loss).
- `Server`: the number of servers. The n-1 super-quorum differs from a majority only from 5 servers on, so checking the fast path needs 5 servers (for example `Server = {1, 2, 3, 4, 5}`, `MaxTerm = 2`, `MaxLen = 1`, `MaxSeq = 1`, `MaxMsgs = 3`; the state space grows quickly).
- `MaxTerm`, `MaxLen`, `MaxSeq`, `MaxMsgs`, `MaxCount`, `Value`: the bounds. Start small and enlarge them step by step.

## Checked so far

`SANY` parses both specifications, and the default model and a 5-server model run without a violation in a few seconds of random exploration.
No exhaustive run has been done yet.
