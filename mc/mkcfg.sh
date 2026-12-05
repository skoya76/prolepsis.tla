#!/bin/bash
# usage: mkcfg.sh out.cfg NEXT maxTerm maxLen maxSeq maxMsgs maxCount "values"
#   NEXT: McNext (full) | McNextNoDup | McNextNoFault
out=$1; next=$2; mt=$3; ml=$4; ms=$5; mm=$6; mc=$7; vals=$8
cat > "$out" <<CFG
INIT McInit
NEXT $next
CONSTRAINT Bound
INVARIANTS SMS SMSNow CommitBound LeaderUnique
CONSTANTS
Value = {$vals}
ProleptorOf <- PCycle
Term <- TermSet
Server = {1, 2, 3}
MaxTerm = $mt
MaxLen = $ml
MaxSeq = $ms
MaxMsgs = $mm
MaxCount = $mc
Follower = Follower
Candidate = Candidate
Leader = Leader
Proleptor = Proleptor
Nil = Nil
RequestVoteRequest = RequestVoteRequest
RequestVoteResponse = RequestVoteResponse
AppendEntriesRequest = AppendEntriesRequest
AppendEntriesResponse = AppendEntriesResponse
RequestLeadershipRequest = RequestLeadershipRequest
RequestLeadershipResponse = RequestLeadershipResponse
AppendStageEntriesRequest = AppendStageEntriesRequest
AppendStageEntriesResponse = AppendStageEntriesResponse
CFG
