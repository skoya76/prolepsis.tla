#!/bin/bash
# Check the new chain (stageLog version) one module at a time. Usage: ./run.sh SLFacts SLElection ... SLBridge
# Specifications: prolepsis.tla in the repository root (new), ../../spec/prolepsisold.tla (old). The old chain is in ..
# Environment: TLAPM (default tlapm), THREADS (default 6)
cd "$(dirname "$0")"
mkdir -p ../logs-new
TLAPM=${TLAPM:-tlapm}
for m in "$@"; do
  $TLAPM --threads ${THREADS:-6} -I .. -I ../../spec -I ../../.. $m.tla > ../logs-new/$m.log 2>&1
  echo "$m: $(grep -a 'obligations\|obligation proved' ../logs-new/$m.log | tail -1)" >> ../logs-new/summary.txt
done
echo "DONE $*" >> ../logs-new/summary.txt
