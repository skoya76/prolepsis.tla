#!/bin/bash
# Check the old chain (Facts .. Sep, extending the old specification ../spec/prolepsisold.tla) one module at a time.
# Usage: ./chain.sh Facts Election ...   (logs go to logs/, the summary to logs/summary.txt)
# Environment: TLAPM (the tlapm executable, default tlapm), THREADS (default 6)
cd "$(dirname "$0")"
mkdir -p logs
TLAPM=${TLAPM:-tlapm}
for m in "$@"; do
  for try in 1 2; do
    $TLAPM --threads ${THREADS:-6} -I ../spec Prolepsis$m.tla > logs/$m.log 2>&1
    pkill -f "z3 .*Prolepsis$m\.tlaps" 2>/dev/null   # stop z3 processes left over from a timeout, which would slow down the next run
    grep -aq "All [0-9]* obligation" logs/$m.log && break
  done
  echo "$m: $(grep -a 'obligations\|obligation proved' logs/$m.log | tail -1) (try $try)" >> logs/summary.txt
done
echo "DONE $*" >> logs/summary.txt
