#!/bin/bash
# 新チェーン (stageLog 版) を 1 モジュールずつ検査する。使い方: ./run.sh SLFacts SLElection ... SLBridge
# 仕様: リポジトリ直下の prolepsis.tla (新)、../../spec/prolepsisold.tla (旧)。旧チェーンは ..。
# 環境: TLAPM (既定 tlapm)、THREADS (既定 6)
cd "$(dirname "$0")"
mkdir -p ../logs-new
TLAPM=${TLAPM:-tlapm}
for m in "$@"; do
  $TLAPM --threads ${THREADS:-6} -I .. -I ../../spec -I ../../.. $m.tla > ../logs-new/$m.log 2>&1
  echo "$m: $(grep -a 'obligations\|obligation proved' ../logs-new/$m.log | tail -1)" >> ../logs-new/summary.txt
done
echo "DONE $*" >> ../logs-new/summary.txt
