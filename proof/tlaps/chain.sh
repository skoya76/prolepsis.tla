#!/bin/bash
# 旧チェーン (Facts .. Sep、旧仕様 ../spec/prolepsisold.tla を継承) を 1 モジュールずつ検査する。
# 使い方: ./chain.sh Facts Election ...   (ログは logs/、要約は logs/summary.txt)
# 環境: TLAPM (tlapm の実行ファイル、既定は tlapm)、THREADS (既定 6)
cd "$(dirname "$0")"
mkdir -p logs
TLAPM=${TLAPM:-tlapm}
for m in "$@"; do
  for try in 1 2; do
    $TLAPM --threads ${THREADS:-6} -I ../spec Prolepsis$m.tla > logs/$m.log 2>&1
    pkill -f "z3 .*Prolepsis$m\.tlaps" 2>/dev/null   # 打ち切られた z3 が残って次を遅くするので止める
    grep -aq "All [0-9]* obligation" logs/$m.log && break
  done
  echo "$m: $(grep -a 'obligations\|obligation proved' logs/$m.log | tail -1) (try $try)" >> logs/summary.txt
done
echo "DONE $*" >> logs/summary.txt
