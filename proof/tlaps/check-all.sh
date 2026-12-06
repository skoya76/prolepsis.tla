#!/bin/bash
# 全モジュールを順に検査する (数時間かかる)。1 モジュールずつ走らせる。
# 環境: TLAPM, THREADS。結果は logs/summary.txt と logs-new/summary.txt に出る。
cd "$(dirname "$0")"
OLD="Facts Election Types IT Lao Term Stage Mono Base Canon HL LM1 LM2 LM3 LM4 LM5 LM6 LM7 C1 C2 C3 C4 C5 C6 D1 D2 GF GFa GFb GFc GFd GFe L1 L2 L3 L4 L5 L6 L7 L8 L9 L10 H1 H2 H3 H4 H5 H6 H7 H8 Final Sep"
NEW="SLFacts SLElection SLTypes SLIT SLExtra SLView SLBag SLSim0 SLSim1 SLSim2 SLSim3 SLSim4 SLSim4b SLSim5 SLBridge"
./chain.sh $OLD
new/run.sh $NEW
