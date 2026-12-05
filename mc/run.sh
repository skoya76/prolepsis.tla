#!/bin/bash
# usage: run.sh name.cfg [extra TLC args]
#   env: MODULE (default prolepsis_mc; prolepsis_mc_relaxed is the negative control), JAVA, JAR (tla2tools.jar), HEAP (default 8g), WORKERS (default 4), WALL (seconds, default 3600)
#   Breadth-first. For a random-walk run add:  -simulate num=100000 -depth 200
cfg=$1; shift
name=$(basename "$cfg" .cfg)
here=$(cd "$(dirname "$0")" && pwd)
JAVA=${JAVA:-java}
JAR=${JAR:-$here/tla2tools.jar}
mkdir -p "$here/out" "$here/states"
cd "$here"
timeout ${WALL:-3600} "$JAVA" -Xmx${HEAP:-8g} -XX:+UseParallelGC -cp "$JAR" tlc2.TLC \
  -workers ${WORKERS:-4} -metadir "$here/states/$name" -config "$cfg" -deadlock \
  "$@" ${MODULE:-prolepsis_mc}.tla > "out/$name.out" 2>&1
echo "exit=$?" >> "out/$name.out"
rm -rf "$here/states/$name"
