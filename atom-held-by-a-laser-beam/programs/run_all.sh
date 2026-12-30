#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   (every program writes OUTDIR/<name>.log; a program that fails stops the script; needs a C++17 compiler, variable CXX, default c++)
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"
# A program that refuses because the computer is busy is started again after 20 seconds, at most 200 times.
run() { n=$1; shift; w=0
  until "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $w -lt 200 ]; then w=$((w+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; }
for p in bound beam table beamtest atomtest toy algebra remainder; do run $p "$PY" -I -B "$HERE/$p.py"; done
B=$(mktemp -d); ${CXX:-c++} -std=c++17 -O2 -o "$B/second" "$HERE/second.cpp" || { echo "RESULT FAILED at second (compiler)"; exit 1; }; run second "$B/second"; rm -f "$B/second"; rmdir "$B"
run figure "$PY" -I -B "$HERE/figure.py" "$OUT"
echo "RESULT RUNS COMPLETE"
