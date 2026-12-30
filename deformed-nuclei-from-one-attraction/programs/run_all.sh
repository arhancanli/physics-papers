#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   every program writes OUTDIR/<name>.log; a program that fails stops the script.
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"
# A program that refuses because the computer is busy is started again after 20 seconds, at most 200 times.
for n in ${ONLY:-pshell second_route weak_well strong_limit one_nucleon one_nucleon_exact neon higher_shells sd_exact shapes}; do k=0
  until "$PY" -I -B "$HERE/$n.py" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $k -lt 200 ]; then k=$((k+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; done
echo "RESULT RUNS COMPLETE"
