#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   (every program writes OUTDIR/<name>.log; a program that fails stops the script)
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"
# A program that refuses because the computer is busy is started again after 20 seconds, at most 200 times.
run() { n=$1; p=$2; shift 2; w=0
  until "$PY" -I -B "$HERE/$p.py" "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $w -lt 200 ]; then w=$((w+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; }
run a1 a1_angles; run a2 a2_spin; run a3 a3_atom 24 0.16 0.113137 0.08; run a4 a4_pair; run figure figure "$OUT"
echo "RESULT RUNS COMPLETE"
