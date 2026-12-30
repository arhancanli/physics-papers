#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   (every program writes OUTDIR/<name>.log; a program that fails stops the script)
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"
# A program that refuses because the computer is busy is started again after 20 seconds, at most 200 times.
run() { n=$1; p=$2; shift 2; w=0
  until "$PY" -I -B "$HERE/$p.py" "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $w -lt 200 ]; then w=$((w+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; }
s=100
for z in "8 32 0.1 3000" "8 16 0.25 4000" "8 8 0.5 5000" "8 4 1 6000" "8 4 2 6000" "8 4 4 6000" "12 32 0.1 1800" "12 16 0.25 2400" "12 8 0.5 3000" "12 4 1 4000" "12 4 2 4000" "12 4 4 4000" "4 8 0.5 6000" "6 8 0.5 6000" "16 8 0.5 1500"; do
  set -- $z; s=$((s+1)); run a1_L$1_T$3 a1_monte_carlo 3 $1 $2 $3 1.5 1 $4 $s; done
run a1_harmonic a1_monte_carlo 3 8 8 0.5 1.5 0 4000 201; run a1_square a1_monte_carlo 2 32 8 0.5 1.5 1 3000 202; run a1_chain a1_monte_carlo 1 64 8 0.5 1.5 1 8000 203
run a2 a2_ring; run a3 a3_harmonic; run a4 a4_clamped; run a5 a5_single_atom; run b1 b1_field; run figure figure "$OUT"
echo "RESULT RUNS COMPLETE"
