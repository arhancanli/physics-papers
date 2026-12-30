#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   (every program writes OUTDIR/<name>.log; a program that fails stops the script)
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"
# A program that refuses because the computer is busy is started again after 20 seconds, at most 90 times.
run() { n=$1; p=$2; shift 2; w=0
  until "$PY" -I -B "$HERE/$p.py" "$@" > "$OUT/$n.log" 2>&1; do
    if grep -q '^REFUSED: ' "$OUT/$n.log" && [ $w -lt 90 ]; then w=$((w+1)); sleep 20; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
  done; echo "done $n"; }
i=0; for z in "1.0 1.0 0.1" "1.0 1.0 0.05" "1.0 1.0 0.025" "1.0 1.0 0.0125" "1.0 0.0 0.1" "1.0 0.0 0.05" "1.0 0.0 0.025" "1.4 1.0 0.025"; do i=$((i+1)); set -- $z; run a1_$i a1_one_electron $1 $2 $3; done
run a2 a2_hydrogen_sum; run a3 a3_partial_waves; run a4 a4_vertex_state; run b1 b1_hydrogen_profile; run b2_A b2_two_electrons A
for a in 0.1 0.05 0.025 0.0125; do run b2_B_$a b2_two_electrons B $a; done
run b3 b3_fast_electron; run figure figure "$OUT"
echo "RESULT RUNS COMPLETE"
