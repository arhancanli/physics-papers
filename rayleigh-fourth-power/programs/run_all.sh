#!/bin/sh
# usage: sh run_all.sh PYTHON OUTDIR   (every program writes OUTDIR/<name>.log; a program that refuses or fails stops the script)
PY=${1:-python3}; OUT=${2:-out}; HERE=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"
for n in a1_atom a2_dressed a3_raman b2_oscillator b3_anharmonic b4_sum_rule b5_molecule b1_scales; do
  if "$PY" -I -B "$HERE/$n.py" "$OUT" > "$OUT/$n.log" 2>&1; then echo "done $n"; else echo "RESULT FAILED at $n"; tail -3 "$OUT/$n.log"; exit 1; fi
done
echo "RESULT RUNS COMPLETE"
