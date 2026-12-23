#!/bin/sh
# Runs parts of program 1, one after another (single thread, about 50 MB of memory; each part takes one to four minutes).
# usage: run_prog1.sh PYTHON OUTDIR "CASE PART [SLOPE]" ["CASE PART [SLOPE]" ...]      see prog1_run.py for the parts
cd "$(dirname "$0")" || exit 1
PY=$1; OUT=$2; shift 2; mkdir -p "$OUT"; bad=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
for a in "$@"; do
  f="$OUT/prog1_$(echo "$a" | tr ' :' '__').log"
  nice -n 10 "$PY" -I -B prog1_run.py $a > "$f" 2>&1 || bad=1
  grep -E "RESULT|STUCK|Error" "$f"
done
exit $bad
