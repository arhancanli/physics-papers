#!/bin/sh
# Runs every check of the paper, one after the other (some minutes, below 250 MB). Needs Python 3 with numpy. PYTHON=... chooses another interpreter.
# Every program ends with an error if a check fails or if a control that must fail does not fail.
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; bad=0
for n in mirror_exact mirror_field lemma_sign thresholds table_check lab_test warping; do
  "$P" -B "$n.py" > "logs/$n.log" 2>&1 || { bad=1; echo "FAILED: $n"; }
  echo "== $n"; cat "logs/$n.log"
done
[ $bad -eq 0 ] && echo "all checks passed"; exit $bad
