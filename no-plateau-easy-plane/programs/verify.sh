#!/bin/sh
# usage: PYTHON=python3 sh verify.sh     needs numpy and scipy; about one minute, below 300 MB
cd "$(dirname "$0")" || exit 1
PY=${PYTHON:-python3}; fail=0
for s in 1 2; do
  echo "== gap_test.py $s"; "$PY" -B gap_test.py $s || fail=1
  echo "== box_test.py $s"; "$PY" -B box_test.py $s || fail=1
done
if [ $fail -eq 0 ]; then echo "ALL TESTS PASS (floating point; the theorems are proved in the paper)"; else echo "FAILED"; fi
exit $fail
