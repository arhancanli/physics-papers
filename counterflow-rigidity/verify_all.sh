#!/bin/sh
# Runs all programs one after the other (about 5 to 10 minutes, below 300 MB) and writes their output to the folder out/.
# usage: sh verify_all.sh [python]      default: python3 (needs numpy, scipy and python-flint)
# Exit status 0 only if Python works, every program ends with "RESULT ok" (which includes that its controls fail as they should),
# and the numbers printed in the paper agree with the output.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 OPENBLAS_NUM_THREADS=2 MKL_NUM_THREADS=2
if ! "$PY" -c 'import sys, numpy, scipy, flint; sys.exit(0 if sys.version_info >= (3, 9) else 1)' 2>/dev/null || [ "$("$PY" -c 'print(6*7)' 2>/dev/null)" != 42 ]; then
  echo "NOT VERIFIED: '$PY' is not a working Python (3.9 or later) with numpy, scipy and python-flint"; exit 2
fi
rm -rf out; mkdir out || exit 1
bad=0; n=0
for t in certificate_constants constants_walks test_two_layers test_paths test_matrix_ring test_one_rotor check_paper; do
  "$PY" -I -B "programs/$t.py" out > "out/$t.log" 2>&1; r=$?; n=$((n+1))
  if [ "$r" -eq 0 ] && [ "$(tail -n 1 "out/$t.log")" = "RESULT ok" ] && ! grep -q "Traceback\|FAILED" "out/$t.log"; then echo "ok      $t"
  else echo "FAILED  $t (exit status $r), see out/$t.log"; bad=1; fi
done
if [ "$bad" -eq 0 ] && [ "$n" -eq 7 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
