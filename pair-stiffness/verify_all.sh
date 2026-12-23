#!/bin/sh
# Runs the seven test programs one after the other (about 15 minutes) and writes their output to the folder out/.
# usage: sh verify_all.sh [python]      default: python3 (needs numpy and scipy)
# Exit status 0 only if Python works and every program ends with "RESULT ok", which includes that its controls fail as they should.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS="${OMP_NUM_THREADS:-2}" VECLIB_MAXIMUM_THREADS="${VECLIB_MAXIMUM_THREADS:-2}" OPENBLAS_NUM_THREADS="${OPENBLAS_NUM_THREADS:-2}"
if ! "$PY" -c 'import sys, numpy, scipy; sys.exit(0 if sys.version_info >= (3, 8) else 1)' 2>/dev/null; then
  echo "NOT VERIFIED: '$PY' is not a working Python (3.8 or later) with numpy and scipy"; exit 2
fi
rm -rf out; mkdir out || exit 1
bad=0; n=0
for t in test1a_domination test1b_ring test2a_reflection test2b_inequality test3a_checks test3b_signs test4_block; do
  "$PY" -B "programs/$t.py" > "out/$t.log" 2>&1; r=$?; n=$((n+1))
  if [ "$r" -eq 0 ] && [ "$(tail -n 1 "out/$t.log")" = "RESULT ok" ] && ! grep -q "Traceback" "out/$t.log"; then echo "ok      $t"
  else echo "FAILED  $t (exit status $r), see out/$t.log"; bad=1; fi
done
if [ "$bad" -eq 0 ] && [ "$n" -eq 7 ]; then echo "ALL VERIFIED"; else echo "NOT VERIFIED"; exit 1; fi
