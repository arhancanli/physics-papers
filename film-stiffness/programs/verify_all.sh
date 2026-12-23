#!/bin/sh
# usage: sh verify_all.sh [python]      runs the programs one after the other, writes out/, compares with nothing but their own verdict
# Last line ALL VERIFIED with exit status 0 only if every program ends with RESULT OK and every control is refused.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"
if ! "$PY" $PYFLAGS -c 'import sys, numpy, scipy, mpmath; print("python", sys.version.split()[0], "numpy", numpy.__version__)'; then
  echo "python with numpy, scipy and mpmath is needed (requirements.txt)"; echo "FAILED"; exit 1; fi
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
rm -rf out; mkdir out || exit 1
bad=0; good=0
for p in constants rivasseau rotors rings_blocks torus_strips; do
  "$PY" $PYFLAGS ./$p.py > out/$p.log 2>&1; r=$?
  if [ $r = 0 ] && [ "$(tail -n 1 out/$p.log)" = "RESULT OK" ]; then echo "$p: OK"; good=$((good+1)); else echo "$p: NOT OK (exit status $r)"; bad=1; fi
  "$PY" $PYFLAGS ./$p.py control > out/${p}_control.log 2>&1; r=$?
  if [ $r = 1 ] && [ "$(tail -n 1 out/${p}_control.log)" = "RESULT FAIL" ]; then echo "$p control: refused, as it must be"; good=$((good+1)); else echo "$p control: NOT REFUSED (exit status $r)"; bad=1; fi
done
if [ $bad = 0 ] && [ $good = 10 ]; then echo "ALL VERIFIED"; exit 0; fi
echo "FAILED"; exit 1
