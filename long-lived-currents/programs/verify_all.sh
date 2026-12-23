#!/bin/sh
# usage: sh verify_all.sh [python]     One program at a time, one thread, below 200 MB; about two minutes. Logs go to out/.
# The last line is ALL VERIFIED, with exit status 0, only if every test passes and both controls are refused.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"
if ! "$PY" $PYFLAGS -c 'import sys, numpy, scipy; print("python", sys.version.split()[0], "numpy", numpy.__version__, "scipy", scipy.__version__)'; then
  echo "python with numpy and scipy is needed (requirements.txt)"; echo "FAILED"; exit 1; fi
export PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
rm -rf out; mkdir -p out || exit 1; bad=0
piece() { # name of the log, expected result (pass or refuse), program, arguments
  n=$1; want=$2; shift 2; "$PY" $PYFLAGS "$@" > "out/$n.log" 2>&1; r=$?; last=$(tail -n 1 "out/$n.log")
  case "$want $r $last" in
    "pass 0 RESULT all tests passed") echo "$n: passed";;
    "refuse 1 RESULT FAIL "*) echo "$n: refused, as it must be";;
    *) echo "$n: UNEXPECTED (exit status $r): $last"; bad=1;;
  esac; }
piece a1 pass a1_chains_and_flux.py
piece a2 pass a2_layers_and_constants.py
piece a2_control refuse a2_layers_and_constants.py control
piece b1 pass b1_ring_of_four.py
piece b1_control refuse b1_ring_of_four.py control
piece b2 pass b2_islands.py
piece n1 pass n1_numbers.py
piece n2 pass n2_numbers.py out/n1.log
if [ "$bad" = 0 ]; then echo "ALL VERIFIED"; exit 0; fi
echo "FAILED"; exit 1
