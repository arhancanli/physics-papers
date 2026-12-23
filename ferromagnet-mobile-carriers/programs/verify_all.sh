#!/bin/sh
# Runs the three programs and all controls, one after the other (a few minutes, up to 700 MB of memory).
# usage: sh verify_all.sh [python]
# exit status 0 only if Python with numpy and scipy starts, all programs pass with the full number of tests, the common table agrees, and every control is refused
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; st=0
[ "$("$PY" -B -c 'import sys, numpy, scipy.sparse.linalg; print("ready" if sys.version_info >= (3, 10) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.10 or newer with numpy and scipy does not start: $PY"; echo "FAILED"; exit 1; }
rm -rf out; mkdir out || exit 1
run() { "$PY" -B "$1.py" > "out/$1.log" 2> "out/$1.err"; s=$?; n=$(grep -c '^ok ' "out/$1.log")
  if [ $s -eq 0 ] && [ "$(tail -1 "out/$1.log")" = "RESULT PASS" ] && [ "$n" = "$2" ] && ! grep -q '^BAD\|Traceback' "out/$1.log" "out/$1.err"; then echo "$1: RESULT PASS, $n tests"; else echo "$1: FAILED (status $s, $n tests, expected $2)"; st=1; fi; }
ctl() { n="control_$1_$2"; "$PY" -B "$1.py" control "$2" > "out/$n.log" 2>&1; s=$?
  if [ $s -eq 3 ] && grep -q '^REFUSED' "out/$n.log"; then echo "control refused: $1: $(grep '^REFUSED' "out/$n.log")"; else echo "CONTROL NOT REFUSED OR BROKEN (status $s): $n"; st=1; fi; }
run exact_checks 44; run diag_matrix 19; run diag_bits 28
grep '^TAB d=1' out/diag_matrix.log | sort > out/tab1; grep '^TAB d=1' out/diag_bits.log | sort > out/tab2
if [ "$(wc -l < out/tab1 | tr -d ' ')" = 13 ] && cmp -s out/tab1 out/tab2; then echo "programs 2 and 3 give the same energies and multiplicities (13 lines, 6 decimals)"; else echo "TABLES DIFFER"; st=1; fi
for k in gram chain; do ctl exact_checks $k; done
for k in repulsion hopping band link; do ctl diag_matrix $k; done
for k in repulsion hopping line link; do ctl diag_bits $k; done
if [ $st -eq 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; fi
exit $st
