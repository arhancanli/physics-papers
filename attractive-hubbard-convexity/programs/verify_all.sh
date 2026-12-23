#!/bin/sh
# Runs both programs and all controls, writes the output to out/, compares the common table and the reference logs.
# usage: sh verify_all.sh [python]
# exit status 0 only if Python and numpy start, both programs pass, their tables agree, and every control is refused (status 3 and the word REFUSED)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; st=0
[ "$("$PY" -B -c 'import sys, numpy; print("ready" if sys.version_info >= (3, 10) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.10 or newer with numpy does not start: $PY"; echo "FAILED"; exit 1; }
rm -rf out; mkdir out || exit 1
run() { "$PY" -B "$1.py" > "out/$1.log" 2>&1; s=$?
  if [ $s -eq 0 ] && [ "$(tail -1 "out/$1.log")" = "RESULT PASS" ] && ! grep -q '^BAD\|Warning\|Traceback' "out/$1.log"; then echo "$1: RESULT PASS"; else echo "$1: FAILED (status $s)"; st=1; fi
  if cmp -s "out/$1.log" "logs/$1.log"; then echo "    same output as logs/$1.log"; else echo "    output differs from logs/$1.log (rounding errors may do this); compare the two files"; fi; }
ctl() { n="control_$1_$2"; "$PY" -B "$1.py" control "$2" > "out/$n.log" 2>&1; s=$?
  if [ $s -eq 3 ] && grep -q '^REFUSED' "out/$n.log"; then echo "control refused: $1: $(head -1 "out/$n.log")"; else echo "CONTROL NOT REFUSED OR BROKEN (status $s): $n"; st=1; fi; }
run minors_exact; run fock_float
grep '^TAB' out/minors_exact.log | sort > out/tab1; grep '^TAB' out/fock_float.log | sort > out/tab2
if [ "$(wc -l < out/tab1 | tr -d ' ')" = 12 ] && cmp -s out/tab1 out/tab2; then echo "both programs give the same numbers for the examples (12 lines, 5 decimals)"; else echo "TABLES DIFFER"; st=1; fi
for p in minors_exact fock_float; do for k in flux neighbour nonbipartite repulsion; do ctl $p $k; done; done
if [ $st -eq 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; fi
exit $st
