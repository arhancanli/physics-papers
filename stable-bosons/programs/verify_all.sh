#!/bin/sh
# Runs both programs and all controls, writes the output to out/, compares the common table and the reference logs.
# usage: sh verify_all.sh [python]     exit status 0 only if both programs pass, agree, and every control is refused
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1; mkdir -p out; st=0
run() { "$PY" -B "$1.py" > "out/$1.log" 2>&1 || st=1; r=$(grep '^RESULT' "out/$1.log") && echo "$r" || { echo "NO RESULT: $1"; st=1; }
  if cmp -s "out/$1.log" "logs/$1.log"; then echo "    same output as logs/$1.log"; else echo "    output differs from logs/$1.log (rounding errors may do this); compare the two files"; fi; }
ctl() { n="control_$1_$2"; if "$PY" -B "$1.py" control "$2" > "out/$n.log" 2>&1; then echo "CONTROL NOT REFUSED: $n"; st=1
  elif grep -q '^REFUSED' "out/$n.log"; then echo "control refused: $(head -1 "out/$n.log")"; else echo "CONTROL FAILED FOR ANOTHER REASON: $n"; st=1; fi; }
run words_exact; run fock_float
grep '^TAB' out/words_exact.log > out/tab1; grep '^TAB' out/fock_float.log > out/tab2
if [ -s out/tab1 ] && cmp -s out/tab1 out/tab2; then echo "both programs give the same table of condensates ($(grep -c TAB out/tab1) numbers, 6 decimals)"; else echo "TABLES DIFFER"; st=1; fi
for k in attraction neighbour signs; do ctl words_exact $k; done
for k in attraction neighbour signs delta-above delta-below; do ctl fock_float $k; done
[ $st -eq 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $st
