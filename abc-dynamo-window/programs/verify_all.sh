#!/bin/sh
# Checks all certificates in small independent parts and then puts them together.  Can be stopped and started again at any time:
# a part whose log in logs/ ends with a RESULT line without refusals is not repeated; a part killed from outside (status 137) is repeated.
# usage: ./verify_all.sh [p1 | p2 | controls | assemble | all]      environment: PYTHON (default python3), THREADS (default 1, program 2 only),
#        GATE (optional command that is run before every part, for instance one that waits until enough memory is free)
cd "$(dirname "$0")" || exit 1; PY=${PYTHON:-python3}; what=${1:-all}; bad=0; mkdir -p logs
export THREADS=${THREADS:-1} VECLIB_MAXIMUM_THREADS=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
part(){ # program list i n
  log=logs/$1_$2_$3of$4.log; if grep -q '"RESULT"' "$log" 2>/dev/null && ! grep -q '"accepted": false' "$log"; then return 0; fi
  try=0; while [ $try -lt 20 ]; do try=$((try+1)); [ -n "$GATE" ] && $GATE; $PY -I $1.py statements/$2.jsonl $3/$4 "$log"; st=$?
    [ $st -eq 137 ] || break; echo "part $1 $2 $3/$4 was killed from outside, repeating"; sleep 20; done
  if grep -q '"RESULT"' "$log" && ! grep -q '"accepted": false' "$log"; then echo "ok $1 $2 $3/$4"; else echo "FAILED $1 $2 $3/$4 (status $st)"; bad=1; fi; }
lists(){ for a in "others 8" "II 12" "ends 34" "points 14" "middle 7"; do set -- $1 $a; i=0; while [ $i -lt $3 ]; do part $1 $2 $i $3; i=$((i+1)); done; done; }
if [ $what = p1 ] || [ $what = all ] || [ $what = controls ]; then ${CC:-cc} -O3 -ffp-contract=off -shared -fPIC -o p1_kernels.so p1_kernels.c -lm || exit 1; fi
if [ $what = p1 ] || [ $what = all ]; then lists p1_float; fi
if [ $what = p2 ] || [ $what = all ]; then lists p2_interval; fi
if [ $what = controls ] || [ $what = all ]; then $PY -I test_kernels.py logs/test_kernels.log || bad=1; tail -1 logs/test_kernels.log; for p in p1_float p2_interval; do [ -n "$GATE" ] && $GATE; $PY -I controls.py $p logs/controls_$p.log || bad=1; tail -1 logs/controls_$p.log; done; fi
if [ $what = assemble ] || [ $what = all ]; then for p in p1 p2; do $PY -I ${p}_assemble.py logs > logs/theorem_$p.log || bad=1; tail -1 logs/theorem_$p.log; done; fi
[ $bad -eq 0 ] && echo "ALL PARTS OK" || { echo "SOMETHING FAILED"; exit 1; }
