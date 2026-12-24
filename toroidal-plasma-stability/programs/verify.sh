#!/bin/sh
# Runs the programs. This does NOT verify the proofs in the paper: it checks one numerical inequality (Proposition 4.4) and tests formulas.
# usage: sh verify.sh [PYTHON] [OUTPUT FOLDER] [all]     needs Python 3.10+, numpy, python-flint; with "all" also scipy (about 40 minutes more)
PY=${1:-python3}; OUT=${2:-out}; ALL=${3:-no}; D=$(cd "$(dirname "$0")" && pwd); mkdir -p "$OUT"; bad=0
run() { log="$OUT/$1.log"; want="$2"; shift 2; "$PY" -I -B "$@" > "$log" 2>&1; if grep -q "$want" "$log"; then echo "ok    $(basename "$log"): $(grep RESULT "$log" | tail -1)"; else echo "FAIL  $(basename "$log")"; bad=1; fi; }
for x in A B C; do run cert1$x "RESULT cert1 OK" "$D/cert1.py" "$D/ex$x.json"; run cert2$x "RESULT cert2 OK" "$D/cert2.py" "$D/ex$x.json"; done
run control1 "RESULT cert1 FAIL" "$D/cert1.py" "$D/control_A.json"
run control2 "RESULT cert2 FAIL" "$D/cert2.py" "$D/control_A.json"
for x in A B C; do run facts$x "RESULT facts OK" "$D/facts.py" "$D/ex$x.json"; done
run identity_test "RESULT identity_test OK" "$D/identity_test.py"
run grid_test "RESULT grid_test done" "$D/grid_test.py"
if [ "$ALL" = all ]; then
  run profile_test "RESULT profile_test done" "$D/profile_test.py"; run local_test "RESULT local_test done" "$D/local_test.py"
  run modes_testA "RESULT modes_test A done" "$D/modes_test.py" A 1,2,3,5; run modes_testB "RESULT modes_test B done" "$D/modes_test.py" B 1,2,3,5; run modes_testC "RESULT modes_test C done" "$D/modes_test.py" C 1,2,3,5
  run control_modes "RESULT control_modes done" "$D/control_modes.py"
fi
[ $bad = 0 ] && echo "ALL PROGRAMS GAVE THE EXPECTED RESULT" || { echo "SOME PROGRAM FAILED"; exit 1; }
