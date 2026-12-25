#!/bin/sh
# Runs the programs again and compares them with each other and with the numbers in the paper.  It does not verify the proofs.
# usage: sh programs/verify.sh [python]      (about four minutes, one thread, less than 200 MB; needs mpmath, numpy, python-flint)
#        sh programs/verify.sh [python] logs  only compares the stored logs with the paper
P=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); O=$D/logs; R="0.1,3,8.5,5.6636614480,0.65 0.5,6.6,15,11.883572934,0.75 1,13.8,27.5,24.417643691,0.95"
if [ "$2" != logs ]; then
  O=$(mktemp -d) || exit 1; set -- $R
  "$P" -I -B "$D/formulas.py" > "$O/formulas.log" || { cat "$O/formulas.log"; echo "RESULT FAILED formulas"; exit 1; }
  if "$P" -I -B "$D/formulas.py" control > "$O/formulas_control.log"; then echo "RESULT FAILED: the control of formulas.py passed"; exit 1; fi
  "$P" -I -B "$D/modes_a.py" "$1,60,140" "$2,80,240" "$3,50,220" > "$O/modes_a.log" || { echo "RESULT FAILED modes_a"; exit 1; }
  "$P" -I -B "$D/modes_b.py" test "$1,60,140" "$2,80,240" "$3,100,380" > "$O/modes_b.log" || { echo "RESULT FAILED modes_b"; exit 1; }
  "$P" -I -B "$D/chain.py" 0.3 8 1 120 30 1 254 60 0,1,2 304 90 2 400 > "$O/chain.log" || { echo "RESULT FAILED chain"; exit 1; }
  grep -q "agree to 1e-25: True" "$O/modes_b.log" || { echo "RESULT FAILED modes_b test"; exit 1; }
fi
"$P" -I -B "$D/check.py" "$O" || { echo "RESULT FAILED"; exit 1; }
if "$P" -I -B "$D/check.py" "$O" control > "$O/check_control.log"; then echo "RESULT FAILED: the control passed, so the comparison is blind"; exit 1; fi
echo "ok     control: a changed digit is detected"; echo "outputs in $O"; echo "RESULT ALL PASSED"
