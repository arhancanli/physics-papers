#!/bin/sh
# Runs the programs again and compares their outputs with the paper.  It does not verify the proofs.
# usage: sh programs/verify.sh [python]         (about ten minutes, one thread, less than 100 MB; needs the packages of requirements.txt)
#        sh programs/verify.sh [python] logs    only compares the stored logs with the paper (a few seconds)
# Two controls must fail: the formula of Frank and Tamm with an additional local-field factor ((n^2+2)/3)^2, in a3_bound_check.py and in check.py.
P=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); O=$D/logs; T=$(mktemp -d) || exit 1
if [ "$2" != logs ]; then O=$T/logs; sh "$D/run_all.sh" "$P" "$O" || exit 1; fi
i=0  # a program that refuses to start on a busy computer (exit code 75) is tried again after a minute
while :; do "$P" -I -B "$D/a3_bound_check.py" 2 1 control > "$T/c1" 2>&1; [ $? -eq 75 ] && [ $i -lt 30 ] || break; i=$((i+1)); sleep 60; done
grep -q "RESULT a3 FAILED" "$T/c1" || { cat "$T/c1"; echo "RESULT FAILED: the control of a3_bound_check.py passed or did not run"; exit 1; }
echo "ok     control: with a local-field factor the bound of Theorem D is violated"
"$P" -I -B "$D/check.py" "$O" || { echo "RESULT FAILED"; exit 1; }
if "$P" -I -B "$D/check.py" "$O" control > "$T/c2" 2>&1; then echo "RESULT FAILED: the control of check.py passed, so the comparison is blind"; exit 1; fi
grep -q "FAILED Frank-Tamm" "$T/c2" || { cat "$T/c2"; echo "RESULT FAILED: the control of check.py did not fail as expected"; exit 1; }
echo "ok     control: check.py detects the wrong formula"; echo "outputs in $O"; echo "RESULT ALL PASSED"
