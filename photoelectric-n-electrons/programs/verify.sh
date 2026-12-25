#!/bin/sh
# Runs the programs again and compares their outputs with the numbers in the paper.  It does not verify the proofs.
# usage: sh programs/verify.sh [python]         (about twenty minutes, two threads, about 320 MB; needs numpy, scipy, mpmath)
#        sh programs/verify.sh [python] logs    only compares the stored logs with the paper (a few seconds)
# Two controls must fail: the inequality (5.1) without its correction term, and the comparison with a wrong constant in the golden rule.
P=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); O=$D/logs; T=$(mktemp -d) || exit 1
if [ "$2" != logs ]; then O=$T/logs; sh "$D/run_all.sh" "$P" "$O" || exit 1; fi
if "$P" -I -B "$D/a1_flux.py" control > "$T/c1" 2>&1; then echo "RESULT FAILED: the control of a1_flux.py passed"; exit 1; fi
grep -q "RESULT a1 FAILED" "$T/c1" || { cat "$T/c1"; echo "RESULT FAILED: the control of a1_flux.py did not run"; exit 1; }
echo "ok     control: without the correction term (5.1) is violated"
"$P" -I -B "$D/check.py" "$O" || { echo "RESULT FAILED"; exit 1; }
if "$P" -I -B "$D/check.py" "$O" control > "$T/c2" 2>&1; then echo "RESULT FAILED: the control of check.py passed, so the comparison is blind"; exit 1; fi
grep -q "FAILED golden rule" "$T/c2" || { cat "$T/c2"; echo "RESULT FAILED: the control of check.py did not fail as expected"; exit 1; }
echo "ok     control: a wrong constant in the golden rule is detected"; echo "outputs in $O"; echo "RESULT ALL PASSED"
