#!/bin/sh
# Runs the programs again and compares their outputs with the numbers in the paper.  It does not verify the proofs.
# usage: sh programs/verify.sh [python]         (about ten minutes, one thread, at most 300 MB; needs numpy, scipy)
#        sh programs/verify.sh [python] logs    only compares the stored logs with the paper (a second)
# Three controls must behave as expected: two must fail (a wrong constant in Lemma 4.1, a changed digit), and without time reversal the law must be violated in single channels.
P=${1:-python3}; D=$(cd "$(dirname "$0")" && pwd); O=$D/logs
run() { n=$1; shift; "$P" -I -B "$D/$n.py" "$@" > "$O/$n.log" 2> "$O/$n.err" || { cat "$O/$n.err"; echo "RESULT FAILED $n"; exit 1; }; echo "ran    $n"; }
T=$(mktemp -d) || exit 1
if "$P" -I -B "$D/b4_covariance.py" control > "$T/c1" 2>&1; then echo "RESULT FAILED: the control of b4_covariance.py passed"; exit 1; fi
grep -q FAILED "$T/c1" || { cat "$T/c1"; echo "RESULT FAILED: the control did not run"; exit 1; }
echo "ok     control: the wrong constant K = 1 is detected"
if [ "$2" != logs ]; then
  O=$(mktemp -d) || exit 1
  run b4_covariance; run a1_spectrum; run a2_packets; run b5_closed_cavity; run b3_matched_hole; run b2_channels; run b1_finite_atoms 16 8 4,8,16,32
fi
"$P" -I -B "$D/check.py" "$O" || { echo "RESULT FAILED"; exit 1; }
if "$P" -I -B "$D/check.py" "$O" control > "$T/c2" 2>&1; then echo "RESULT FAILED: the control of check.py passed, so the comparison is blind"; exit 1; fi
[ "$(grep -c FAILED "$T/c2")" = 1 ] || { echo "RESULT FAILED: the control of check.py did not fail at one place"; exit 1; }
echo "ok     control: a changed digit is detected"; echo "outputs in $O"; echo "RESULT ALL PASSED"
