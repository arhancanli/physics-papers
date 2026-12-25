#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With LOGDIR the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the last section only. It does not verify the proofs.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# Control 1: the exponent 2 instead of 4 must be refused.
if "$PY" -I -B "$HERE/check.py" "$D" 2 > /dev/null 2>&1; then echo "RESULT FAILED: control 1 passed but must fail"; exit 1; else echo "control 1 (exponent 2) failed, as it must"; fi
# Control 2: outputs in which the good and the bad infrared coupling are exchanged must be refused.
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/^P1 g=0.4, <=2 photons/XX/' -e 's/^CONTROL (i).*/P1 g=0.4, <=2 photons/' -e 's/^XX/CONTROL (i)/' "$D/b1_scales.log" > "$T/b1_scales.log"
if "$PY" -I -B "$HERE/check.py" "$T" > /dev/null 2>&1; then echo "RESULT FAILED: control 2 passed but must fail"; exit 1; else echo "control 2 (infrared couplings exchanged) failed, as it must"; fi
rm -f "$T"/*.log; rmdir "$T"
echo "RESULT ALL PASSED"
