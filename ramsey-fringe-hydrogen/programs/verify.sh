#!/bin/sh
# usage: sh verify.sh PYTHON [logs]   With "logs" the stored outputs are compared with the paper (seconds); without it everything is run again (about six minutes, C++ compiler needed).
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/compare.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
must_fail() { if "$PY" -I -B "$HERE/compare.py" "$1" > /dev/null 2>&1; then echo "RESULT FAILED: $2 passed but must fail"; exit 1; else echo "$2 failed, as it must"; fi; }
# Control 1: the rows A and B of program 2 exchanged.
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/^A eps_P/Q eps_P/' -e 's/^B eps_P/A eps_P/' -e 's/^Q eps_P/B eps_P/' "$D/bound_arb.log" > "$T/bound_arb.log"; must_fail "$T" "control 1 (beams A and B exchanged)"
# Control 2: the start S + z reported as even.
U=$(mktemp -d); cp "$D"/*.log "$U"/; sed -e 's/^\( *CONTROL S + z to z .*\) [-+0-9.e]*$/\1 1.0e-15/' "$D/controls.log" > "$U/controls.log"; must_fail "$U" "control 2 (a start that is not a clock state passes as even)"
# Control 3: the recoil term with the wrong sign in the first-order prediction.
W=$(mktemp -d); cp "$D"/*.log "$W"/; sed -e 's/(recoil \([0-9]\)/(recoil -\1/g' "$D/motion.log" > "$W/motion.log"; must_fail "$W" "control 3 (recoil term with the wrong sign)"
echo "RESULT ALL PASSED"
