#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With LOGDIR the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# Control 1: the formula of the Hanle effect with x replaced by x/2 must be refused.
if "$PY" -I -B "$HERE/check.py" "$D" 0.5 > /dev/null 2>&1; then echo "RESULT FAILED: control 1 passed but must fail"; exit 1; else echo "control 1 (Hanle formula with x/2) failed, as it must"; fi
# Control 2: outputs in which the levels J = 3/2 and J = 1/2 are exchanged must be refused.
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/J=3\/2/J=9/' -e 's/J=1\/2/J=3\/2/' -e 's/J=9/J=1\/2/' "$D/a1.log" > "$T/a1.log"
if "$PY" -I -B "$HERE/check.py" "$T" > /dev/null 2>&1; then echo "RESULT FAILED: control 2 passed but must fail"; exit 1; else echo "control 2 (levels J exchanged) failed, as it must"; fi
# Control 3: the atom without the level shifts of order g^2 (column "control" in place of "error") must be refused.
U=$(mktemp -d); cp "$D"/*.log "$U"/; sed -e 's/error=[0-9.]* \(.*\)control=\([0-9.]*\)/error=\2 \1control=\2/' "$D/a2.log" > "$U/a2.log"
if "$PY" -I -B "$HERE/check.py" "$U" > /dev/null 2>&1; then echo "RESULT FAILED: control 3 passed but must fail"; exit 1; else echo "control 3 (level shifts left out) failed, as it must"; fi
echo "RESULT ALL PASSED"
