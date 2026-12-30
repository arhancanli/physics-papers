#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With LOGDIR the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# Control 1: the best CHSH value without the circular correlation must be refused.
if "$PY" -I -B "$HERE/check.py" "$D" linear > /dev/null 2>&1; then echo "RESULT FAILED: control 1 passed but must fail"; exit 1; else echo "control 1 (circular correlation left out) failed, as it must"; fi
# Control 2: outputs in which the lines 2p_3/2 and 2p_1/2 are exchanged must be refused.
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/j=3\/2/j=9/' -e 's/j=1\/2/j=3\/2/' -e 's/j=9/j=1\/2/' "$D/a2.log" > "$T/a2.log"
if "$PY" -I -B "$HERE/check.py" "$T" > /dev/null 2>&1; then echo "RESULT FAILED: control 2 passed but must fail"; exit 1; else echo "control 2 (the two lines exchanged) failed, as it must"; fi
# Control 3: the atom without the splitting or the shifts of the levels in the generator (column "control" in place of "error") must be refused.
U=$(mktemp -d); cp "$D"/*.log "$U"/; sed -e 's/error=\([0-9.]*\) \(.*\)control=\([0-9.]*\)/error=\3 \2control=\1/' "$D/a3.log" > "$U/a3.log"
if "$PY" -I -B "$HERE/check.py" "$U" > /dev/null 2>&1; then echo "RESULT FAILED: control 3 passed but must fail"; exit 1; else echo "control 3 (splitting or shifts left out) failed, as it must"; fi
echo "RESULT ALL PASSED"
