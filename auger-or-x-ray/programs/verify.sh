#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With LOGDIR the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# Control 1: half the Auger rate in the formula for the shares must be refused.
if "$PY" -I -B "$HERE/check.py" "$D" 0.5 > /dev/null 2>&1; then echo "RESULT FAILED: control 1 passed but must fail"; exit 1; else echo "control 1 (half the Auger rate) failed, as it must"; fi
# Control 2: a table in which the Auger rate and the X-ray rate are exchanged must be refused.
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/GA=/GQ=/' -e 's/GX=/GA=/' -e 's/GQ=\([^ ]*\) GA=\([^ ]*\)/GA=\2 GX=\1/' "$D/a1.log" > "$T/a1.log"
if "$PY" -I -B "$HERE/check.py" "$T" > /dev/null 2>&1; then echo "RESULT FAILED: control 2 passed but must fail"; exit 1; else echo "control 2 (electron and photon exchanged) failed, as it must"; fi
# Control 3: outputs of program 2 in which the full width and the own rate as width are exchanged must be refused.
U=$(mktemp -d); cp "$D"/*.log "$U"/; sed -e 's/full width \([0-9.]*\), own rate only (C2) \([0-9.]*\)/full width \2, own rate only (C2) \1/' "$D/b2_main.log" > "$U/b2_main.log"
if "$PY" -I -B "$HERE/check.py" "$U" > /dev/null 2>&1; then echo "RESULT FAILED: control 3 passed but must fail"; exit 1; else echo "control 3 (line width exchanged) failed, as it must"; fi
echo "RESULT ALL PASSED"
