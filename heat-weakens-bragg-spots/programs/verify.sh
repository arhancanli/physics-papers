#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With LOGDIR the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# Control 1: half of the right side of the closed inequality must be refused.
if "$PY" -I -B "$HERE/check.py" "$D" 0.5 > /dev/null 2>&1; then echo "RESULT FAILED: control 1 passed but must fail"; exit 1; else echo "control 1 (closed inequality with a factor 1/2) failed, as it must"; fi
# Control 2: outputs in which the crystal at T = 4 and the crystal at T = 0.1 are exchanged must be refused.
T=$(mktemp -d); cp "$D"/*.log "$T"/; cp "$D/a1_L12_T4.log" "$T/a1_L12_T0.1.log"; cp "$D/a1_L12_T0.1.log" "$T/a1_L12_T4.log"
if "$PY" -I -B "$HERE/check.py" "$T" > /dev/null 2>&1; then echo "RESULT FAILED: control 2 passed but must fail"; exit 1; else echo "control 2 (hot and cold crystal exchanged) failed, as it must"; fi
# Control 3: the table of harmonic blocks with chain and cube exchanged must be refused.
U=$(mktemp -d); cp "$D"/*.log "$U"/; sed -e 's/^d=3 /d=9 /' -e 's/^d=1 /d=3 /' -e 's/^d=9 /d=1 /' "$D/a3.log" > "$U/a3.log"
if "$PY" -I -B "$HERE/check.py" "$U" > /dev/null 2>&1; then echo "RESULT FAILED: control 3 passed but must fail"; exit 1; else echo "control 3 (chain and cube exchanged) failed, as it must"; fi
echo "RESULT ALL PASSED"
