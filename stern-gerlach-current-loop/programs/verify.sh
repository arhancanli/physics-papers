#!/bin/sh
# usage: sh verify.sh PYTHON [logs]   With "logs" the stored outputs are compared with the paper (seconds); without it everything is run again (about ten minutes, C++ compiler needed).
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
must_fail() { if "$PY" -I -B "$HERE/check.py" "$1" > /dev/null 2>&1; then echo "RESULT FAILED: $2 passed but must fail"; exit 1; else echo "$2 failed, as it must"; fi; }
# Control 1: the outputs of program 2 for hydrogen and silver exchanged.
T=$(mktemp -d); cp "$D"/*.log "$T"/; cp "$D/loop2_H.log" "$T/loop2_107Ag.log"; cp "$D/loop2_107Ag.log" "$T/loop2_H.log"; must_fail "$T" "control 1 (hydrogen and silver exchanged)"
# Control 2: the magnet with a zero of the field on the path reported as certified.
U=$(mktemp -d); cp "$D"/*.log "$U"/; cp "$D/loop2_107Ag.log" "$U/loop2_zero.log"; must_fail "$U" "control 2 (field zero on the path accepted)"
# Control 3: the field check in which the formula with the wrong sign in front of the loop passes as program 2.
W=$(mktemp -d); cp "$D"/*.log "$W"/; sed -e '/^program 2 /d' -e 's/^CONTROL program 2, old sign  */program 2 /' "$D/field.log" > "$W/field.log"; must_fail "$W" "control 3 (wrong sign of the field in front of the loop)"
echo "RESULT ALL PASSED"
