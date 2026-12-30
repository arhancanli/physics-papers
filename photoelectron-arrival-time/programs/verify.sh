#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With LOGDIR the stored outputs are compared with the paper; without it everything is run again.
# This tests numbers only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
control() { n=$1; shift; if "$PY" -I -B "$HERE/check.py" "$@" > /dev/null 2>&1; then echo "RESULT FAILED: control passed but must fail: $n"; exit 1; else echo "control ($n) failed, as it must"; fi; }
control "the phase term left out" "$D" 0
control "the Coulomb logarithm left out" "$D" 1 0
control "a smaller second term in (1.5)" "$D" 1 1 0.014
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/rest=[0-9.]* \(.*\)wrong_sign=\([0-9.]*\)/rest=\2 \1wrong_sign=\2/' "$D/a5.log" > "$T/a5.log"; control "the wrong sign of the oscillating term in (4.4)" "$T"
echo "RESULT ALL PASSED"
