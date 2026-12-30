#!/bin/sh
# usage: sh verify.sh PYTHON [logs]   With "logs" the stored outputs are compared with the paper (seconds); without it everything is run again (about three minutes).
# This tests the numbers of the paper only. It does not verify the proofs. New outputs stay in a temporary folder of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/compare.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
must_fail() { if "$PY" -I -B "$HERE/compare.py" "$@" > /dev/null 2>&1; then echo "RESULT FAILED: a control passed but must fail"; exit 1; fi; }
# Control 1: the tables for M = 0 and M = 0.6 exchanged (pure attraction against exchange force).
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/^TABLE M=0.0/TABLE M=Q/' -e 's/^TABLE M=0.6/TABLE M=0.0/' -e 's/^TABLE M=Q/TABLE M=0.6/' "$D/shapes.log" > "$T/shapes.log"; must_fail "$T"; echo "control 1 (forces exchanged) failed, as it must"
# Control 2: the exchange field of the core with the wrong sign in the critical exchange share.
must_fail "$D" wrong_exchange_sign; echo "control 2 (exchange field with the wrong sign) failed, as it must"
# Control 3: repulsion instead of attraction: 4C - L^2 has to be smallest, the round polarised p^3 wins and the band is upside down.
must_fail "$D" repulsion; echo "control 3 (repulsion) failed, as it must"
# Control 4: the claim that one p nucleon is never round in first order (false because of the p_1/2 state).
must_fail "$D" half_state; echo "control 4 (round p_1/2 state overlooked) failed, as it must"
echo "RESULT ALL PASSED"
