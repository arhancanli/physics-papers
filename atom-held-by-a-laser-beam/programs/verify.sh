#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With LOGDIR the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# A control counts only if check.py runs to its end and refuses; a program that stops before the end is an error.
ctl() { n=$1; what=$2; shift 2; X=$(mktemp)
  if "$PY" -I -B "$HERE/check.py" "$@" > "$X" 2>&1; then echo "RESULT FAILED: control $n passed but must fail"; exit 1; fi
  if grep -q '^CHECK FAILED' "$X"; then echo "control $n ($what) failed, as it must"; rm -f "$X"; else echo "RESULT FAILED: control $n stopped before the end"; tail -2 "$X"; exit 1; fi; }
# Control 1: the depth from the paraxial formula 2P/(pi w^2) must be refused.
ctl 1 "paraxial depth" "$D" 1.0898
# Control 2: the periods of the comparison potential in place of the true ones must be refused.
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e 's/^  tx .*/  tx           1.4353425 .. 1.4353425/' "$D/beam.log" > "$T/beam.log"
ctl 2 "period of the comparison potential" "$T"
# Control 3: the evolution compared with the wrong sign of the potential must be refused.
U=$(mktemp -d); cp "$D"/*.log "$U"/; sed -e 's/50 cycles [0-9.e-]* \(.*\) V \([0-9.e-]*\)$/50 cycles \2 \1 V \2/' "$D/remainder.log" > "$U/remainder.log"
ctl 3 "wrong sign of the potential" "$U"
# Control 4: outputs in which lines are missing must be refused, one case after the other (the last region; the toy atom; the recursion with random matrices).
for c in 'beam:region sigma<=1:' 'toy:t=300' 'algebra:asymmetry of all'; do W=$(mktemp -d); cp "$D"/*.log "$W"/; f=${c%%:*}; grep -v "${c#*:}" "$D/$f.log" > "$W/$f.log"; ctl 4 "missing lines in $f.log" "$W"; done
echo "RESULT ALL PASSED"
