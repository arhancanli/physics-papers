#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With "logs" (or a folder) the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# must_fail NAME LOGDIR GROUP: the untouched logs pass this group, the changed logs must not.
must_fail() {
  "$PY" -I -B "$HERE/check.py" "$D" "$3" > /dev/null 2>&1 || { echo "RESULT FAILED: group $3 does not pass with the right logs"; exit 1; }
  if "$PY" -I -B "$HERE/check.py" "$2" "$3" > /dev/null 2>&1; then echo "RESULT FAILED: control ($1) passed but must fail"; exit 1; else echo "control ($1) failed, as it must"; fi; }
new() { T=$(mktemp -d); cp "$D"/*.log "$T"/; }
# Control 1: the textbook frequency 2 g v in place of the exact splitting, at late times. (The error is compared with g^2.)
new; sed -e '/exact_splitting/d' -e 's/gv_formula_late/exact_splitting/' "$D/toy_atom.log" | awk '/exact_splitting_g/{g=$2; sub(/.*_g/,"",g); $3=$3/(g*g)}{print}' > "$T/toy_atom.log"; must_fail "cos^2(gvt) for all times" "$T" alltimes
# Control 2: the resonance without the shift of order g^2, in both programs.
new; sed -e '/balance_formula/d' -e 's/balance_without_shift/balance_formula/' "$D/toy_atom.log" > "$T/toy_atom.log"; must_fail "resonance without the shift, first program" "$T" shift
new; sed -e '/VALUE second_formula/d' -e 's/second_no_shift/second_formula/' "$D/toy_second.log" > "$T/toy_second.log"; must_fail "resonance without the shift, second program" "$T" shift
# Control 3: an oscillator with equidistant levels in place of the atom. Control 4: a continuous photon number.
new; sed 's/oscillator/atom/' "$D/toy_oscillator.log" > "$T/toy_atom.log"; must_fail "equidistant levels" "$T" ladder
new; sed -e '/formula_max/d' -e '/toy_max/d' -e '/revival_continuous_max/{s/continuous_max/formula_max/;p;s/formula_max/toy_max/;}' "$D/revival.log" > "$T/revival.log"; must_fail "continuous photon number" "$T" revival
echo "RESULT ALL PASSED"
