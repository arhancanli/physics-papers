#!/bin/sh
# usage: sh verify.sh PYTHON [LOGDIR]   With "logs" (or a folder) the stored outputs are compared with the paper; without it everything is run again.
# This tests the numbers of the paper only. It does not verify the proofs. New outputs and copies stay in temporary folders of the system.
PY=${1:-python3}; HERE=$(cd "$(dirname "$0")" && pwd); case "$2" in "") D=$(mktemp -d); sh "$HERE/run_all.sh" "$PY" "$D" || exit 1;; logs) D="$HERE/logs";; *) D="$2";; esac
"$PY" -I -B "$HERE/check.py" "$D" || { echo "RESULT FAILED: numbers"; exit 1; }
# must_fail NAME LOGDIR GROUP: the untouched logs pass this group, the changed logs must not.
must_fail() {
  "$PY" -I -B "$HERE/check.py" "$D" "$3" > /dev/null 2>&1 || { echo "RESULT FAILED: group $3 does not pass with the right logs"; exit 1; }
  if "$PY" -I -B "$HERE/check.py" "$2" "$3" > /dev/null 2>&1; then echo "RESULT FAILED: control ($1) passed but must fail"; exit 1; else echo "control ($1) failed, as it must"; fi; }
# Control 1: harmonic oscillator in place of the atom, in each of the three programs separately.
for f in formulas windows windows_second; do T=$(mktemp -d); cp "$D"/*.log "$T"/
  case $f in formulas) sed -e '/g2_atom/d' -e 's/g2_oscillator/g2_atom/' "$D/formulas.log" > "$T/formulas.log";;
    windows) sed 's/oscillator/atom/' "$D/windows_oscillator.log" > "$T/windows_atom_005.log";;
    windows_second) sed 's/second_oscillator/second_atom/' "$D/windows_second_oscillator.log" > "$T/windows_second_atom.log";; esac
  must_fail "harmonic oscillator in place of the atom, $f" "$T" antibunching; done
# Control 2: the mirrored spectrum. Control 3: the spectrum for a wrong Rabi frequency.
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e '/L1_formula/d' -e 's/L1_mirrored/L1_formula/' "$D/spectrum.log" > "$T/spectrum.log"; must_fail "mirrored spectrum" "$T" sign
T=$(mktemp -d); cp "$D"/*.log "$T"/; sed -e '/mollow_L1_[26]/d' -e 's/L1_wrong_drive/L1/' "$D/spectrum_second.log" > "$T/spectrum_second.log"; must_fail "Rabi frequency 0.8 Omega" "$T" drive
echo "RESULT ALL PASSED"
