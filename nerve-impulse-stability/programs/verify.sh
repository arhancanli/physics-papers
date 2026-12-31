#!/bin/bash
# usage: bash verify.sh PYTHON OUTFOLDER        about 10 minutes, one thread, below 280 MB. Needs numpy, scipy, mpmath, python-flint (used: 2.5, 1.18, 1.3, 0.9). The last line must be RESULT ALL PASSED.
# FULL=1 bash verify.sh PYTHON OUTFOLDER        makes the existence proof and the matrices along the pulse again, not only the count (about half an hour more, 100 MB of disk space in OUTFOLDER).
# FULL=only bash verify.sh PYTHON OUTFOLDER   only this long part.
# RUN="COMMAND" is put before every start of a program (for example nice). This does not verify the proofs, which are in the paper.
H=$(cd "$(dirname "$0")" && pwd); PY=${1:-python3}; mkdir -p "${2:?outfolder}" || exit 1; O=$(cd "$2" && pwd); export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
bad() { echo "FAILED: $1"; exit 1; }
p() { f=$1; shift; $RUN "$PY" -I -B "$H/$f" "$@"; }
count() { "$PY" -I -B "$H/count.py" "$1" 2>&1; }
one() { p evans.py "$1" contour 2/5 "$O/contour$2.txt" > "$O/contour$2.log" 2>&1 || bad "contour$2"; grep -q "^Hurwitz essential spectrum Re < -0.4000: True" "$O/contour$2.log" || bad "essential spectrum$2"; grep -q "CONTOUR COVERED" "$O/contour$2.log" || bad "contour$2"; count "$O/contour$2.txt" > "$O/count$2.log"
  grep -q "^ACCEPTED number of zeros inside the contour = 1.000000000$" "$O/count$2.log" || bad "count$2"; grep -E "CONTOUR" "$O/contour$2.log"; cat "$O/count$2.log"; }
if [ "$FULL" != only ]; then
# 1. program A: essential spectrum, bound for the eigenvalues, all boxes of the contour with the stored matrices, count
M="$H/logs/matrices.npz"; one "$M" ""; echo "passed: exactly one eigenvalue with Re >= -0.4"
p evans.py "$M" sign > "$O/sign.log" 2>&1 || bad "sign"; tail -2 "$O/sign.log" | head -1
# 2. controls of program A
p evans.py "$M" contour -1/10 "$O/c_right.txt" > "$O/c_right.log" 2>&1 || bad "contour to the right of 0"; count "$O/c_right.txt" > "$O/count_right.log"; grep -q "^ACCEPTED number of zeros inside the contour = 0.000000000$" "$O/count_right.log" || bad "control: contour to the right of 0"
p evans.py "$M" contour 2/5 "$O/c_damage.txt" damage > "$O/c_damage.log" 2>&1; count "$O/c_damage.txt" > "$O/count_damage.log"; grep -q "^ACCEPTED.* = 1.000000000$" "$O/count_damage.log" && bad "control: damaged matrices still give 1"; tail -1 "$O/count_damage.log"
sed '40,43d' "$O/contour.txt" > "$O/c_gap.txt"; count "$O/c_gap.txt" > "$O/count_gap.log"; grep -q "^REFUSED" "$O/count_gap.log" || bad "control: a gap in the contour was accepted"
p pulse.py "$O" wrong > "$O/c_speed.log" 2>&1 || bad "control: wrong speeds"; grep -q "^CONTROL wrong speeds: refused" "$O/c_speed.log" || bad "control: wrong speeds"; echo "passed: program A, with 4 controls"
# 3. program B (folder second): both pulses by the other method, with its own controls
rm -rf "$O/second"; cp -R "$H/second" "$O/second"; PY="$PY" $RUN bash "$O/second/verify.sh" > "$O/second.log" 2>&1; tail -1 "$O/second.log" | grep -q "^ALL CHECKS PASSED" || bad "program B"; cat "$O/second.log"; echo "passed: program B"
fi
# 4. the long part
if [ -n "$FULL" ]; then
  p pulse.py "$O" interval > "$O/pulse_interval.log" 2>&1; grep "INTERVAL IN THE BLOCK" "$O/pulse_interval.log" || bad "interval of speeds"
  p evans.py "$O/matrices.npz" build "$O/transfer.npz" > "$O/build.log" 2>&1; grep "MATRICES BUILT" "$O/build.log" || bad "matrices"; one "$O/matrices.npz" "_new"
  p pulse.py "$O" sides > "$O/pulse_sides.log" 2>&1; grep "^EXISTENCE CERTIFIED" "$O/pulse_sides.log" || bad "existence"
  p pulse.py "$O" shifted > "$O/c_shifted.log" 2>&1; grep "^CONTROL shifted interval: refused" "$O/c_shifted.log" || bad "control: shifted interval"; rm -f "$O/transfer.npz"; echo "passed: existence of the fast pulse, new matrices, with 1 control"
fi
if grep -lE "Traceback|nan" "$O"/*.log; then bad "error in a log"; fi
echo "RESULT ALL PASSED"
