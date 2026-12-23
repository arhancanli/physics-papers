#!/bin/bash
# Repeats the runs for six colours (Appendix A). usage: ./verify_q6.sh     needs: a C++17 compiler (CXX, default c++), python3 (PY) with numpy and python-flint, up to 900 MB of memory
# A step counts as passed only if the program started, ended with exit code 0, printed its result line exactly once, and its WHOLE output contains no word of failure.
cd "$(dirname "$0")" || exit 1
PY=${PY:-python3}; CXX=${CXX:-c++}; O=${OUT:-./out}; C=../certificates/cert_q6.txt; mkdir -p "$O" || exit 1
export OMP_NUM_THREADS=2 OPENBLAS_NUM_THREADS=2 VECLIB_MAXIMUM_THREADS=2 PYTHONDONTWRITEBYTECODE=1
bad=0; say() { echo "six colours, $1 : $2"; [ "$2" = PASSED ] || bad=1; }
step() { # name, log, result line (exact beginning and end), words that must not occur, command ...
  local name=$1 log=$2 want=$3 never=$4; shift 4; rm -f "$log"; "$@" > "$log" 2>&1; local rc=$?
  if [ $rc = 0 ] && [ "$(grep -c -E "$want" "$log")" = 1 ] && ! grep -n -i -E "$never" "$log"; then say "$name" PASSED; else say "$name" FAILED; echo "  exit code $rc, last line:"; fi; tail -1 "$log"; }
W='fail|refus|killed|bad|error|traceback|wrong|warning|abort|nan|not found'
R='^RESULT program N  q = 6  51 intervals  0 <= w <= 1\.0731136  w0 = 1\.0720916[0-9]*  smallest slack 0\.0001[0-9]* : VERIFIED'
[ "$($PY -I -B -c 'import sys, numpy, flint; print(sys.version_info[0], 6*7)' 2>&1)" = "3 42" ] || { say "python with numpy and python-flint" FAILED; echo "SIX COLOURS: SOMETHING FAILED"; exit 1; }
[ -s "$C" ] || { say "certificate file" FAILED; exit 1; }
rm -f "$O/prog4"; $CXX -O2 -std=c++17 -ffp-contract=off prog4.cpp -o "$O/prog4" && [ -x "$O/prog4" ] && say "build" PASSED || say "build" FAILED
step "program 3" "$O/program3.log" "${R/ N / 3 }" "$W" $PY -I -B prog3.py "$C"
step "program 4" "$O/program4.log" "${R/ N / 4 }" "$W" "$O/prog4" "$C"
step "controls" "$O/controls6.log" '^CONTROLS FOR SIX COLOURS: ALL 19 REFUSED FOR EXACTLY THE STATED REASONS$' 'not refused|wrong|killed|traceback|error|warning|abort|not found' $PY -I -B controls6.py "$O/prog4" "$O"
[ $bad = 0 ] && echo "SIX COLOURS: ALL PASSED" || { echo "SIX COLOURS: SOMETHING FAILED"; exit 1; }
