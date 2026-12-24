#!/bin/sh
# Checks the computer part of the paper.   usage:  PY=python3 sh verify_all.sh MODE
#   all      the finite inequalities of Section 3 by two programs, the tests on small systems by two programs, all controls
#   quick    the same with fewer random models
#   logs     no computation: checks that the reference logs in ../logs are complete, contain all controls and have no violation
# Exit status 0 and the last line PASSED only if every step gives the stated result and every false statement is refused.
# Fresh logs go to the folder OUT (default: a new temporary folder). Time and memory: see README.md.
cd "$(dirname "$0")" || exit 1
PY="${PY:-python3}"; st=0; mode="${1:-}"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
say() { echo "$1"; case "$1" in FAILED*) st=1;; esac; }
# look NAME LAST-LINE CONTROLS PROVED : the log ends with LAST-LINE, has this number of refused controls and of proved ranges, and nothing bad
look() { f="$D/$1.log"; [ -f "$f" ] || { say "FAILED   $1: no log"; return; }
  if [ "$(tail -1 "$f")" = "$2" ] && [ "$(grep -c 'CONTROL REFUSED as it must be' "$f")" -eq "$3" ] && [ "$(grep -c '^proved row\|^cells' "$f")" -eq "$4" ] \
     && ! grep -q 'VIOLATED\|Traceback\|Warning\|NOT PROVED' "$f"; then say "passed   $1  $5"; else say "FAILED   $1, see $f"; fi; }
refused() { f="$D/$1.log"; [ -f "$f" ] || { say "FAILED   $1: no log"; return; }
  if [ "$(tail -1 "$f")" = "$2" ] && grep -qi 'not proved' "$f" && ! grep -q 'Traceback' "$f"; then say "refused  $1  (the false constant 1/55)"; else say "FAILED   $1: a false constant is not refused"; fi; }
run() { n="$1"; want="$2"; shift 2; t0=$(date +%s); "$PY" -I -B "$@" > "$D/$n.log" 2>&1; s=$?; T="$(($(date +%s)-t0)) s"; [ $s -eq "$want" ] || say "FAILED   $n: exit status $s"; }
judge() { case "$1" in
  certificate_a) look certificate_a "RESULT certificate_a OK" 0 4 "$T";;
  certificate_b) look certificate_b "RESULT certificate_b OK" 0 1 "$T";;
  certificate_a_false) refused certificate_a_false "RESULT certificate_a REFUSED";;
  certificate_b_false) refused certificate_b_false "RESULT certificate_b REFUSED";;
  test_a) look test_a "RESULT test_a OK, violations 0" 6 0 "$T";;
  test_b) look test_b "RESULT test_b OK, violations 0" 5 0 "$T";; esac; }
case "$mode" in
  logs) D=../logs; T="(reference log)"; for n in certificate_a certificate_b certificate_a_false certificate_b_false test_a test_b; do judge $n; done;;
  all|quick) "$PY" -I -B -c 'import sys, numpy, scipy, flint; sys.exit(sys.version_info < (3, 10))' 2>/dev/null || { echo "Python 3.10 or newer with the modules of requirements.txt does not start: $PY"; echo "FAILED"; exit 1; }
    D="${OUT:-$(mktemp -d)}"; mkdir -p "$D" || exit 1; q=""; [ "$mode" = quick ] && q=quick
    run certificate_a 0 certificate_a.py; judge certificate_a
    run certificate_b 0 certificate_b.py; judge certificate_b
    run certificate_a_false 1 certificate_a.py 1/55; judge certificate_a_false
    run certificate_b_false 1 certificate_b.py 1/55; judge certificate_b_false
    run test_a 0 test_a.py $q; judge test_a
    run test_b 0 test_b.py $q; judge test_b;;
  *) sed -n '2,7p' "$0"; exit 1;; esac
if [ $st -eq 0 ]; then echo "PASSED"; else echo "FAILED"; exit 1; fi
