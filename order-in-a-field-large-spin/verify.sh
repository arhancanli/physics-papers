#!/bin/sh
# usage: sh verify.sh [PYTHON]       default python3; needs mpmath, python-flint, numpy, scipy (programs/requirements.txt).
# About fifteen seconds, one thread, at most about 90 MB.
# Exit status 0 and the last line ALL VERIFIED only if every program and every control gives its expected last line and the checksums agree.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; ST=0; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
[ "$("$PY" -I -B -c 'import sys, mpmath, flint, numpy, scipy; print("ready" if sys.version_info >= (3, 9) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.9 or newer with mpmath, python-flint, numpy and scipy does not start: $PY"; echo FAILED; exit 1; }
OUT="$(mktemp -d "${TMPDIR:-/tmp}/orderfield.XXXXXX")" || exit 1
run() { n="$1"; want="$2"; shift 2; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; s=$?
  if [ $s -eq 0 ] && [ "$(tail -1 "$OUT/$n.log")" = "$want" ] && ! grep -q 'BAD\|WRONG\|Traceback' "$OUT/$n.log" "$OUT/$n.err"; then echo "$n: $want"; else echo "$n: FAILED (status $s)"; ST=1; fi
  if cmp -s "$OUT/$n.log" "programs/logs/$n.log"; then echo "    same output as programs/logs/$n.log"; else echo "    output differs from programs/logs/$n.log (rounding may do this): compare the two files"; fi; }
echo "part of the proof (Proposition 6.2):"
run constants_1 "RESULT PASS" programs/constants_1.py
run constants_1_control "RESULT CONTROLS REFUSED" programs/constants_1.py control
run constants_2 "RESULT PASS" programs/constants_2.py
run constants_2_control "RESULT CONTROLS REFUSED" programs/constants_2.py control
echo "exact check of the algebra of Section 9:"
run second_orbital "RESULT PASS" programs/second_orbital.py
run second_orbital_control "RESULT CONTROLS REFUTED" programs/second_orbital.py control
echo "tests in floating point and an estimate, no part of the proof:"
run tests_1 "RESULT PASS" programs/tests_1.py
run tests_1_control "RESULT CONTROLS REFUTED" programs/tests_1.py control
run tests_2 "RESULT PASS" programs/tests_2.py
run tests_2_control "RESULT CONTROLS REFUTED" programs/tests_2.py control
run size_estimate "RESULT DONE" programs/size_estimate.py
if [ -f SHA256SUMS ]; then if shasum -a 256 -c SHA256SUMS > "$OUT/sums.log" 2>&1 || sha256sum -c SHA256SUMS > "$OUT/sums.log" 2>&1; then echo "checksums: agree"; else echo "checksums: DIFFERENT, see $OUT/sums.log"; ST=1; fi; else echo "checksums: no SHA256SUMS"; ST=1; fi
echo "logs: $OUT"
if [ $ST -eq 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; fi
exit $ST
