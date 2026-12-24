#!/bin/sh
# usage: sh verify_all.sh [PYTHON]       default python3; needs numpy and scipy (scipy only for tests_large.py).
# About one minute, one thread, below 150 MB.
# Exit status 0 and the last line ALL VERIFIED only if every program and every control gave its expected last line.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; ST=0; T="${THREADS:-1}"
export OMP_NUM_THREADS=$T OPENBLAS_NUM_THREADS=$T VECLIB_MAXIMUM_THREADS=$T MKL_NUM_THREADS=$T
[ "$("$PY" -I -B -c 'import sys, numpy, scipy; print("ready" if sys.version_info >= (3, 9) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.9 or newer with numpy and scipy does not start: $PY"; echo FAILED; exit 1; }
OUT="$(mktemp -d "${TMPDIR:-/tmp}/smallfield.XXXXXX")" || exit 1
run() { n="$1"; want="$2"; shift 2; "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; s=$?
  if [ $s -eq 0 ] && [ "$(tail -1 "$OUT/$n.log")" = "$want" ] && ! grep -q 'BAD\|Traceback' "$OUT/$n.log" "$OUT/$n.err"; then echo "$n: $want"; else echo "$n: FAILED (status $s)"; ST=1; fi
  if cmp -s "$OUT/$n.log" "logs/$n.log"; then echo "    same output as logs/$n.log"; else echo "    output differs from logs/$n.log (rounding may do this): compare the two files"; fi; }
echo "used in Theorems 2.3 and 2.4 (not in Theorems 2.1 and 2.2):"
run certificate_1 "RESULT PASS" "$PY" -I -B certificate_1.py
run certificate_1_control "RESULT CONTROLS REFUSED" "$PY" -I -B certificate_1.py control
run certificate_2 "RESULT PASS" "$PY" -I -B certificate_2.py
run certificate_2_control "RESULT CONTROLS REFUSED" "$PY" -I -B certificate_2.py control
run table "RESULT DONE" "$PY" -I -B table.py
echo "tests, no part of the proof:"
run tests_small "RESULT PASS" "$PY" -I -B tests_small.py
run tests_small_control "RESULT CONTROLS REFUTED" "$PY" -I -B tests_small.py control
run tests_large "RESULT PASS" "$PY" -I -B tests_large.py
echo "logs: $OUT"
if [ $ST -eq 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; fi
exit $ST
