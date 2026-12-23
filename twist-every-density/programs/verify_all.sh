#!/bin/sh
# usage: sh verify_all.sh [PYTHON]       default python3; needs numpy and a C compiler (cc).  About three minutes, one thread, about 300 MB.
# Exit status 0 and the last line ALL VERIFIED only if every program and every control gave its expected last line.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; CC="${CC:-cc}"; ST=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
[ "$("$PY" -I -B -c 'import sys, numpy; print("ready" if sys.version_info >= (3, 9) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.9 or newer with numpy does not start: $PY"; echo FAILED; exit 1; }
OUT="$(mktemp -d "${TMPDIR:-/tmp}/twist.XXXXXX")" || exit 1
run() { n="$1"; want="$2"; shift 2; "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; s=$?
  if [ $s -eq 0 ] && [ "$(tail -1 "$OUT/$n.log")" = "$want" ] && ! grep -q 'BAD\|WRONG\|Traceback' "$OUT/$n.log" "$OUT/$n.err"; then echo "$n: $want"; else echo "$n: FAILED (status $s)"; ST=1; fi
  if cmp -s "$OUT/$n.log" "logs/$n.log"; then echo "    same output as logs/$n.log"; else echo "    output differs from logs/$n.log (rounding may do this): compare the two files"; fi; }
run certificate_1 "RESULT PASS" "$PY" -I -B certificate_1.py
run certificate_1_control "RESULT CONTROLS REFUSED" "$PY" -I -B certificate_1.py control
if "$CC" -O1 -ffp-contract=off -o "$OUT/certificate_2" certificate_2.c -lm 2> "$OUT/cc.err"; then
  run certificate_2 "RESULT PASS" "$OUT/certificate_2"
  run certificate_2_control "RESULT CONTROLS REFUSED" "$OUT/certificate_2" control
else echo "certificate_2: FAILED (no C compiler, or it does not compile)"; ST=1; fi
run certificate_3 "RESULT PASS" "$PY" -I -B certificate_3.py
run tests_small "RESULT PASS" "$PY" -I -B tests_small.py
run tests_small_control "RESULT CONTROLS REFUTED" "$PY" -I -B tests_small.py control
echo "logs: $OUT"
if [ $ST -eq 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; fi
exit $ST
