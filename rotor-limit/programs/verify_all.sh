#!/bin/sh
# usage: sh verify_all.sh [PYTHON]       default python3; needs numpy.  About one minute, one thread, at most 200 MB.
#        sh verify_all.sh [PYTHON] logs  only checks the last lines of the reference logs, seconds
# Exit status 0 and the last line ALL VERIFIED only if every program and every control gave its expected last line.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; ST=0
last() { if [ "$(tail -1 "$1")" = "$2" ] && ! grep -q 'BAD\|Traceback' "$1"; then echo "$1: $2"; else echo "$1: FAILED"; ST=1; fi; }
if [ "$2" = logs ]; then
  for n in small_islands large_islands; do last logs/$n.log "RESULT PASS"; last logs/${n}_control.log "RESULT CONTROLS REFUTED"; done
  if [ $ST -eq 0 ]; then echo "LOGS COMPLETE"; else echo FAILED; fi; exit $ST; fi
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
[ "$("$PY" -I -B -c 'import sys, numpy; print("ready" if sys.version_info >= (3, 9) else "old")' 2>/dev/null)" = ready ] || { echo "Python 3.9 or newer with numpy does not start: $PY"; echo FAILED; exit 1; }
OUT="$(mktemp -d "${TMPDIR:-/tmp}/islands.XXXXXX")" || exit 1
run() { n="$1"; want="$2"; shift 2; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; s=$?
  if [ $s -eq 0 ] && [ "$(tail -1 "$OUT/$n.log")" = "$want" ] && ! grep -q 'BAD\|Traceback' "$OUT/$n.log" "$OUT/$n.err"; then echo "$n: $want"; else echo "$n: FAILED (status $s)"; ST=1; fi
  if cmp -s "$OUT/$n.log" "logs/$n.log"; then echo "    same output as logs/$n.log"; else echo "    output differs from logs/$n.log (rounding may do this): compare the two files"; fi; }
for n in small_islands large_islands; do run $n "RESULT PASS" $n.py; run ${n}_control "RESULT CONTROLS REFUTED" $n.py control; done
echo "logs: $OUT"
if [ $ST -eq 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; fi
exit $ST
