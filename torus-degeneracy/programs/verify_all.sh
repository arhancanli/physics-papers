#!/bin/sh
# usage: sh verify_all.sh [python] [part]
# parts: constants band two three chern wrong counts pair theta sampled lens pullback
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; W="${2:-all}"; OUT="$(mktemp -d)" || exit 1; BAD=0; RUN=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
want() { [ "$W" = all ] || [ "$W" = "$1" ]; }
exact() { # name, command...
  n="$1"; shift; RUN=1; "$PY" -I -B "$@" > "$OUT/$n.log" 2>&1; tail -1 "$OUT/$n.log"
  cmp -s "$OUT/$n.log" "reference/$n.log" && grep -q '^RESULT .*OK' "$OUT/$n.log" || { echo "  $n: FAIL (differs from reference/$n.log)"; BAD=1; }; }
float() {
  n="$1"; shift; RUN=1; "$PY" -I -B "$@" > "$OUT/$n.log" 2>&1; tail -1 "$OUT/$n.log"
  tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { echo "  $n: FAIL"; BAD=1; }
  cmp -s "$OUT/$n.log" "reference/$n.log" || echo "  $n: note: some printed digits differ from reference/$n.log"; }
want constants && { exact constants_a constants_a.py table.txt; exact constants_b constants_b.py table.txt; exact controls controls.py table.txt; }
for p in band two three chern wrong; do want $p && float a_$p illustrate_a.py $p; done
for p in counts pair theta sampled lens pullback; do want $p && float b_$p illustrate_b.py $p; done
[ "$RUN" = 1 ] || { echo "unknown part $W"; BAD=1; }
[ "$BAD" = 0 ] && echo "RESULT verify_all PASS ($W), output in $OUT" || { echo "RESULT verify_all FAIL ($W), output in $OUT"; exit 1; }
