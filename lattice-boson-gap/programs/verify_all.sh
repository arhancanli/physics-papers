#!/bin/sh
# usage: sh verify_all.sh [python] [part]     parts: constants models band projected chern four lemmas full_two full_three graphene
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; W="${2:-all}"; OUT="${TMPDIR:-/tmp}/lattice-gap-$$"; mkdir -p "$OUT"; BAD=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
want() { [ "$W" = all ] || [ "$W" = "$1" ]; }
exact() { # name, command...
  n="$1"; shift; "$PY" -I "$@" > "$OUT/$n.log" 2>&1; tail -1 "$OUT/$n.log"
  cmp -s "$OUT/$n.log" "reference/$n.log" && grep -q '^RESULT .*OK' "$OUT/$n.log" || { echo "  $n: FAIL (differs from reference/$n.log)"; BAD=1; }; }
float() {
  n="$1"; shift; "$PY" -I "$@" > "$OUT/$n.log" 2>&1; tail -1 "$OUT/$n.log"
  tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { echo "  $n: FAIL"; BAD=1; }
  cmp -s "$OUT/$n.log" "reference/$n.log" || echo "  $n: note: some printed digits differ from reference/$n.log"; }
want constants && { exact constants_a constants_a.py table.txt; exact constants_b constants_b.py table.txt; exact controls controls.py table.txt; }
for p in models band projected chern four; do want $p && float fock_$p illustrate_fock.py $p; done
want lemmas && float tensor_lemmas illustrate_tensor.py lemmas
want full_two && float tensor_full_two illustrate_tensor.py full two
want full_three && float tensor_full_three illustrate_tensor.py full three
want graphene && float tensor_graphene illustrate_tensor.py graphene
[ "$(ls "$OUT" | wc -l)" -gt 0 ] || { echo "unknown part $W"; BAD=1; }
rm -rf "$OUT"
[ "$BAD" = 0 ] && echo "RESULT verify_all PASS ($W)" || { echo "RESULT verify_all FAIL ($W)"; exit 1; }
