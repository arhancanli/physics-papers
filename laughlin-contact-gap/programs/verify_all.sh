#!/bin/sh
# usage: sh verify_all.sh [python] [group or part]     groups: proof controls tests illustration; parts: see README.md
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; W="${2:-all}"; OUT="${TMPDIR:-/tmp}/v0-gap-$$"; mkdir -p "$OUT" || exit 1; BAD=0; RUN=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
want() { [ "$W" = all ] || [ "$W" = "$1" ] || [ "$W" = "$2" ]; }     # group, part
exact() { # group, part, command...
  want "$1" "$2" || return 0; n="$2"; shift 2; RUN=$((RUN+1))
  if "$PY" -I -B "$@" > "$OUT/$n.log" 2>&1; then :; else echo "  $n: FAIL (return code)"; BAD=1; fi
  echo "$n: $(tail -1 "$OUT/$n.log")"
  cmp -s "$OUT/$n.log" "reference/$n.log" || { echo "  $n: FAIL (differs from reference/$n.log)"; BAD=1; }; }
float() {
  want "$1" "$2" || return 0; n="$2"; shift 2; RUN=$((RUN+1))
  "$PY" -I -B "$@" > "$OUT/$n.log" 2>&1; echo "$n: $(tail -1 "$OUT/$n.log")"
  tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { echo "  $n: FAIL"; BAD=1; }
  cmp -s "$OUT/$n.log" "reference/$n.log" || echo "  $n: note: some printed digits differ from reference/$n.log"; }
for p in a b c; do for c in torus plane; do exact proof ${p}_$c verify_$p.py ../certificate/$c.json; done; done
exact controls controls_a controls.py A
exact controls controls_b controls.py B
exact controls controls_c controls.py C
for p in three four period9; do float tests torus_$p check_torus.py $p; done
float tests plane check_plane.py
for p in large small plane; do float illustration ed_$p illustrate_ed.py $p; done
rm -rf "$OUT"
[ "$RUN" -gt 0 ] || { echo "unknown part $W"; BAD=1; }
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS ($W, $RUN parts)"; else echo "RESULT verify_all FAIL ($W)"; exit 1; fi
