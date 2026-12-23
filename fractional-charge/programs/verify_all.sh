#!/bin/sh
# usage: sh verify_all.sh [python] [part]
# parts: sampling wave ed compare large free hole controls      (default: all)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; W="${2:-all}"; OUT="$(mktemp -d)" || exit 1; BAD=0; RUN=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
want() { [ "$W" = all ] || [ "$W" = "$1" ]; }
check() { # name, expected last line, command...
  n="$1"; e="$2"; shift 2; RUN=1; "$@" > "$OUT/$n.log" 2>&1
  if [ "$(tail -1 "$OUT/$n.log")" = "$e" ]; then echo "$n: $e"; else echo "$n: FAIL, last line: $(tail -1 "$OUT/$n.log")"; BAD=1; fi
  cmp -s "$OUT/$n.log" "reference/$n.log" || echo "  note: some printed digits of $n differ from reference/$n.log"; }
P="$PY -I -B"
want sampling && check sampling 'RESULT sampling OK' $P sampling.py 1/6 1/4 1/3 2/5 3/7
want wave && { check wave_3x4 'RESULT hall_wave OK' $P hall_wave.py 3 4 2; check wave_4x4 'RESULT hall_wave OK' $P hall_wave.py 4 4 2
  check wave_4x6 'RESULT hall_wave OK' $P hall_wave.py 4 6 3; check wave_6x6 'RESULT hall_wave OK' $P hall_wave.py 6 6 3 thread
  check wave_4x5 'RESULT hall_wave OK' $P hall_wave.py 4 5 4 thread; }
want ed && { check ed_3x4 'RESULT hall_ed OK' $P hall_ed.py 3 4 2; check ed_4x4 'RESULT hall_ed OK' $P hall_ed.py 4 4 2; check ed_3x6 'RESULT hall_ed OK' $P hall_ed.py 3 6 3; }
want compare && for s in '3 4 2' '3 6 3'; do RUN=1
  $P hall_wave.py $s | grep '^at twist' > "$OUT/a"; $P hall_ed.py $s | grep '^at twist' > "$OUT/b"
  if [ -s "$OUT/a" ] && cmp -s "$OUT/a" "$OUT/b"; then echo "compare $s: the two programs print the same eigenvalues"; else echo "compare $s: FAIL"; BAD=1; fi; done
want large && { check wave_5x6 'RESULT hall_wave OK' $P hall_wave.py 5 6 5 thread; check wave_5x5 'RESULT hall_wave OK' $P hall_wave.py 5 5 5 thread; }
want free && { for l in 6 8 10; do check free_hall_$l 'RESULT flux_free OK' $P flux_free.py hall 36 $l; done; check free_atom 'RESULT flux_free OK' $P flux_free.py atom 24 8; }
want hole && { ${CC:-cc} -O2 -o "$OUT/hole" hole.c -lm || { echo 'hole: no C compiler'; BAD=1; }
  check hole_15 'RESULT hole OK' "$OUT/hole" 15 15 37 1 7.5 7.5 400000 3; check hole_10 'RESULT hole OK' "$OUT/hole" 10 10 12 1 5 5 1000000 5
  check hole_none 'RESULT hole OK' "$OUT/hole" 12 12 24 0 0 0 400000 4; }
want controls && { check controls 'RESULT controls OK' $P controls.py; check control_hopping 'RESULT hall_ed NOT THE MODEL' $P hall_ed.py 3 4 2 0.85; }
[ "$RUN" = 1 ] || { echo "unknown part $W"; BAD=1; }
[ "$BAD" = 0 ] && echo "RESULT verify_all PASS ($W), output in $OUT" || { echo "RESULT verify_all FAIL ($W), output in $OUT"; exit 1; }
