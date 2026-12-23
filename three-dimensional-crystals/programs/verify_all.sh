#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts but the last two.  Every part uses one thread and less than 600 MB. Times for one free processor.
#   cells (10 s: all 36 crystals)  second (20 s: programs D, E, F, certificates of the second kind)  controls (45 s)  layers (1 min)
#   planar-c (1 min)  planar-b (3 min)  planar-a1 planar-a2 planar-a3 planar-a4 planar-a5 (1 to 3 min each)
#   illustration (floating point, 6 min)  paper (2 s: reference logs, tables and numbers of the paper)
#   not in the default list: mixtures (floating point, 2 min)  bound (10 s, needs cvxpy)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- cells second controls layers planar-c planar-b planar-a1 planar-a2 planar-a3 planar-a4 planar-a5 illustration paper
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
if [ "$("$PY" -I -B -c 'import numpy, scipy, flint; print("ready")' 2>&1 | tail -1)" != ready ]; then echo "$PY does not start, or numpy, scipy or python-flint is missing"; echo "RESULT verify_all FAIL"; exit 1; fi
OUT="${OUT:-${TMPDIR:-/tmp}/three-dimensional-crystals-$$}"; mkdir -p "$OUT" || exit 1; BAD=0; DONE=0
run() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; s=$?; tail -1 "$OUT/$n.log"; if [ $s = 0 ] && tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$'; then DONE=$((DONE+1)); else echo "part $n FAILED (exit status $s)"; BAD=1; tail -3 "$OUT/$n.err"; fi; }
same() { for x in "$2" "$3" "$4"; do grep '^crystal' "$OUT/cells-$x.log" > "$OUT/moments-$x.txt"; done; if [ "$(wc -l < "$OUT/moments-$2.txt")" -eq "$1" ] && cmp -s "$OUT/moments-$2.txt" "$OUT/moments-$3.txt" && cmp -s "$OUT/moments-$2.txt" "$OUT/moments-$4.txt"; then echo "$1 crystals: the energies of programs $2, $3, $4 are equal rational numbers"; else echo "energies DIFFER ($2, $3, $4)"; BAD=1; fi; }
for part in "$@"; do case $part in
  cells)        for x in a b c d e f; do run cells-$x program_$x.py cells; done; same 20 a b c; same 16 d e f;;
  second)       for x in d e f; do run second-$x program_$x.py certificates; done;;
  controls)     run controls controls.py; run controls_gyroid controls_gyroid.py;;
  layers)       for x in a b c; do run layers-$x program_$x.py certificates layers; done;;
  planar-c)     run planar-c program_c.py certificates planar;;
  planar-b)     run planar-b program_b.py certificates planar;;
  planar-a1)    run planar-a1 program_a.py certificates planar 3/5;;
  planar-a2)    run planar-a2 program_a.py certificates planar 1;;
  planar-a3)    run planar-a3 program_a.py certificates planar 2;;
  planar-a4)    run planar-a4 program_a.py certificates planar 4;;
  planar-a5)    run planar-a5 program_a.py certificates planar 10;;
  illustration) for x in networks figure_data figure_data_gyroid mixtures_gyroid three_dimensional search_planar search_planar_gyroid; do run $x $x.py; done;;
  mixtures)     run mixtures mixtures.py;;
  bound)        run bound_planar search_certificates.py bound planar 4 -2.2 1/30 5;;
  paper)        run check_paper check_paper.py ../logs ../three-dimensional-crystals.tex;;
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ] && [ "$DONE" -gt 0 ]; then echo "RESULT verify_all PASS ($DONE runs)"; else echo "RESULT verify_all FAIL"; exit 1; fi
