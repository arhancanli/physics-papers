#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.  Every part is independent, one thread, less than 600 MB.
#   identities (1 s)  points (30 s)  signs (10 s)  controls (20 s)  clouds (15 s)  compare (1 min)  region-f1 (2 min)  region-f2 (2 min)
#   region-o (15 min)  interval-1 (30 min)  interval-2 (20 min)  paper (1 s; needs the logs of all other parts, by default ../logs)
# Long parts work in pieces of SECS seconds (default 60) and resume in $OUT if they are interrupted.
# BETWEEN: a command that is run before every piece (default: none).
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- identities points signs controls clouds compare region-f1 region-f2 region-o interval-1 interval-2 paper
OUT="${OUT:-${TMPDIR:-/tmp}/black-hole-bomb-$$}"; mkdir -p "$OUT" || exit 1; BAD=0; SECS="${SECS:-60}"; BETWEEN="${BETWEEN:-:}"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
judge() { tail -1 "$OUT/$1.log"; tail -1 "$OUT/$1.log" | grep -q '^RESULT .*OK$' || { BAD=1; tail -3 "$OUT/$1.err"; }; }
run() { n="$1"; shift; eval "$BETWEEN"; "$PY" "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; judge "$n"; }
long() { n="$1"; shift; while :; do eval "$BETWEEN"; "$PY" "$@" "$OUT" "$SECS" > "$OUT/$n.log" 2> "$OUT/$n.err"; tail -1 "$OUT/$n.log" | grep -q '^PARTIAL' || break; done; judge "$n"; }
for part in "$@"; do case $part in
  identities) run identities identities.py;;
  points)     run points points.py check;;
  signs)      run signs signs.py;;
  controls)   run controls points.py controls;;
  clouds)     run clouds clouds.py;;
  compare)    run compare compare.py;;
  region-f1)  long region-f1 region_f1.py;;
  region-f2)  long region-f2 region_f2.py;;
  region-o)   long region-o region_o.py;;
  interval-1) for a in 0.7 0.9 0.95 0.99 0.997; do long "interval-1-$a" interval_1.py $a; done;;
  interval-2) for a in 0.7 0.9 0.95 0.99 0.997; do long "interval-2-$a" interval_2.py $a; done;;
  paper)      run paper check_paper.py "${LOGS:-../logs}";;          # numbers printed in the paper against the logs
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
