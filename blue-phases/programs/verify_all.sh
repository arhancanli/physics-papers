#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.  Every part is independent, uses one thread and less than 500 MB.
#   stars line constants controls (seconds)   fields (1 min)   region (2 min)   paper (1 s: reference logs, tables and numbers of the paper)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- stars line constants controls fields region paper
OUT="${OUT:-${TMPDIR:-/tmp}/blue-phases-$$}"; mkdir -p "$OUT" || exit 1; BAD=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
run() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; tail -1 "$OUT/$n.log"; tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { BAD=1; tail -3 "$OUT/$n.err"; }; }
for part in "$@"; do case $part in
  stars|line|constants|controls|region) run a-$part program_a.py $part; run b-$part program_b.py $part;;
  fields) run a-fields program_a.py fields; run b-fields program_b.py fields
          grep '^field' "$OUT/a-fields.log" > "$OUT/a.txt"; grep '^field' "$OUT/b-fields.log" > "$OUT/b.txt"
          if [ -s "$OUT/a.txt" ] && cmp -s "$OUT/a.txt" "$OUT/b.txt"; then echo "all moments of programs A and B are equal"; else echo "moments DIFFER"; BAD=1; fi;;
  paper)  run paper check_paper.py ../logs;;
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
