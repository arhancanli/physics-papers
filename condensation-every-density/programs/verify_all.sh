#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.  Every part is independent, uses one thread and less than 500 MB.
#   A (1 min)  A-controls (1 min)  A-all (1 min)  B (1 min)  B-controls  B-all (1 min, needs a C++17 compiler)  exact (1 min)  exact2 (10 s)  paper
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- A A-controls A-all B B-controls B-all exact exact2 paper
OUT="${OUT:-${TMPDIR:-/tmp}/xy-field-$$}"; mkdir -p "$OUT" || exit 1; BAD=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
run() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; tail -1 "$OUT/$n.log"; tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { BAD=1; tail -3 "$OUT/$n.err"; }; }
for part in "$@"; do case $part in
  A)          run A cert_a.py algebra star boxes;;
  A-controls) run A-controls cert_a.py controls;;
  A-all)      run A-all cert_a_all.py;;
  B)          run B cert_b.py star boxes large-spin;;
  B-controls) run B-controls cert_b.py controls;;
  B-all)      run B-all cert_b_all.py;;
  exact)      run exact exact_tests.py;;
  exact2)     run exact2 exact_tests_v2.py;;
  paper)      run paper check_paper.py ../logs;;           # the reference logs against the numbers printed in the paper
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
