#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.  Every part is independent, uses one thread and less than 700 MB.
#   A-plane A-space (program A)   B-plane B-space (program B)   controls   raw   exact   reach   paper      each at most about two minutes of computing time
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- A-plane A-space B-plane B-space controls raw exact reach paper
OUT="${OUT:-${TMPDIR:-/tmp}/dipolar-xy-$$}"; mkdir -p "$OUT" || exit 1; BAD=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
run() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; tail -1 "$OUT/$n.log"; tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { BAD=1; tail -3 "$OUT/$n.err"; }; }
for part in "$@"; do case $part in
  A-plane)  run A-plane cert_a.py sq tri;;
  A-space)  run A-space cert_a.py fcc bcc;;
  B-plane)  run B-plane cert_b.py sq tri;;
  B-space)  run B-space cert_b.py fcc bcc;;
  controls) run controls controls.py;;
  raw)      run raw raw_checks.py;;
  exact)    run exact exact_tests.py;;
  reach)    run reach reach.py;;
  paper)    run paper check_paper.py ../logs;;           # the reference logs against the numbers printed in the paper
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
