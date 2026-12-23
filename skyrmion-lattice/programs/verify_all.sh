#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.  Every part uses one thread and less than 500 MB.
#   lower (15 s)  trial-a1 trial-a2 trial-a3 trial-a4 trial-a5 (1 to 2 min each)  trial-b (2 min)  disc (5 s)
#   tables  controls (1 min): need the results of all parts before; if the folder OUT does not hold them, the reference results in ../logs/results are used
#   illustration (floating point, 5 s)  paper (reference logs against the text)
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- lower trial-a1 trial-a2 trial-a3 trial-a4 trial-a5 trial-b disc tables controls illustration paper
OUT="${OUT:-${TMPDIR:-/tmp}/skyrmion-lattice-$$}"; mkdir -p "$OUT/results" || exit 1; BAD=0; R="$OUT/results"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
run() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; tail -1 "$OUT/$n.log"; tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { echo "part $n FAILED"; BAD=1; tail -3 "$OUT/$n.err"; }; }
fill() { for f in ../logs/results/*.json; do [ -f "$f" ] || continue; g="$R/$(basename "$f")"; [ -f "$g" ] || { [ "$(basename "$f")" = tables.json ] || { cp "$f" "$g"; echo "using the reference result $(basename "$f")"; }; }; done; }
for part in "$@"; do case $part in
  lower)        run lower_a lower_a.py "$R/lower_a.json"; run lower_b lower_b.py "$R/lower_b.json"; run lower_c lower_c.py;;
  trial-a1)     run trial-a1 trial_a.py "$R" 0.3 0.35 0.4 0.5 0.55 0.6 0.65;;
  trial-a2)     run trial-a2 trial_a.py "$R" 0.23 0.24;;
  trial-a3)     run trial-a3 trial_a.py "$R" 0.7;;
  trial-a4)     run trial-a4 trial_a.py "$R" 0.74;;
  trial-a5)     run trial-a5 trial_a.py "$R" 0.77;;
  trial-b)      run trial-b trial_b.py "$R" 0.23 0.24 0.3 0.35 0.4 0.5 0.55 0.6 0.65 0.7 0.74 0.77;;
  disc)         run disc_a disc_a.py "$R"; run disc_b disc_b.py "$R";;
  tables)       fill; run tables tables.py "$R";;
  controls)     fill; [ -f "$R/tables.json" ] || run tables tables.py "$R"; run controls controls.py "$R";;
  illustration) run illustration check_theorem_a.py;;
  paper)        run paper check_paper.py ../logs ../skyrmion-lattice.tex;;
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
