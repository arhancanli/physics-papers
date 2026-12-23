#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]      default: python3, all parts.  Every part is independent, uses one thread and less than 500 MB.  Needs a C++17 compiler (CXX).
#   densities up to 1/2:   A1 A2 A3 (1 min each)  B (10 s)  controls (2 min)  exact (3 min)
#   higher densities:      C (10 s)  D3a D3b D3c (2 to 4 min each)  D2 (1 min)  cover (1 s)  higher-controls (1 min)  insulator (2 min)  exact-higher (5 min)
#                          cover, higher-controls and insulator use the results of the D parts in the folder WORK (default: a folder in OUT)
#   close to one particle per site (version 2):  E (1 min)  F1 F2 (2 to 4 min each)  states2 (10 s)  dimers (2 s)  cover2 (1 s)  controls2 (1 min)  insulator2 (4 min)  exact2 (1 min); cover2 and controls2 use the results of F1 and F2 in WORK
#   states (1 min):         the energies of the trial states
#   paper (1 s): the reference logs against the paper
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- A1 A2 A3 B controls exact states C D3a D3b D3c D2 cover higher-controls insulator exact-higher E F1 F2 states2 dimers cover2 controls2 insulator2 exact2 paper
OUT="${OUT:-${TMPDIR:-/tmp}/bose-hubbard-$$}"; mkdir -p "$OUT" || exit 1; BAD=0
export WORK="${WORK:-$OUT/work}"; mkdir -p "$WORK"
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
run() { n="$1"; shift; "$PY" -I -B "$@" > "$OUT/$n.log" 2> "$OUT/$n.err"; tail -1 "$OUT/$n.log"; tail -1 "$OUT/$n.log" | grep -q '^RESULT .*OK$' || { BAD=1; tail -3 "$OUT/$n.err"; }; }
for part in "$@"; do case $part in
  A1)         run A1 cert_a.py energy cover boxes --part 1/3;;
  A2)         run A2 cert_a.py boxes --part 2/3;;
  A3)         run A3 cert_a.py boxes --part 3/3;;
  B)          run B cert_b.py;;
  controls)   run controls controls.py;;
  exact)      run exact exact_tests.py;;
  states)     run states trial_states.py;;
  C|D3a|D3b|D3c|D2|cover|insulator) run "H-$part" higher.py "$part";;
  higher-controls) run H-controls higher.py controls;;
  exact-higher) run exact-higher exact_tests_higher.py;;
  E|F1|F2)    run "N-$part" corner.py "$part";;
  states2|cover2|controls2|insulator2) run "N-${part%2}" corner.py "${part%2}";;
  dimers)     run N-dimers dimer_states.py;;
  exact2)     run N-exact exact_tests_corner.py;;
  paper)      run paper check_paper.py ../logs;;
  *) echo "unknown part $part"; BAD=1;;
esac; done
echo "logs: $OUT"
if [ "$BAD" = 0 ]; then echo "RESULT verify_all PASS"; else echo "RESULT verify_all FAIL"; exit 1; fi
