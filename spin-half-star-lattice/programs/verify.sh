#!/bin/sh
# sh verify.sh PYTHON logs : reads the reference logs and compares them with the paper (seconds)
# sh verify.sh PYTHON      : runs again everything except the 19 triangles of the star lattice (about five minutes, below 100 MB)
# sh verify.sh PYTHON star : in addition the certificates for the 19 triangles with both programs (about 25 minutes on one thread, 760 MB)
# Needs a C++ compiler, LAPACK and BLAS, and numpy and scipy for Python.
PY="${1:-python3}"; MODE="$2"; HERE=$(cd "$(dirname "$0")" && pwd); TEX="$HERE/../spin-half-star-lattice.tex"; bad=0
step(){ echo "== $1"; shift; "$@" || { bad=1; echo "STEP FAILED"; }; }
step "logs" "$PY" -I -B "$HERE/check_logs.py" "$HERE/logs" all
step "logs, control: a changed line must be found" "$PY" -I -B "$HERE/check_logs.py" "$HERE/logs" all control
step "paper against logs" "$PY" -I -B "$HERE/check_paper.py" "$TEX" "$HERE/logs"
step "paper, control: a changed number must be found" "$PY" -I -B "$HERE/check_paper.py" "$TEX" "$HERE/logs" control
if [ "$MODE" != logs ]; then
  O=$(mktemp -d); echo "working folder $O"; CXX="${CXX:-c++}"; if [ "$(uname)" = Darwin ]; then LA="-framework Accelerate"; else LA="-llapack -lblas"; fi
  for p in blocks_one walk_two norm_two; do $CXX -O3 -std=c++17 "$HERE/$p.cpp" -o "$O/$p" $LA 2>/dev/null || { echo "cannot compile $p"; exit 1; }; done
  step "geometry, program one" sh -c '"$1" -I -B "$2/geometry_one.py" > "$3/geometry_one.log"' x "$PY" "$HERE" "$O"
  step "geometry, program two" sh -c '"$1" -I -B "$2/geometry_two.py" > "$3/geometry_two.log"' x "$PY" "$HERE" "$O"
  step "explicit spins" sh -c '"$1" -I -B "$2/explicit_spins.py" "$3/walk_two" "$3/work.bin" > "$3/explicit_spins.log"' x "$PY" "$HERE" "$O"
  step "norm bound, program one" sh -c '"$1" -I -B "$2/norm_one.py" 4,0 2,1 1,2 > "$3/norm_one.log"' x "$PY" "$HERE" "$O"
  step "norm bound, program two" sh -c '"$1/norm_two" 4 0 2 1 1 2 > "$1/norm_two.log"' x "$O"
  step "patches of 13 triangles, both programs" sh "$HERE/run_small.sh" "$O/blocks_one" "$O/walk_two" "$O"
  small(){ r=0; for a in "8409 7941" "8410 7942"; do set -- $a; "$O/walk_two" 13 2 0 n - cert $1 $2 8192 | grep -q FAIL || r=1; n=0; for p in 0 2 4 6 8; do "$O/blocks_one" 13 2 0 n - $p cert $1 $2 8192 | grep -q FAIL && n=1; done; [ $n = 1 ] || r=1; done
    "$O/walk_two" 13 2 0 n - cert 8410 7941 8192 | grep -q FAIL && r=1; for p in 0 2 4 6 8; do "$O/blocks_one" 13 2 0 n - $p cert 8410 7941 8192 | grep -q FAIL && r=1; done; return $r; }
  step "control: intervals that are too small must be refused, the next larger ones accepted" small
  if [ "$MODE" = star ]; then step "19 triangles, both programs" sh "$HERE/run_star.sh" "$O/blocks_one" "$O/walk_two" "$O"; step "new logs" "$PY" -I -B "$HERE/check_logs.py" "$O" all; else step "new logs" "$PY" -I -B "$HERE/check_logs.py" "$O" small; fi
fi
if [ $bad = 0 ]; then echo "ALL CHECKS OK"; else echo "NOT OK"; exit 1; fi
