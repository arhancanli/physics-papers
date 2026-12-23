#!/bin/sh
# usage: sh verify_all.sh [python] [large]     every part is a separate short process, one thread
# a part that is ended from outside (signal 9, exit code 137) is repeated, at most twice
PY=${1:-python3}; cd "$(dirname "$0")" || exit 1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
T=$(mktemp -d) || exit 1; bad=0
run() { # name of the log, expected exit code, program and options
  log=$1; want=$2; shift 2
  for try in 1 2 3; do
    "$PY" "$@" > "$T/$log" 2>&1; got=$?
    [ "$got" = 137 ] || break
    echo "repeat   $log (ended from outside)"; sleep 5
  done
  if [ "$got" = "$want" ] && grep -q "^RESULT part" "$T/$log" && "$PY" compare_logs.py "$T/$log" "logs/$log" > /dev/null; then echo "ok       $log (exit $got as expected)"
  else echo "PROBLEM  $log (exit $got, expected $want)"; bad=$((bad+1)); fi
}
for p in 1_constants 4_compare 5_onsite 6_field 7_polarised 8_certified 9_inhomogeneous; do
  n=${p%%_*}; run "part$n.log" 0 "part$p.py"; run "part${n}_control.log" 1 "part$p.py" --control
done
if [ "$2" = large ]; then for z in 4x2 3x3; do for J in 1e-5 0.05 0.2; do [ -f "logs/part4_${z}_J$J.log" ] && run "part4_${z}_J$J.log" 0 part4_compare.py --size=$z --J=$J; done; done; fi
rm -rf "$T"
if [ $bad = 0 ]; then echo "VERIFY RESULT: all parts passed and all controls were refused"; else echo "VERIFY RESULT: $bad problems"; exit 1; fi
