#!/bin/sh
# Runs the programs of Tables 1 and 2 and of Appendix C, one process at a time.  The logs go to OUTDIR.
# usage: sh verify.sh OUTDIR [PART ...]        interpreter: $PYTHON, default python3
# parts: integrals one row1 ... row10 control1 ... control5 tables compare.  Without a part: all, in this order, about 50 minutes.
# "rowN" is line N of Table 1.  "one" is Table 2 with its controls.  "tables" and "compare" need the logs of all other parts.
here=$(cd "$(dirname "$0")" && pwd); out=${1:?usage: sh verify.sh OUTDIR [PART ...]}; shift; py=${PYTHON:-python3}; mkdir -p "$out"
export OPENBLAS_NUM_THREADS="${THREADS:-4}" OMP_NUM_THREADS="${THREADS:-4}" VECLIB_MAXIMUM_THREADS="${THREADS:-4}"
run() { log=$1; prog=$2; shift 2; "$py" -I "$here/$prog.py" "$@" > "$out/$log.log" 2>&1; echo "$log: $(tail -1 "$out/$log.log")"; }
two() { name=$1; shift; run "${name}_a" two_plaquettes_a "$@"; run "${name}_b" two_plaquettes_b "$@"; }
one() { name=$1; shift; run "${name}_a" one_plaquette_a "$@"; run "${name}_b" one_plaquette_b "$@"; }
part() { case $1 in
  integrals) for d in d3 d2; do for p in a b; do run "integral_${d}_$p" "integral_${d}_$p"; done; done ;;
  one) one one1 1 2; one one2 1 1; one one3 3 2; one one4 2 1; one one5 5 2; one one6 3 1; one one7 7 2; one one8 4 1; one one9 9 2
       echo "controls: the next six lines must end with REFUSED"; one control_one_U5 5 1; one control_one_noflux 2 1 noflux; one control_one_equal 2 1 equal ;;
  row1) two row1 1 2 512 ;;  row2) two row2 1 1 128 ;;  row3) two row3 3 2 64 ;;   row4) two row4 2 1 32 ;;  row5) two row5 2 1 64 ;;
  row6) two row6 5 2 64 ;;   row7) two row7 3 1 64 ;;   row8) two row8 7 2 64 ;;   row9) two row9 4 1 128 ;; row10) two row10 9 2 1024 ;;
  control1) echo "control: must end with REFUSED"; two control_U5 5 1 64 ;;
  control2) echo "control: must end with REFUSED"; two control_noflux 2 1 32 noflux ;;
  control3) echo "control: must end with REFUSED"; two control_badgap6 2 1 32 badgap6 ;;
  control4) echo "control: must end with REFUSED"; two control_badgap7 2 1 32 badgap7 ;;
  control5) echo "control: must end with REFUSED"; two control_badgap8 2 1 32 badgap8 ;;
  tables) "$py" -I "$here/tables.py" "$out" > "$out/tables.log" 2>&1; cat "$out/tables.log" ;;
  compare) "$py" -I "$here/compare_logs.py" "$here/reference_logs" "$out" ;;
  *) echo "unknown part $1"; exit 2 ;;
  esac; }
[ $# -gt 0 ] || set -- integrals one row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 control1 control2 control3 control4 control5 tables compare
for p in "$@"; do part "$p"; done
