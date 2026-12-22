#!/bin/sh
# Runs all programs, tests and controls, several at a time, writes the output to out/ and compares it with logs/.
# usage: sh verify_all.sh [python] [number of processes at a time, default 4]
# Exit status 0 only if every program succeeds and every control is refused.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; JOBS="${2:-4}"; export PY OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
rm -rf out; mkdir -p out
cat <<'LIST' | xargs -P "$JOBS" -L 1 sh -c '"$PY" "$1.py" $2 > "out/$0.log" 2>&1; echo $? > "out/$0.exit"'
condensate_integer condensate_integer
condensate_ball condensate_ball
control_condensate_integer condensate_integer control
control_condensate_ball condensate_ball control
stiffness_response tests/stiffness_response
control_stiffness_response tests/stiffness_response control
stiffness_differences tests/stiffness_differences
control_stiffness_differences tests/stiffness_differences control
two_copies tests/two_copies
mixed_form tests/mixed_form
control_mixed_form tests/mixed_form control
finite_twist tests/finite_twist
control_finite_twist tests/finite_twist control
infrared_twist tests/infrared_twist
control_infrared_twist tests/infrared_twist control
energies_twist tests/energies_twist
control_energies_twist tests/energies_twist control
exchange tests/exchange
control_exchange tests/exchange control
finite_size tests/finite_size
LIST
bad=0; seen=0
for f in out/*.exit; do
  n=$(basename "$f" .exit); r=$(cat "$f"); seen=$((seen+1))
  case $n in
    control_*) if [ "$r" != 0 ] && grep -q '^REFUSED' "out/$n.log"; then m="control refused"; else m="CONTROL NOT REFUSED"; bad=1; fi ;;
    *) if [ "$r" = 0 ] && grep -q '^RESULT' "out/$n.log"; then m=$(grep '^RESULT' "out/$n.log"); else m="PROGRAM FAILED"; bad=1; fi ;;
  esac
  if "$PY" compare_logs.py "out/$n.log" "logs/$n.log"; then c="agrees with logs/"; else c="DIFFERS from logs/, compare"; fi
  echo "$n: $m ($c)"
done
[ "$seen" = 20 ] || { echo "only $seen of 20 runs finished"; bad=1; }
[ "$bad" = 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $bad
