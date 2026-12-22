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
insulator_ball insulator_ball
insulator_decimal insulator_decimal
control_insulator_ball insulator_ball control
control_insulator_decimal insulator_decimal control
random_paths tests/random_paths
control_random_paths tests/random_paths control
small_tori tests/small_tori
control_small_tori tests/small_tori control
LIST
bad=0; seen=0
for f in out/*.exit; do
  n=$(basename "$f" .exit); r=$(cat "$f"); seen=$((seen+1))
  case $n in
    control_*) if [ "$r" != 0 ] && grep -q '^REFUSED' "out/$n.log"; then m="control refused"; else m="CONTROL NOT REFUSED"; bad=1; fi ;;
    *) if [ "$r" = 0 ] && grep -q '^RESULT' "out/$n.log"; then m=$(grep '^RESULT' "out/$n.log"); else m="PROGRAM FAILED"; bad=1; fi ;;
  esac
  if cmp -s "out/$n.log" "logs/$n.log"; then c="same output as logs/"; else c="output differs from logs/, compare"; fi
  echo "$n: $m ($c)"
done
[ "$seen" = 12 ] || { echo "only $seen of 12 runs finished"; bad=1; }
[ "$bad" = 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $bad
