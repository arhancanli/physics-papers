#!/bin/sh
# Runs all programs, the test and the controls, several at a time, writes the output to out/ and compares it with logs/.
# usage: sh verify_all.sh [python] [number of processes at a time, default 4]
# Exit status 0 only if every program succeeds and every control is refused.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; JOBS="${2:-4}"; export PY OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
rm -rf out; mkdir -p out
cat <<'LIST' | xargs -P "$JOBS" -L 1 sh -c 'p=$1; n=$0; shift; "$PY" -I "$p.py" "$@" > "out/$n.log" 2>&1; echo $? > "out/$n.exit"'
condensate_ball_1 condensate_ball 1/4
condensate_ball_2 condensate_ball 2/4
condensate_ball_3 condensate_ball 3/4
condensate_ball_4 condensate_ball 4/4
condensate_cells condensate_cells
decay_ball decay_ball
decay_double decay_double
constants_ball constants_ball
constants_double constants_double
small_systems_1 tests/small_systems 1/3
small_systems_2 tests/small_systems 2/3
small_systems_3 tests/small_systems 3/3
control_condensate_ball condensate_ball control
control_condensate_cells condensate_cells control
control_decay_ball decay_ball control
control_decay_double decay_double control
control_constants_ball constants_ball control
control_constants_double constants_double control
control_small_systems tests/small_systems control 3/3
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
[ "$seen" = 19 ] || { echo "only $seen of 19 runs finished"; bad=1; }
[ "$bad" = 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $bad
