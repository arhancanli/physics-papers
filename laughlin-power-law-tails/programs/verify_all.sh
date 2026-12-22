#!/bin/sh
# usage: sh verify_all.sh [python]      one to two minutes, one thread, below 0.5 GB of memory
# Runs the five programs and their controls, compares the output with the logs in logs/, and compares parts 2 and 3 with each other.
PY=${1:-python3}
cd "$(dirname "$0")" || exit 2
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
OUT=$(mktemp -d); bad=0; differ=0
run() { # name, expected exit code, command
  name=$1; want=$2; shift 2
  "$PY" -I "$@" > "$OUT/$name.log" 2>&1; got=$?
  if [ "$got" -eq "$want" ]; then word=ok; else word=FAILED; bad=$((bad+1)); fi
  if cmp -s "$OUT/$name.log" "logs/$name.log"; then same="log identical"; else same="log differs from the reference"; differ=$((differ+1)); fi
  echo "$word  $name (exit code $got, expected $want; $same)"
}
run part1 0 part1_exact.py
run part1_control 1 part1_exact.py --control
run part2 0 part2_pairs.py 4 5 6 7
for n in 4 5 6; do run part3_N$n 0 part3_densities.py $n; done
run part3_control 1 part3_densities.py 5 --control
run part4 0 part4_kernels.py
run part4_control 1 part4_kernels.py --control
for n in 4 5 6; do run part5_N$n 0 part5_dressing.py $n; done
run part5_control 1 part5_dressing.py 5 --control
for n in 4 5 6; do
  a=$(grep "^N=$n .*gap for s" "$OUT/part2.log" | sed 's/.*3\/4, 1: //'); b=$(grep "^gap for s" "$OUT/part3_N$n.log" | sed 's/.*3\/4, 1: //')
  if [ -n "$a" ] && [ "$a" = "$b" ]; then echo "ok  parts 2 and 3 agree for N=$n: $a"; else echo "FAILED  parts 2 and 3 differ for N=$n: $a | $b"; bad=$((bad+1)); fi
done
rm -r "$OUT"
[ "$differ" -eq 0 ] || echo "note: $differ log(s) differ from the reference; on another machine the last printed digit of a floating-point number may change"
if [ "$bad" -eq 0 ]; then echo "VERIFY RESULT: all parts passed and all four controls were refused"; else echo "VERIFY RESULT: $bad FAILED"; exit 1; fi
