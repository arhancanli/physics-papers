#!/bin/sh
# Runs all programs and controls in small independent parts, several at a time, writes the output to out/ and compares it with logs/.
# usage: sh verify_all.sh [python] [number of processes at a time, default 4]
# A part that was stopped from outside (exit status 137, out of memory) is repeated alone, at most five times, and this is printed.
# Exit status 0 only if every part succeeds, the two programs agree, and every control is refused.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; JOBS="${2:-4}"; export PY OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
rm -rf out; mkdir -p out
cat > out/parts.txt <<'LIST'
molecule_a_strong_6 molecule_a strong 6
molecule_a_strong_5 molecule_a strong 5
molecule_b_strong molecule_b strong
molecule_a_strong_4 molecule_a strong 4
molecule_a_strong_3 molecule_a strong 3
molecule_a_strong_2 molecule_a strong 2
molecule_a_strong_1 molecule_a strong 1
two_molecules_1 two_molecules 1
two_molecules_2 two_molecules 2
molecule_a_weak molecule_a weak
molecule_b_weak molecule_b weak
control_molecule_a_1 molecule_a control 1
control_molecule_a_2 molecule_a control 2
control_molecule_a_3 molecule_a control 3
control_molecule_a_4 molecule_a control 4
control_molecule_b molecule_b control
exact_identities exact_identities
constants constants
one_orbital one_orbital
LIST
xargs -P "$JOBS" -L 1 sh -c '"$PY" "$1.py" $2 $3 > "out/$0.log" 2>&1; echo $? > "out/$0.exit"' < out/parts.txt 2>/dev/null
for k in 1 2 3 4 5; do
  while read -r n p a b; do
    [ "$(cat "out/$n.exit")" = 137 ] || continue
    echo "$n was stopped from outside, repeated alone (attempt $k)"; sleep 5
    "$PY" "$p.py" $a $b > "out/$n.log" 2>&1 < /dev/null; echo $? > "out/$n.exit"
  done < out/parts.txt
done
cat out/molecule_a_strong_1.log out/molecule_a_strong_2.log out/molecule_a_strong_3.log out/molecule_a_strong_4.log out/molecule_a_strong_5.log out/molecule_a_strong_6.log > out/joined_a.txt
"$PY" compare_programs.py out/molecule_a_weak.log out/molecule_b_weak.log out/joined_a.txt out/molecule_b_strong.log > out/compare_programs.log 2>&1
echo $? > out/compare_programs.exit
bad=0; seen=0
for f in out/*.exit; do
  n=$(basename "$f" .exit); r=$(cat "$f"); seen=$((seen+1))
  case $n in
    control_*) if [ "$r" = 1 ] && grep -q '^REFUSED' "out/$n.log"; then m=$(grep '^REFUSED' "out/$n.log"); else m="CONTROL NOT REFUSED"; bad=1; fi ;;
    *) if [ "$r" = 0 ] && grep -q '^RESULT' "out/$n.log"; then m=$(grep '^RESULT' "out/$n.log"); else m="PROGRAM FAILED"; bad=1; fi ;;
  esac
  if "$PY" compare_logs.py "out/$n.log" "logs/$n.log"; then c="agrees with logs/"; else c="DIFFERS from logs/, compare"; fi
  echo "$n: $m ($c)"
done
[ "$seen" = 20 ] || { echo "only $seen of 20 runs finished"; bad=1; }
[ "$bad" = 0 ] && echo "ALL VERIFIED" || echo "FAILED"
exit $bad
