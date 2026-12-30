#!/bin/sh
# usage: sh verify.sh PYTHON [quick|full] [OUTFOLDER]
# quick (default, about ten minutes, below 320 MB): the pair inequality by both programs, the end pieces and the 94 steps of inequality (I), all tests, the controls that must fail, and the evaluation of the stored logs.
# full: in addition the 72 intervals of program 1 and the 95 values of program 2 again (one thread: about 6 and 8 hours on a fast laptop, up to 2 GB; three to four times longer on a slow server); OUTFOLDER keeps finished parts.
# The programs test and compute; they do not verify the proofs in the paper.
PY=${1:-python3}; MODE=${2:-quick}; HERE=$(cd "$(dirname "$0")" && pwd); O=${3:-$(mktemp -d)}; mkdir -p "$O/p1" "$O/p2" "$O/q"; O=$(cd "$O" && pwd)
case "$PY" in */*) PY=$(cd "$(dirname "$PY")" && pwd)/$(basename "$PY");; esac # a relative path must stay valid after the next line
cd "$HERE" || exit 1; N=0; BAD=0
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
"$PY" -I -B -c 'import numpy, scipy, flint, mpmath' || { echo "RESULT FAILED: $PY does not find numpy, scipy, python-flint and mpmath (requirements.txt; packages of the user folder are not used)"; exit 1; }
free() { k=0; while ! m=$("$PY" -I -B guard.py 2>&1); do [ $k -eq 0 ] && echo "$m (limits in guard.py; next look every 30 seconds)"; k=$((k+1)); [ $k -gt 720 ] && { echo "RESULT FAILED: the computer stayed busy for six hours"; exit 1; }; sleep 30; done; }
step() { # step NAME PATTERN PROGRAM ARGS : the program must end with code 0 and print a line that matches PATTERN
  n=$1; p=$2; shift 2; free; "$PY" -I -B "$@" > "$O/q/$n.txt" 2>&1; c=$?; N=$((N+1))
  if [ $c -eq 0 ] && grep -Eq "$p" "$O/q/$n.txt"; then echo "ok    $n: $(grep -E "$p" "$O/q/$n.txt" | tail -1 | cut -c1-170)"; else echo "FAIL  $n (exit $c)"; tail -3 "$O/q/$n.txt"; BAD=$((BAD+1)); fi; }
below() { awk -v p="$2" '/^RESULT ratio/{for(i=1;i<=NF;i++) if($i=="top"){x=$(i+1)}} END{exit !(p=="below"?x<1&&x>0:x>1)}' "$O/q/$1.txt" && echo "ok    $1: ratio $2 1, as it must be" || { echo "FAIL  $1"; BAD=$((BAD+1)); }; }
echo "== pair inequality, force with the magnetic moment term"
step pair1-count "PAIR PART 1 PASSED" p1_pair_count.py; step pair1-strength "PAIR PART 2 PASSED" p1_pair_strength.py; step pair1-waves "PAIR PART 3 PASSED" p1_pair_waves.py
step pair2-count "COUNT PASSED" p2_pair_count.py .0015; step pair2-strength "STRENGTH PASSED" p2_pair_strength.py 3; step pair2-waves "HIGH WAVES PASSED" p2_pair_waves.py
echo "== the same without the magnetic moment term"; MAG=0; export MAG
step pair1-count-0 "PAIR PART 1 PASSED" p1_pair_count.py; step pair1-strength-0 "PAIR PART 2 PASSED" p1_pair_strength.py; step pair1-waves-0 "PAIR PART 3 PASSED" p1_pair_waves.py
step pair2-count-0 "COUNT PASSED" p2_pair_count.py .0015; step pair2-strength-0 "STRENGTH PASSED" p2_pair_strength.py 3; step pair2-waves-0 "HIGH WAVES PASSED" p2_pair_waves.py; unset MAG
echo "== inequality (I): end pieces and steps"
step ends1 "^RESULT ABOVE 32 .* OK" p1_ends.py 32; step above2 "^RESULT ABOVE 32 HS bound 0\." p2_steps.py above 32; step below2 "^RESULT BELOW" p2_steps.py below 1e-4 .0005; step steps2 "^RESULT EPS 94 intervals" p2_steps.py grid
echo "== tests"
for t in force momentum finite quadrature weight dfunctions tail rounding; do step t-$t "^RESULT.* OK" t_$t.py; done
step ratio3 "^RESULT ratio" p3_ratio.py 1.05 .5 12,9,28; below ratio3 below
echo "== controls that must fail"
step ratio3-sign "^RESULT ratio" p3_ratio.py 1.05 .5 12,9,28 sgn=-1; below ratio3-sign above; step ratio3-pwave "^RESULT ratio" p3_ratio.py 1.05 .5 12,9,28 pw=2.4; below ratio3-pwave above
step controls "^RESULT controls of \(I\) OK" t_controls.py
echo "== stored logs of the 72 intervals and the 95 values"; L="$HERE/logs"
if [ "$MODE" = full ]; then
  "$PY" -I -B p1_grid.py > "$O/p1.list"; echo "ends p1_ends.py 32" >> "$O/p1.list"; i=0; : > "$O/p2.list"; while [ $i -le 94 ]; do printf 'P%02d p2_steps.py point %d\n' $i $i >> "$O/p2.list"; i=$((i+1)); done
  printf 'grid p2_steps.py grid\nbelow p2_steps.py below 1e-4 .0005\nbelow1 p2_steps.py below 1e-4 .001\nabove p2_steps.py above 32\n' >> "$O/p2.list"
  for f in p1 p2; do while read -r n a; do [ -s "$O/$f/$n.txt" ] && grep -q "^RESULT" "$O/$f/$n.txt" && continue; free; "$PY" -I -B $a > "$O/$f/$n.txt" 2>&1; echo "$n $(tail -1 "$O/$f/$n.txt" | cut -c1-110)"; done < "$O/$f.list"; done; L="$O"
fi
"$PY" -I -B evaluate.py "$L" || BAD=$((BAD+1))
echo "== controls of the evaluation: each damaged copy of the logs must be refused"
C="$O/copy"; ctl() { if "$PY" -I -B evaluate.py "$C" -q > /dev/null 2>&1; then echo "FAIL  $1 was accepted"; BAD=$((BAD+1)); else echo "ok    refused: $1"; fi; }
new() { rm -rf "$C"; mkdir -p "$C"; cp -R "$L/p1" "$L/p2" "$C/"; }
new; rm "$C/p1/Q040.txt"; ctl "one interval of program 1 missing"; new; rm "$C/p2/P60.txt"; ctl "one value of program 2 missing"
new; sed 's/^\(RESULT [0-9.]* [0-9.]*\) 0\.[0-9]*/\1 1.0020/' "$L/p1/Q043.txt" > "$C/p1/Q043.txt"; ctl "a bound above 1 in program 1"; new; sed 's/^\(RESULT q [0-9.]* bound\) 0\.[0-9]*/\1 0.9900/' "$L/p2/P60.txt" > "$C/p2/P60.txt"; ctl "a value of program 2 that is too close to 1 for the steps"
rm -rf "$C"; [ $BAD -eq 0 ] && echo "RESULT ALL PASSED" || { echo "RESULT FAILED: $BAD problems"; exit 1; }
