#!/bin/sh
# Repeats the runs of the paper.  sh verify.sh [STEP ...]   steps: build A8 A6 A Bsingles Bone Bonset C Conset Cexpansion Ccontrol coefficient compare figures
# Without arguments: all steps (about 50 minutes, one or two threads, less than 60 MB).  New logs go to ./out, the reference logs are in ./logs.
# Needs: a C++17 compiler; Python 3 with python-flint (program C), numpy, scipy, matplotlib.  PY=... chooses the Python.
cd "$(dirname "$0")" || exit 1; H=$(pwd); O=$H/out; PY=${PY:-python3}; mkdir -p $O; bad=0
say(){ echo "$1: $(tail -1 "$2" | cut -c1-150)"; case "$(tail -1 "$2")" in *"RESULT True"*|*"RESULT sequence done"*|*"RESULT controls OK"*|*"RESULT onset_exp done"*|*"RESULT controls of"*) ;; *) bad=1; echo "  NOT PASSED";; esac; }
star(){ l=$(awk -v m="$1" '$1+0==m+0' masses.txt); $PY -B run_star.py star $l > $O/C_$1.log 2>&1; say "C  M=$1" $O/C_$1.log; }
for s in ${*:-build A8 A6 A Bsingles Bone Bonset C Conset Cexpansion Ccontrol coefficient compare figures}; do case $s in
build) F="-O3 -std=c++17 -ffp-contract=off -w"; c++ $F -o $O/curve programs/A/curve.cpp && c++ $F -o $O/star programs/B/star.cpp && c++ $F -o $O/pieces programs/B/pieces.cpp || exit 1;;
A8) cd programs/A; sh sequence.sh $O/curve $O/A_box8 1e-8 > $O/A_box8.log 2>&1; say "A  box 1e-8" $O/A_box8.log;;
A6) cd programs/A; sh sequence.sh $O/curve $O/A_box6 1e-6 > $O/A_box6.log 2>&1; say "A  box 1e-6" $O/A_box6.log;;
A) cd programs/A; $PY -I -B check_cells.py "$O/A_box8/seq_*.txt" 0.70 1.40 '0.7,0.8,0.9,1,1.1,1.2,1.3,1.31839636,1.35,1.4' "$O/A_box6/seq_*.txt" > $O/A_check.log 2>&1; say "A  cover, links, bounds" $O/A_check.log; sh controls.sh $O/curve > $O/A_controls.log 2>&1; say "A  controls" $O/A_controls.log;;
Bsingles) cd programs/B; sh singles.sh $O > $O/B_singles.log 2>&1; say "B  single stars" $O/B_singles.log;;
Bone) cd programs/B; sh pieces.sh $O $O/B_pieces one > $O/B_one.log 2>&1; say "B  curve on [0.998,1.002]" $O/B_one.log;;
Bonset) cd programs/B; sh pieces.sh $O $O/B_pieces onset > $O/B_onset.log 2>&1; say "B  curve on [1.3183,1.3225]" $O/B_onset.log;;
C) cd programs/C; for m in ${CM:-0.75 1.00 1.35}; do star $m; done;;
Conset) cd programs/C; $PY -B run_onset.py onset $(awk '$1=="1.31839636"' masses.txt) > $O/C_onset.log 2>&1; say "C  onset" $O/C_onset.log;;
Cexpansion) cd programs/C; $PY -B expansion.py > $O/C_expansion.log 2>&1; say "C  expansion" $O/C_expansion.log;;
Ccontrol) cd programs/C; { echo "start moved by 1e-55 after the search, box 1e-60 (must be False)"; $PY -B run_star.py star $(awk '$1=="1.00"' masses.txt) -bad 1e-55 | tail -2; echo "radiative centre at M=1.35 (must stop)"; $PY -B run_star.py star $(awk '$1=="1.35"' masses.txt) -core 0 2>&1 | tail -1 | cut -c1-120; } > $O/C_controls.log 2>&1; r1=$(grep -c "RESULT False" $O/C_controls.log); r2=$(grep -c "sign of g" $O/C_controls.log); if [ $r1 = 1 ] && [ $r2 = 1 ]; then echo "RESULT controls of program C: both refused" >> $O/C_controls.log; else echo "RESULT False" >> $O/C_controls.log; fi; say "C  controls" $O/C_controls.log;;
coefficient) $PY -I -B programs/checks/coefficient.py > $O/coefficient.log 2>&1; say "floating-point check of the coefficients" $O/coefficient.log;;
compare) $PY -I -B programs/checks/compare.py $O/A_box8 $O/B_singles.log $(ls $O/C_[01].*.log $O/C_onset.log) > $O/compare.log 2>&1; say "the three programs against each other" $O/compare.log;;
figures) $PY -I -B programs/checks/figures.py $O $H > $O/figures.log 2>&1; say "figures" $O/figures.log;;
*) echo "unknown step $s"; bad=1;; esac; cd $H; done
if [ $bad = 0 ]; then echo "RESULT True verify"; else echo "RESULT False verify"; fi; exit $bad
