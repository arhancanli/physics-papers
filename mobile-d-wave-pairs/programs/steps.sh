# common part of verify.sh and rebuild_all.sh. PY = python with numpy and scipy, CXX = C++17 compiler, O = output folder, RUN = optional prefix for every start (for example a queue)
bad() { echo "RESULT FAILED: $1"; exit 1; }
run() { ${RUN:-} "$@"; }
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1
compile() { for p in labels_a labels_b make_phi check_a check_b band_b ring energies; do $CXX -O3 -std=c++17 -o "$O/$p" "$H/$p.cpp" 2> "$O/compile_$p.log" || bad "compiler, $p"; done; }
# certificate of one level of J (6 corners): comparison functions, tables of program A, Phi_3 and Phi_4
certificate() { for s in 1 2; do run "$PY" -B "$H/corners.py" $s "$1_" > "$O/log_$1_$s" || bad "corners $1, step $s"; done; run "$PY" -B "$H/corners.py" 3 "$1_" .3 .3 > "$O/log_$1_3" || bad "corners $1, step 3"; }
# tables of program B for the same corners, compared with program A
tables_b() { L="$1_x0_lo $1_x0_hi $1_x1_lo $1_x1_hi $1_x2_lo $1_x2_hi"; for c in $L; do awk '{print $1,$2,$3,$5,$6}' "$VDIR/$c.par"; done > "$VDIR/points_$1"
  echo "label tables, $1:"; for n in 1 2 3 4; do run "$O/labels_b" $n < "$VDIR/points_$1" > "$VDIR/TB_$1_$n" || bad "program B, $n holes"; grep -q 'failed=0$' "$VDIR/TB_$1_$n" || bad "reversal test of program B"
    i=0; for c in $L; do i=$((i+1)); grep -v '#' "$VDIR/TB_$1_$n" | awk -v n=$n -v i=$i '{for(k=1;k<=2*n;k++)printf "%s ",$k; print $(2*n+i)}' > "$VDIR/${c}_TB$n"; done
    run "$PY" "$H/compare_tables.py" $n "$VDIR/T_$1_$n.tab" "$VDIR/TB_$1_$n" || bad "tables A and B differ, $1, $n holes"; done; }
# minima of B for one cell (J-levels $1 $2, x-interval $3) with program $4 = a or b
cell() { L=""; for j in $1 $2; do for x in $3 $(($3+1)); do L="$L ${j}_x${x}_lo ${j}_x${x}_hi"; done; done; echo "cell $1-$2 x$3"; run "$O/check_$4" "$VDIR" 5 $L; }
