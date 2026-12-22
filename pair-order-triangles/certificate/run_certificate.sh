#!/bin/sh
# Runs both certificate programs for the six lines of Table 1 and for the controls.
# usage: ./run_certificate.sh OUTDIR        (interpreter: $PYTHON, default python3)
# The logs go to OUTDIR; the last step compares them with reference_logs/.
here=$(cd "$(dirname "$0")" && pwd); out=${1:?usage: run_certificate.sh OUTDIR}; py=${PYTHON:-python3}
mkdir -p "$out"
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
run() { name=$1; shift
  for p in a b; do "$py" "$here/certificate_$p.py" "$@" > "$out/${name}_$p.log" 2>&1; echo "$name $p: $(tail -1 "$out/${name}_$p.log")"; done; }
echo "Table 1 (every line must end with OK)"
run row1 73/200 6/5 1/2
run row2 73/200 6/5 1/4
run row3 3/8 5/4 1/2
run row4 3/8 5/4 1/3
run row5 3/8 5/4 1/4
run row6 3/8 5/4 1
echo "Controls (every line must end with REFUSED...)"
run control_centre_main 73/200 6/5 0
run control_centre 3/8 5/4 0
run control_t_half 1/2 5/4 1/2
run control_U_large 3/8 3/2 1/2
run control_one_bond 3/8 5/4 1/2 t13=377/1000
run control_equal_triangles 3/8 5/4 1/2 same
run control_attraction 3/8 -5/4 1/2
"$py" "$here/compare_logs.py" "$here/reference_logs" "$out"
