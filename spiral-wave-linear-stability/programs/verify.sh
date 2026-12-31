#!/bin/sh
# usage: sh programs/verify.sh PYTHON OUTFOLDER [SHORT|FULL [THREADS]]        (run it from anywhere; OUTFOLDER is created; nothing is written into this folder)
# SHORT (default, five to ten minutes on one thread, up to 0.6 GB): all constants, the energy estimate, the wave train in program 1, both evaluations of the stored solutions for the counting,
#   the coverings of the core and of the tail from the stored logs, controls that must be refused, and six discs of the core computed again. It does NOT repeat the core, the tail, the solutions and the wave train in program 2.
# FULL: everything again, new logs in OUTFOLDER/logs, then the same checks with the new logs. Hours and memory for each thread: see README.md; may be stopped and started again.
PY=$1; W=$2; MODE=${3:-SHORT}; N=${4:-1}; [ -n "$W" ] || { sed -n 2,6p "$0"; exit 2; }
P=$(cd "$(dirname "$0")" && pwd); R=$(dirname "$P"); mkdir -p "$W" || exit 2; W=$(cd "$W" && pwd); case "$W" in "$R"*) echo "REFUSED: OUTFOLDER must lie outside of this folder"; exit 2;; esac
A=$P/program1; B=$P/program2; D=$W/data; T=$W/checks; mkdir -p "$D" "$T"; bad=0; LOGS=$R/logs
export PYTHONPATH="$A:$B" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"$PY" -c 'import numpy, scipy, flint' 2>/dev/null || { echo "REFUSED: numpy, scipy and python-flint are needed (programs/requirements.txt)"; exit 2; }
"$PY" - "$R" "$D" <<'PYEND' || exit 1
import sys, os, hashlib, lzma, shutil
R,D=sys.argv[1:]; bad=[l.split(None,1)[1].strip() for l in open(R+"/SHA256SUMS") if hashlib.sha256(open(R+"/"+l.split(None,1)[1].strip(),"rb").read()).hexdigest()!=l.split()[0]]
print("checksums:",bad or "ok")
for f in os.listdir(R+"/data"):
    if f.endswith(".xz"): open(D+"/"+f[:-3],"wb").write(lzma.decompress(open(R+"/data/"+f,"rb").read()))
    else: shutil.copy(R+"/data/"+f,D)
sys.exit(bool(bad))
PYEND
run() { name_=$1; want_=$2; text_=$3; shift 3; sec_=$(date +%s); "$PY" -B "$@" > "$T/$name_.log" 2>&1; if grep -Eq "$want_" "$T/$name_.log"; then echo "ok    $name_ ($(( $(date +%s)-sec_ )) s): $text_"; else echo "FAIL  $name_: $text_"; bad=1; fi; }
if [ "$MODE" = FULL ]; then "$PY" -B "$P/checks/run_jobs.py" "$P/jobs.txt" "$W/logs" "$D" "$PY" "$N" || bad=1; LOGS=$W/logs; fi
run budget "^RESULT budget.*PASS$" "constants, program 1" "$A/budget.py" "$D/sol.npz" "$D/pots44.npz"
run budgetb "^RESULT budgetb.*PASS$" "constants, program 2" "$B/budgetb.py"
run pot_a "^RESULT pot_a.*PASS$" "certificate F, program 1" "$A/pot_a.py" "$D/sol.npz" "$D/ser_full.npz" "$D/pots44.npz"
run pot_b "^RESULT pot_b.*PASS$" "certificate F, program 2" "$B/pot_b.py" "$D/sol.npz" "$D/ser_full.npz"
run quadbound "^RESULT quadbound.*PASS$" "quadrature of program 2" "$B/quadbound.py" "$D/sol.npz"
run glueb "^RESULT glueb: PASS$" "series against the stored spiral on [29,60], program 2" "$B/glueb.py" "$D/ser.npz" "$D/sol.npz"
for s in A B; do run "energy_1$s" "^RESULT energy $s.*PASS$" "energy estimate, set $s, program 1" "$A/energy.py" "$D/pots44.npz" "$D/ser.npz" $s; run "energy_2$s" "^RESULT energyb $s.*PASS$" "energy estimate, set $s, program 2" "$B/energyb.py" "$D/sol.npz" "$D/ser.npz" $s; done
run wave_train "^RESULT wave train.*PASS$" "wave train, program 1" "$A/wt_cert.py" "$D/train3e10.npz"
for x in "0 192 n0_program2" "1 288 n1_program1" "1 288 n1_program2" "0 192 published_n0_program1" "0 192 published_n0_program2" "1 288 published_n1_program1" "1 288 published_n1_program2"; do set -- $x; [ -f "$D/solutions_$3.npz" ] || continue
  run "count1_$3" "^RESULT count1 n=$1 .*PASS$" "stored solutions $3, bound (8.4), count1.py" "$A/count1.py" "$D/solutions_$3.npz" $1 $2 2e-5; run "count2_$3" "^RESULT count2 n=$1 .*PASS$" "stored solutions $3, bound (8.4), count2.py" "$B/count2.py" "$D/solutions_$3.npz" $1 $2 2e-5; done
run covercheck "^RESULT covercheck: PASS$" "coverings of core and tail from the logs, inputs of the runs, three controls" "$P/checks/covercheck.py" "$LOGS" "$D"
run discs "^RESULT discs: PASS$" "six discs of the core computed again" "$P/checks/discs.py" "$LOGS" "$D" "$PY"
echo "controls that must be refused:"
run control_budget "^RESULT budget.*FAIL$" "F_1 times 1.1, program 1" "$A/budget.py" "$D/sol.npz" "$D/pots44.npz" bad
run control_budgetb "^RESULT budgetb.*FAIL$" "F_1 times 1.1, program 2" "$B/budgetb.py" bad
run control_energy "^RESULT energyb A.*FAIL" "potentials times 1.7, program 2" "$B/energyb.py" "$D/sol.npz" "$D/ser.npz" A bad
run control_wave1 "RESULT wave train.*FAIL" "f_v times 1.9, program 1" "$A/wt_cert.py" "$D/train3e10.npz" bad
run control_wave2 "^RESULT wt2.*FAIL$" "f_v times .97, program 2" "$B/wt2.py" "$D/train3e10.npz" bad
run control_count1 "^RESULT count1.*FAIL$" "potentials changed by .01, count1.py" "$A/count1.py" "$D/solutions_n1_program1.npz" 1 288 1e-2
run control_count2 "^RESULT count2.*FAIL$" "potentials changed by .01, count2.py" "$B/count2.py" "$D/solutions_n1_program1.npz" 1 288 1e-2
run control_tail "^RESULT tail control.*PASS$" "tail: a pole next to the line is found, program 1" "$A/tailcover.py" "$D/ser.npz" control
run control_core1 "^RESULT box damaged: PASS$" "core, program 1: other omega, missing cell, exchanged tables, wrong start" "$A/box.py" "$D/pots44.npz" damaged
run control_core2 "^RESULT core2 damaged: PASS$" "core, program 2: other omega, missing cells, wrong start" "$B/core2.py" "$D/sol.npz" damaged
run control_core2_eigenvalue "^RESULT core2 control: PASS$" "core, program 2: disc with the eigenvalue, 1/20 in place of 3/5" "$B/core2.py" "$D/sol.npz" control
echo "logs: $T"
if [ $bad -ne 0 ]; then echo "SOMETHING FAILED"; exit 1; fi
if [ "$MODE" = FULL ]; then echo "EVERYTHING PASSED"; else echo "SHORT PART PASSED (core, tail, solutions for the counting and the wave train in program 2 were not repeated)"; fi
