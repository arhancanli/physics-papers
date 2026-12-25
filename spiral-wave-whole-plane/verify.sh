#!/bin/sh
# A small part of the numerical proof, for a laptop: about five minutes, below 0.1 GB. usage: PY=python3 sh verify.sh
# (1) the wave train, its wave number and the terms of order 1 and 2 of the far field, in ball arithmetic, from the starting data only;
# (2) the complete certificate of the outer region; (3) the self-tests; (4) the assembly of all constants and the change of sign, from the results of the two large
# programs (core and residual: files core.npz, res.npz), which are NOT repeated here; (5) two controls with falsified data, which must fail.
# The complete chains: sh programs/program2/run_all2.sh python3 data/start.npz OUT2   and   sh programs/program1/run_all.sh python3 data/start.npz OUT1
R=$(cd "$(dirname "$0")" && pwd); P=$R/programs/program2; D=$R/data; PY=${PY:-python3}; W=${WORK:-$(mktemp -d /tmp/spiral-wave.XXXXXX)}; mkdir -p "$W"; bad=0; OM=1.3660379085573
export PYTHONPATH="$P" PYTHONDONTWRITEBYTECODE=1 OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
"$PY" -c 'import numpy, flint' 2>/dev/null || { echo "REFUSED: numpy and python-flint are needed (programs/requirements.txt)"; exit 2; }
need() { if grep -q "$2" "$W/$1"; then echo "ok    $1: $3"; else echo "FAIL  $1: $3"; bad=1; fi; }
"$PY" "$P/s2_series.py" $OM 0 "$W/phase.npz" - 2 "$D/start.npz" > "$W/start.log" 2>&1; "$PY" "$P/s2_series.py" $OM 5e-10 "$W/ser2.npz" "$W/phase.npz" 2 - 5 > "$W/series.log" 2>&1
need series.log "k=0.4642374469175621 .*contraction 0.0[0-3]" "wave train and wave number enclosed"; need series.log "^RESULT series .* OK" "orders 1 and 2 of the far field enclosed"
"$PY" "$P/s6_tail.py" "$D/ser_small.npz" "$W/tail.npz" 40 > "$W/tail.log" 2>&1; need tail.log "^RESULT tail: .* PASS$" "outer region"
"$PY" "$P/selftest.py" "$D/ser_small.npz" > "$W/selftest.log" 2>&1; need selftest.log "^RESULT selftest PASS" "self-tests"
"$PY" "$P/s7_assembly.py" "$D/ser_small.npz" "$D/res.npz" "$D/core.npz" "$W/tail.npz" "$D/sol_small.npz" > "$W/assembly.log" 2>&1; need assembly.log "^RESULT assembly2 PASS: .* 1.3660379085573 +- 3.0e-10" "assembly, change of sign"
"$PY" "$P/s7_assembly.py" "$D/ser_small.npz" "$D/res_control.npz" "$D/core.npz" "$W/tail.npz" "$D/sol_small.npz" > "$W/control_eps.log" 2>&1; need control_eps.log "^RESULT assembly2 FAIL" "control: residual with eps changed by the factor 1+1e-7 must be refused"
"$PY" "$P/s6_tail.py" "$D/ser_small.npz" "$W/tailA.npz" 40 omega > "$W/control_tail.log" 2>&1; need control_tail.log "^RESULT tail control omega: .* FAIL$" "control: outer region with omega changed by the factor 1.02 must be refused"
tail -1 "$W/assembly.log"; echo "logs: $W"; if [ $bad -eq 0 ]; then echo "SMALL PART PASSED (core and residual were not repeated)"; else echo "SOMETHING FAILED"; exit 1; fi
