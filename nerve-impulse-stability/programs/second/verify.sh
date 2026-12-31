#!/bin/bash
# Runs everything (about 5 minutes, below 280 MB). PY = python with numpy, scipy, mpmath, python-flint (used: numpy 2.5, scipy 1.18, python-flint 0.9)
cd "$(dirname "$0")" || exit 1; PY=${PY:-python3}; mkdir -p logs; ok=1; run() { "$PY" -W ignore -I -B "$PWD/$@"; }
want() { if grep -qF -- "$2" "logs/$1"; then echo "ok    $1: $2"; else echo "FAIL  $1: missing: $2"; ok=0; fi; }
export PULSE=fast; run cert_profile.py > logs/fast_existence.log 2>&1; run cert_count.py -.4 -.44 .3 > logs/fast_count.log 2>&1; for m in entries half pencil; do run checks.py $m; done > logs/fast_checks.log 2>&1
run cert_profile.py speed > logs/control_speed.log 2>&1; run cert_profile.py sodium > logs/control_sodium.log 2>&1; DAMAGE=-.5,.3 run cert_count.py -.4 > logs/control_coupling.log 2>&1
export PULSE=slow; run cert_profile.py > logs/slow_existence.log 2>&1; run cert_count.py -.25 .2 4.4 4.7 > logs/slow_count.log 2>&1; for m in entries pencil; do run checks.py $m; done > logs/slow_checks.log 2>&1
PULSE=fast; run evans_float.py "$PWD" > logs/evans_float.log 2>&1      # floating point, a comparison only
for l in "slow Re>=-0.25: zeros 2.0000" "slow Re>=0.20: zeros 1.0000" "slow Re>=4.40: zeros 1.0000" "slow Re>=4.70: zeros 0.0000" "fast Re>=-0.40: zeros 1.0000" "fast Re>=-0.44: zeros 1.0000"; do want evans_float.log "EVANS $l"; done
want fast_existence.log "RESULT existence: PROVED"; want fast_count.log "eigenvalues with Re >= -0.400: 1;"; want fast_count.log "eigenvalues with Re >= -0.440: 1;"; want fast_count.log "eigenvalues with Re >= 0.300: 0;"
want fast_count.log "exactly one root to the right of K/2: True"; want slow_count.log "exactly one root to the right of K/2: True"
if grep -h "right of K/2: False" logs/fast_count.log logs/slow_count.log; then echo "FAIL  essential spectrum"; ok=0; fi
want slow_existence.log "RESULT existence: PROVED"; want slow_count.log "eigenvalues with Re >= -0.250: 2;"; want slow_count.log "eigenvalues with Re >= 0.200: 1;"; want slow_count.log "eigenvalues with Re >= 4.400: 1;"; want slow_count.log "eigenvalues with Re >= 4.700: 0;"
want control_speed.log "RESULT existence: REFUSED"; want control_sodium.log "RESULT existence: REFUSED"
want control_coupling.log "eigenvalues with Re >= -0.400: 0;"
if grep -lE "NOT ACCEPTED|Traceback" logs/fast_count.log logs/slow_count.log logs/*.log -h >/dev/null 2>&1 && grep -lE 'NOT ACCEPTED|Traceback|stop$' logs/fast_count.log logs/slow_count.log logs/control_coupling.log logs/*existence.log logs/slow_checks.log; then ok=0; fi
if [ $ok = 1 ]; then echo "ALL CHECKS PASSED"; else echo "SOMETHING FAILED"; exit 1; fi
