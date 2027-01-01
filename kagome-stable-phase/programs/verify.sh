#!/bin/bash
# verify.sh         exact mode: all integer computations the proofs use (about a minute, 120 MB)
# verify.sh full    also the floating-point tests of Section 10 (about 15 minutes, one or two threads, 300 MB)
# verify.sh disc    only the disc with 24 spins (a few minutes, about 1 GB)
# Needs Python 3 with numpy and scipy (requirements.txt). PY = Python to use. Logs: folder OUT (default ./verify-out).
H=$(cd "$(dirname "$0")" && pwd); MODE=${1:-exact}; PY=${PY:-python3}; OUT=${OUT:-$PWD/verify-out}; mkdir -p "$OUT"; OUT=$(cd "$OUT" && pwd); bad=0; n=0
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-2} OPENBLAS_NUM_THREADS=${OPENBLAS_NUM_THREADS:-2} VECLIB_MAXIMUM_THREADS=${VECLIB_MAXIMUM_THREADS:-2} PYTHONDONTWRITEBYTECODE=1
must(){ local name="$1" pat="$2"; shift 2; n=$((n+1)); "$@" > "$OUT/$name.log" 2>&1; if grep -Eq "$pat" "$OUT/$name.log"; then echo "PASS  $name"; else echo "FAIL  $name (see $OUT/$name.log)"; bad=$((bad+1)); fi; }
also(){ n=$((n+1)); if grep -Fq "$2" "$OUT/$1.log"; then echo "PASS    $1: $2" | cut -c1-150; else echo "FAIL    $1: missing: $2"; bad=$((bad+1)); fi; }
if [ "$MODE" != disc ]; then
 echo "== exact"
 must geom "^RESULT geom done" $PY -B "$H/geom.py"
 also geom "triangles 24 sites 43 legs 14 inner hexagons 6 cycles 6"; also geom "by type of site [14, 15, 14] sum 43"; also geom "g = 52"; also geom "L0 <= (15,"
 also geom "tile without defect labels 365 rank mod p [365, 365]"; also geom "labels 364 rank mod p [364, 364]"
 must flags "^RESULT flags PASS" $PY -B "$H/flags.py"
 also flags "null vector exact: True"
 must corner "^RESULT corner done" $PY -B "$H/corner.py"
 also corner "ear of 3 triangles, both ends closed: labels 27, rank [27, 27]"
 for b in 0 1; do also corner "corner of 1 triangles, second end (on l) with fixed parity $b, first end (on K) free: labels 3, rank [3, 3]"; done
 must tile "^RESULT tile done" $PY -B "$H/second/tile.py"
 also tile "tile: labels that occur 365, rank 365"; also tile "tile with a vison at its centre: labels that occur 365, rank 364"
fi
if [ "$MODE" = full ]; then
 echo "== floating point (tests, no part of the proofs)"
 must ltqo_spread "^RESULT ltqo done" $PY -B "$H/ltqo.py" spread
 must constant "^RESULT ltqo done" $PY -B "$H/ltqo.py" constant
 must ring "^RESULT ring done" $PY -B "$H/ring.py"
 must brute "^RESULT brute done" $PY -B "$H/brute.py"
 must cyl "^RESULT cyl done" $PY -B "$H/second/cyl.py"
 must misc "^RESULT misc done" $PY -B "$H/second/misc.py" "$H/second/cyl.py"
fi
[ "$MODE" = disc ] && must disc "^RESULT disc done" $PY -B "$H/second/disc.py"
n=$((n+1)); if $PY -B "$H/check_paper.py" "$OUT" > "$OUT/check_paper.log" 2>&1; then echo "PASS  check_paper: $(tail -1 "$OUT/check_paper.log")"; else echo "FAIL  check_paper"; tail -5 "$OUT/check_paper.log"; bad=$((bad+1)); fi
echo "RESULT verify $MODE: $n checks, $bad failed"; exit $((bad>0))
