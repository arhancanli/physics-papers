#!/bin/sh
# usage: sh verify_all.sh PYTHON [part ...]   default: all parts, one after the other, one processor core.
# Every part writes its full output to work/PART.log; the lines CHECK, VALUE and RESULT are compared with reference/PART.log.
P=${1:-python3}; [ $# -gt 0 ] && shift
cd "$(dirname "$0")" || exit 2
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1
W=${WORK:-work}; mkdir -p "$W"; C=data/cert_mr.json.gz
[ $# -gt 0 ] || set -- planar_a planar_b planar_refuse_a planar_refuse_b torus_a_14.5 torus_a_16 torus_a_refuse torus_b_14.5 torus_b_16 torus_b_refuse lattice_a lattice_b \
  ed_1 ed_2 ed_3 ed_4 ed_5 ed_6 ed_7 spectra_count spectra_allowed spectra_allowed5 spectra_thin
bad=0; n=0
for part in "$@"; do
  case $part in
    planar_a|planar_b) "$P" -I $part.py $C ;;
    planar_refuse_*) "$P" -I refuse_planar.py $C ${part#planar_refuse_} ;;
    torus_[ab]_*) x=${part#torus_}; "$P" -I torus_${x%%_*}.py $C ${x#*_} table.txt ;;
    lattice_a|lattice_b) "$P" -I $part.py table.txt ;;
    ed_*) "$P" -I illustrate_a.py ${part#ed_} ;;
    spectra_*) "$P" -I illustrate_b.py ${part#spectra_} ;;
    *) echo "unknown part"; false ;;
  esac > "$W/$part.log" 2> "$W/$part.err"; rc=$?
  grep -E '^(CHECK|VALUE|RESULT)' "$W/$part.log" | sed 's/ time [0-9]*s$//' > "$W/$part.short"; n=$((n+1))
  if [ $rc -ne 0 ]; then s="FAIL (exit code $rc)"; elif grep -q FAIL "$W/$part.short"; then s="FAIL (a check failed)"
  elif ! grep -q '^RESULT' "$W/$part.short"; then s="FAIL (no result line)"
  elif cmp -s "$W/$part.short" reference/$part.log; then s=PASS; else s="FAIL (differs from reference/$part.log)"; fi
  [ "$s" = PASS ] || bad=$((bad+1)); echo "$part $s"
done
if [ $bad -eq 0 ]; then echo "RESULT verify_all PASS ($n parts)"; else echo "RESULT verify_all FAIL ($bad of $n parts)"; exit 1; fi
