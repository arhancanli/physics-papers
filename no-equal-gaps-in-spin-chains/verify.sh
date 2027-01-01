#!/bin/sh
# Runs every check of the paper. Needs a C compiler and Python 3 with numpy and python-flint. PYTHON=... chooses another interpreter.
# Compiled programs go to a temporary folder. The exact certificate of the ring of ten qubits with the second program takes several minutes: ./verify.sh long
cd "$(dirname "$0")/programs" || exit 1
mkdir -p logs; P="${PYTHON:-python3}"; T=$(mktemp -d); bad=0
cc -O3 -o "$T/lemma_j" lemma_j.c && cc -O3 -o "$T/lemma_j2" lemma_j2.c && cc -O3 -o "$T/certificate2" certificate2.c || { echo "FAILED: no C compiler"; exit 1; }
# need LOG PATTERN FORBIDDEN COUNT: the pattern must stand in exactly COUNT lines, so that a run that was cut off does not pass
need() { if [ "$(grep -cE "$2" "logs/$1")" = "$4" ] && ! grep -qE "$3" "logs/$1"; then echo "ok: $1"; else echo "FAILED: $1"; bad=1; fi; }
# classes that must have no equal gaps (d:range:group), then classes that must be refused
"$P" -B certificate.py 2:3:3 2:3:4 2:2:5 2:2:6 2:2:7 2:2:8 2:2:9 4:2:3 8:2:3 4:2:4 3:2:3 3:2:4 3:2:5 3:2:6 2:2:2x3 2:2:2x4 2:2:3x3 2:2:2x2x2 3:2:2x2 > logs/certificate.log 2>&1
need certificate.log "NO EQUAL" "equal pair sums|[Ee]rror" 19
"$P" -B certificate.py 2:2:10 > logs/certificate_10.log 2>&1; need certificate_10.log "NO EQUAL" "equal pair sums|[Ee]rror" 1
"$P" -B certificate.py 2:2:3 2:2:4 2:2:2x2 2:2:5:mirror 2:2:5:free > logs/certificate_controls.log 2>&1; need certificate_controls.log "equal pair sums" "NO EQUAL|[Ee]rror" 5
for a in "2 1 5" "2 1 6" "2 1 7" "2 1 8" "2 1 9" "4 1 3" "8 1 3" "4 1 4" "3 1 3" "3 1 4" "3 1 5" "3 1 6" "2 1 2 3" "2 1 2 4" "2 1 3 3" "2 1 2 2 2" "3 1 2 2"; do "$T/certificate2" $a; done > logs/certificate2.log 2>&1
need certificate2.log "NO EQUAL" "equal pair sums|[Ee]rror" 17
for a in "2 1 3" "2 1 4" "2 1 2 2"; do "$T/certificate2" $a; done > logs/certificate2_controls.log 2>&1; need certificate2_controls.log "equal pair sums" "NO EQUAL|[Ee]rror" 3
[ "$1" = long ] && { "$T/certificate2" 2 1 10 > logs/certificate2_10.log 2>&1; need certificate2_10.log "NO EQUAL" "equal pair sums|[Ee]rror" 1; }
"$P" -B enclosure.py > logs/enclosure.log 2>&1; need enclosure.log "unexpected results: 0" "UNEXPECTED|Traceback" 1
"$P" -B finite_sizes.py 11 32 > logs/finite_sizes.log 2>&1; need finite_sizes.log "^N=.*(good T 0.*good T 0|ok.*ok)" "NOT ENOUGH|without 4 good T [1-9]|without 4 usable T [1-9]|[Ee]rror" 22
"$P" -B finite_sizes2.py 11 32 > logs/finite_sizes2.log 2>&1; need finite_sizes2.log "^N=.*(good T 0.*good T 0|ok.*ok)" "NOT ENOUGH|without 4 good T [1-9]|without 4 usable T [1-9]|[Ee]rror" 22
"$P" -B finite_sizes2.py 12 12 control > logs/finite_sizes2_control.log 2>&1; need finite_sizes2_control.log "without 4 good T [1-9].*without 4 good T [1-9]" "[Ee]rror" 1
for n in $(seq 13 44) 46 47 48 50 52; do "$T/lemma_j" $n; done > logs/lemma_j.log 2>&1; need lemma_j.log "failures 0" "failures [1-9]|[Ee]rror" 57
"$T/lemma_j2" $(seq 13 44) 46 48 50 52 > logs/lemma_j2.log 2>&1; need lemma_j2.log "failures 0" "failures [1-9]|[Ee]rror" 61
"$T/lemma_j2" 9 10 11 12 > logs/lemma_j2_controls.log 2>&1; need lemma_j2_controls.log "failures [1-9]" "[Ee]rror" 6
{ "$T/lemma_j" 11; "$T/lemma_j" 12; "$T/lemma_j" 20 1; } > logs/lemma_j_controls.log 2>&1; need lemma_j_controls.log "N=20 grid H.*failures [1-9]" "[Ee]rror" 1
"$P" -B perturbation_check.py 12 > logs/perturbation_check.log 2>&1; need perturbation_check.log "blocks compared 17 .*e-1[0-9] .*e-1[0-9]$" "not found|[Ee]rror" 1
rm -f "$T/lemma_j" "$T/lemma_j2" "$T/certificate2"; rmdir "$T"
[ $bad -eq 0 ] && echo "all passed" || echo "FAILED"
exit $bad
