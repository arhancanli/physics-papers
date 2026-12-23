#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]     default: python3, all parts.  Every part is independent; one thread, less than 600 MB.  OUT=directory keeps the logs.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
[ $# -gt 0 ] || set -- plaquette-A plaquette-B plaquette-controls cube-A cube-B cube-controls certificate-A certificate-B certificate-A-controls certificate-B-controls size tests paper
OUT="${OUT:-${TMPDIR:-/tmp}/dwave-$$}"; mkdir -p "$OUT" || exit 1; BAD=0; export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 MKL_NUM_THREADS=1
US="1/2 1/1 3/2 2/1 5/2 3/1 7/2 4/1 9/2"
begin() { L="$OUT/$1.log"; : > "$L"; : > "$OUT/$1.err"; E="$OUT/$1.err"; ST=0; }
add() { "$PY" -I -B "$@" >> "$L" 2>> "$E" || ST=1; }
finish() { if [ $ST = 0 ] && tail -1 "$L" | grep -q '^RESULT .*OK$'; then echo "ok      $1: $(tail -1 "$L")"; else echo "FAILED  $1"; tail -3 "$E"; BAD=1; fi; }
for p in "$@"; do begin "$p"; case $p in
  plaquette-A) for u in $US; do add plaquette_ball.py "${u%/*}" "${u#*/}"; done; [ "$(grep -c '^RESULT A OK' "$L")" = 9 ] || ST=1;;
  plaquette-B) for u in $US; do add plaquette_integer.py "${u%/*}" "${u#*/}"; done; [ "$(grep -c '^RESULT B OK' "$L")" = 9 ] || ST=1;;
  plaquette-controls) add controls.py plaquette;;
  cube-A) add cube_search.py;;
  cube-B) X="$OUT/cube_union.exe"; "${CC:-cc}" -O2 -o "$X" cube_union.c 2>> "$E" && "$X" 2 2 2 >> "$L" || ST=1; rm -f "$X";;
  cube-controls) add controls.py cube;;
  certificate-A) add cert_a_all.py d3-half;;
  certificate-B) add cert_b_all.py d3-half;;
  certificate-A-controls) add controls.py certificate-A;;
  certificate-B-controls) add controls.py certificate-B;;
  size) add size_of_lambda0.py;;
  tests) add tests/six_plaquettes.py; add tests/twist_formulas.py;;
  paper) add check_paper.py ../dwave-fixed-coupling.tex ../logs;;      # the reference logs against the numbers printed in the paper
  *) echo "unknown part $p"; ST=1;; esac; finish "$p"; done
echo "logs: $OUT"; if [ $BAD = 0 ]; then echo "ALL VERIFIED"; else echo "FAILED"; exit 1; fi
