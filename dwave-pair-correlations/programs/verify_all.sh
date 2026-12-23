#!/bin/sh
# usage: sh verify_all.sh [PYTHON] [PART ...]     default: python3, all parts (last line ALL VERIFIED; for single parts PARTS VERIFIED).  Every part is independent; one thread, less than 600 MB.  OUT=directory keeps the logs.
cd "$(dirname "$0")" || exit 1
PY="${1:-python3}"; [ $# -gt 0 ] && shift
DONE="ALL VERIFIED"; if [ $# -gt 0 ]; then DONE="PARTS VERIFIED: $*"; else set -- plaquette-A plaquette-B plaquette-controls cube-A cube-B cube-controls paths-A paths-B certificate-A certificate-B certificate-B-list-A certificate-A-controls certificate-B-controls constants-ball constants-ball-list-B constants-A constants-B constants-controls tests count paper; fi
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
  paths-A) X="$OUT/paths.exe"; Z="$OUT/paths3.exe"; "${CC:-cc}" -O2 -o "$X" paths.c 2>> "$E" && "${CC:-cc}" -O2 -o "$Z" paths3.c 2>> "$E" && "$X" "$OUT/pairs.bin" >> "$L" && "$Z" "$OUT/pairs.bin" >> "$L" || ST=1; rm -f "$X" "$Z" "$OUT/pairs.bin";;
  paths-B) X="$OUT/paths_check.exe"; "${CC:-cc}" -O2 -o "$X" paths_check.c 2>> "$E" && "$X" >> "$L" || ST=1; rm -f "$X";;
  certificate-B-list-A) add cert_b_list_a.py;;
  constants-ball) add constants_ball.py;;
  constants-ball-list-B) add constants_ball.py list-b;;
  constants-controls) add controls.py constants;;
  count) add tests/count_words.py;;
  constants-A) add lambda0_a.py 80;;
  constants-B) add lambda0_b.py;;
  tests) add tests/six_plaquettes.py; add tests/twist_formulas.py; add tests/pathlemma.py; add tests/corr.py; add tests/multiplier.py;;
  paper) add check_paper.py ../dwave-fixed-coupling.tex ../logs;;      # the reference logs against the numbers printed in the paper
  *) echo "unknown part $p"; ST=1;; esac; finish "$p"; done
echo "logs: $OUT"; if [ $BAD = 0 ]; then echo "$DONE"; else echo "FAILED"; exit 1; fi
