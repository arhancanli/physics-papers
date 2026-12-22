#!/bin/sh
# usage: sh verify_all.sh [python] [number of parts that run at the same time]
# Runs programs A, B and C on the certificate for 0.6335, A and B on the one for 0.605, a finite check on two small
# tori, and all programs on wrong certificates that must be refused at the right step. Compares every output with reference/. Last line: ALL VERIFIED.
PY=${1:-python3}; N=${2:-2}
cd "$(dirname "$0")" || exit 1
filter() { sed -e 's/ (error bound [^)]*)//' -e 's/, asym [^,]*//' "$1"; }
if [ "$3" = one ]; then
  part=$4; prog=${part%%:*}; name=${part#*:}; out=$OUT/$prog-$name.txt; want=0; dir=certificates; t0=$(date +%s)
  if [ -f "../controls/$name.json" ]; then dir=controls; want=1; fi
  case $prog in
    a) "$PY" -I verify_a.py "../$dir/$name.json" > "$out" 2> "$out.err" ;;
    b) "$OUT/verify_b" "../$dir/$name.json" 2 > "$out" 2> "$out.err" ;;
    c) "$PY" -I verify_c.py "../$dir/$name.json" 1/50000 > "$out" 2> "$out.err" ;;
    t) "$PY" -I torus.py > "$out" 2> "$out.err" ;;
  esac
  code=$?; t=$(($(date +%s) - t0)); verdict=ok
  [ "$code" = "$want" ] || verdict="WRONG EXIT CODE $code"
  filter "$out" > "$out.f"; filter "reference/$prog-$name.txt" > "$out.r"
  cmp -s "$out.f" "$out.r" || verdict="$verdict, OUTPUT DIFFERS FROM reference/$prog-$name.txt"
  if [ "$verdict" = ok ] && [ $want = 1 ]; then verdict="ok, refused: $(grep -h FAIL "$out")"; fi
  echo "$prog $name: $verdict ($t s)"; case $verdict in ok*) exit 0 ;; *) exit 1 ;; esac
fi
OUT=$(mktemp -d) || exit 1; export OUT
OPENBLAS_NUM_THREADS=1; OMP_NUM_THREADS=1; VECLIB_MAXIMUM_THREADS=1; export OPENBLAS_NUM_THREADS OMP_NUM_THREADS VECLIB_MAXIMUM_THREADS
${CXX:-c++} -std=c++17 -O3 -ffp-contract=on -pthread -o "$OUT/verify_b" verify_b.cpp || { echo "compilation failed"; exit 1; }
list="b:patch16 a:patch16 c:patch16 a:patch12 b:patch12 t:torus"
for c in bad_coefficient bad_ratio bad_kernel patch12_at_0.609 patch16_at_0.65; do list="$list a:$c b:$c"; done
for c in bad_coefficient bad_ratio bad_kernel patch16_at_0.65; do list="$list c:$c"; done
if printf '%s\n' $list | xargs -P "$N" -I{} sh verify_all.sh "$PY" 1 one {}; then rm -rf "$OUT"; echo "ALL VERIFIED"; else echo "SOMETHING FAILED, see $OUT"; exit 1; fi
