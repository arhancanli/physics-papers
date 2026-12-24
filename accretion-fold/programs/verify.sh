#!/bin/sh
# usage: sh programs/verify.sh STAGE OUT [PYTHON]      run from the release folder; OUT is a new folder for the logs
#   quick : checksums; programs A and B at the rates 1, 1.5, 2; controls of A; raw values against enclosures   (about 10 minutes)
#   full  : quick, both programs at the rate 0.3, floating-point tables                                         (about an hour)
#   PART  : one of the parts named below, for example a0.3
# last line: ALL VERIFIED (STAGE), or FAILED: ... with exit code 1
set -u
stage=${1:-quick}; out=${2:-out}; py=${3:-python3}
here=$(cd "$(dirname "$0")/.." && pwd); mkdir -p "$out"; out=$(cd "$out" && pwd)
cxx=${CXX:-c++}; flags="-O3 -std=c++17 -ffp-contract=off"
fail() { echo "FAILED: $1"; exit 1; }

quick="a1 a1.5 a2 b1 b1.5 b2 c_nofold c_convex c_lower c_gap s1 s1.5 s2"
case $stage in
  quick) parts=$quick ;;
  full) parts="$quick a0.3 b0.3 s0.3 barotropic exponent" ;;
  *) parts=$stage ;;
esac

if [ -f "$here/SHA256SUMS" ]; then
  (cd "$here" && { shasum -a 256 -c SHA256SUMS 2>/dev/null || sha256sum -c SHA256SUMS; } > "$out/checksums.log" 2>&1) || fail "checksums"
  echo "checksums: OK"
fi
$cxx $flags -o "$out/fold" "$here/programs/a/fold.cpp" || fail "compiler, program A"
$cxx $flags -o "$out/samples" "$here/programs/a/samples.cpp" || fail "compiler, samples"
$cxx $flags -w -o "$out/main2" "$here/programs/b/main2.cpp" || fail "compiler, program B"

for p in $parts; do
  log="$out/$p.log"
  case $p in
    a0.3) "$out/fold" 0.3 0.97 "$out/cells_0.3.txt" > "$log" ;;
    a*) "$out/fold" "${p#a}" 0.9 "$out/cells_${p#a}.txt" > "$log" ;;
    b0.3) "$out/main2" 0.29955 0.30045 0.9 5 0 0.05 > "$log" ;;
    b1) "$out/main2" 0.9985 1.0015 0.9 5 0 0.05 > "$log" ;;
    b1.5) "$out/main2" 1.4978 1.5023 0.9 5 0 0.05 > "$log" ;;
    b2) "$out/main2" 1.997 2.003 0.9 5 0 0.05 > "$log" ;;
    c_*) "$out/fold" 2 0.9 - "${p#c_}" > "$log" ;;
    s*) r=${p#s}
      "$out/samples" "$r" 12 5 > "$out/samples_$r.txt" || fail "$p: samples"
      "$py" -I -B "$here/programs/a/check_samples.py" "$r" "$out/samples_$r.txt" > "$log"
      "$py" -I -B "$here/programs/a/check_samples.py" "$r" "$out/samples_$r.txt" wrong | sed 's/^RESULT samples/CONTROL wrong cooling constant:/' >> "$log" ;;
    barotropic|exponent) "$py" -I -B "$here/programs/float/$p.py" > "$log" ;;
    *) fail "unknown part $p" ;;
  esac
  "$py" -I -B "$here/programs/compare.py" "$p" "$log" "$here/logs/$p.log" || fail "$p"
done
echo "ALL VERIFIED ($stage)"
