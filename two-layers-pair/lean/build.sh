#!/bin/sh
# usage: sh build.sh [OUTFOLDER]     compiles the ten files one after the other, prints the axioms (Axioms.lean) and compares them with axioms.txt; about two minutes
# Needs Lean 4.35.0 and the compiled Mathlib: run "lake exe cache get" in this folder first. If LEAN_PATH is set, the Mathlib found there is used.
# RUN may hold a command that is put in front of every call of lean, for example RUN="nice -n 10".
cd "$(dirname "$0")" || exit 1
OUT=${1:-build}; mkdir -p "$OUT" && OUT=$(cd "$OUT" && pwd) || exit 1
[ -n "$LEAN_PATH" ] || LEAN_PATH=$(lake env printenv LEAN_PATH) || { echo "FAILED: Mathlib not found"; exit 1; }
LEAN_PATH="$OUT:$LEAN_PATH"; export LEAN_PATH
for m in BPTrace BPAbstract BPMirror BPFock BPModel BPReversal BPSectors BPMain BPEigen BPSpin; do
  $RUN lean -j2 -o "$OUT/$m.olean" "$m.lean" > "$OUT/$m.log" 2>&1; c=$?
  if [ $c -ne 0 ] || grep -q "error\|sorry" "$OUT/$m.log"; then echo "FAILED: $m (exit $c)"; grep -A8 "error\|sorry" "$OUT/$m.log" | head -30; exit 1; fi
  echo "ok    $m"
done
$RUN lean -j2 Axioms.lean > "$OUT/axioms.txt" 2> "$OUT/Axioms.log" || { echo "FAILED: Axioms.lean"; head -20 "$OUT/axioms.txt" "$OUT/Axioms.log"; exit 1; }
grep "depends on axioms\|^Axioms.*package\|^package" "$OUT/axioms.txt"
if diff "$OUT/axioms.txt" axioms.txt > /dev/null; then echo "RESULT OK: ten files compiled, definitions, statements and axioms as in axioms.txt"; else echo "RESULT FAILED: the output differs from axioms.txt"; exit 1; fi
