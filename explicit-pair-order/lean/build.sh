#!/bin/sh
# Builds the files one after the other (one Lean process at a time, up to 6 GB).  Needs elan and, once before, "lake exe cache get".
# usage: sh build.sh        last line: RESULT build OK
cd "$(dirname "$0")" || exit 1
for m in GDMax GDSquare GDFock GDTheorem GDTrace GDCar GDElectron PGCarU GDLimit GDWords GDBlocks GDFinite GDTheoremF PGBlocks PGFinite PGTheoremF PGDiscrete PGTop GDTrotterExp GDTrotterSum GDTrotterOrd GDTrotterCube GDTrotterLim GDTrotterSys PGTrotterSys GDTrotterWords PGTrotterWords GDTorus PGTorus PGTrotterTK GDTrotterPos PGMain PGNumber PGPos PGSanity PGLowest PGGround GDTrotterModel GDTrotterTK GDTrotter GDTrotterSymm PGLit PGTextbook PGUnits PGGlue PGModelC PGModelA PGCount PGModelB PGModelT PGControl PGPaper PGPaperB PGAxioms; do
  lake build "$m" >"build_$m.log" 2>&1 || { echo "FAILED $m, see build_$m.log"; echo "RESULT build NOT OK"; exit 1; }
  if grep -q "declaration uses" "build_$m.log"; then echo "FAILED $m: sorry"; echo "RESULT build NOT OK"; exit 1; fi
  echo "ok $m"; [ "$m" = PGAxioms ] || rm -f "build_$m.log"
done
grep -o "'.*' depends on axioms: .*" build_PGAxioms.log > axioms_new.txt; rm -f build_PGAxioms.log
if cmp -s axioms_new.txt axioms.txt; then rm -f axioms_new.txt; echo "axioms as in axioms.txt"; echo "RESULT build OK"
else echo "axioms_new.txt differs from axioms.txt"; echo "RESULT build NOT OK"; exit 1; fi
