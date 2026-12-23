#!/bin/sh
# Second check after build.sh: the program leanchecker (part of the Lean toolchain) replays every declaration of the compiled files in the kernel of Lean,
# ONE FILE PER RUN: one run over many files can need more than 30 GB.  A run above LIMIT MB (default 7500) is stopped.
# usage: sh recheck.sh [module ...]        last line: RESULT recheck OK
cd "$(dirname "$0")" || exit 1
[ $# -gt 0 ] || set -- GDMax GDSquare GDFock GDTheorem GDTrace GDCar GDElectron PGCarU GDLimit GDWords GDBlocks GDFinite GDTheoremF PGBlocks PGFinite PGTheoremF PGDiscrete PGTop GDTrotterExp GDTrotterSum GDTrotterOrd GDTrotterCube GDTrotterLim GDTrotterSys PGTrotterSys GDTrotterWords PGTrotterWords GDTorus PGTorus PGTrotterTK GDTrotterPos PGMain PGNumber PGPos PGSanity PGLowest PGGround GDTrotterModel GDTrotterTK GDTrotter GDTrotterSymm PGLit PGTextbook PGUnits PGGlue PGModelC PGModelA PGCount PGModelB PGModelT PGControl PGPaper PGPaperB PGAxioms
LIMIT="${LIMIT:-7500}"; bad=0; n=0; bin="$(dirname "$(elan which lean)")"; LEAN_PATH="$(lake env printenv LEAN_PATH)"; export LEAN_PATH; PATH="$bin:$PATH"; export PATH
for m in "$@"; do
  peak=0; stopped=0; leanchecker "$m" >recheck.tmp 2>&1 & pid=$!
  while kill -0 $pid 2>/dev/null; do
    r=$(ps -o rss= -p $pid 2>/dev/null); r=$(( ${r:-0} / 1024 )); [ $r -gt $peak ] && peak=$r
    [ $r -gt "$LIMIT" ] && { kill $pid; stopped=1; break; }
    sleep 1
  done
  wait $pid; rc=$?; n=$((n+1))
  if [ $rc -eq 0 ] && [ $stopped -eq 0 ]; then echo "ok $m, peak $peak MB"; else echo "FAILED $m, exit status $rc, stopped $stopped"; head -5 recheck.tmp; bad=1; fi
done
rm -f recheck.tmp
[ $bad -eq 0 ] && echo "RESULT recheck OK, $n files" || { echo "RESULT recheck NOT OK"; exit 1; }
