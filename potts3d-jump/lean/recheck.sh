#!/bin/sh
# A further check of the files compiled by build.sh: leanchecker, a program that comes with the Lean toolchain, replays every declaration
# of the compiled files through the kernel of Lean. One module per run: a single run over many modules needs more than 30 GB of memory.
#   sh recheck.sh [PROJECT [NAME ...]]      PROJECT as in build.sh; NAME: names of modules, for example PT4Check or Audit.Model
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-PTStatement PTMirror PTTorus PTSpin PTInfra PTState PTLocal PTGreen PTLimit PTGap PTNumber PTFormula PTPressure PTMain PT2Mono PT2Walk PT2Heat PT2Number PT2Main PT3Entropy PT3Cube PT3Limit PT3Excl PT3Sym PT3Pattern PT3Six PT3QA PT3Main PT3Moves PT4Fk PT4Three PT4Torus PT4Walk PT4Tail PT4Energy PT4Final PT4Fast PT4T1 PT4W1a PT4W1b PT4V1 PT4T2 PT4W2a PT4W2b PT4V2 PT4T3 PT4W3a PT4W3b PT4V3 PT4T4 PT4W4a PT4W4b PT4V4 PT4All PT4Final7 PT4Check Audit.Model Audit.Theorem18 Audit.Theorem7 Audit.Sanity}
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
for s in $steps; do
  t=$(date +%s)
  "$bin/leanchecker" "$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; }
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
