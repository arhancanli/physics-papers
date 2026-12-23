#!/bin/sh
# A further check of the files compiled by build.sh: leanchecker, a program that comes with the Lean toolchain, replays every declaration
# of the compiled files through the kernel of Lean.
#   sh recheck.sh [PROJECT [NAME ...]]      PROJECT as in build.sh; NAME: names of files in VZero/ without .lean
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-Fock Sub Pair Mode Three Square Cross Gauss Price Average Cert Defs Four Form Tail Data Blocks Degrees1 Degrees2 Degrees3 Degrees4 Degrees5 Degrees6 Degrees7 Degrees8 Degrees9 Main Final Sanity Plain}
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
for s in $steps; do
  t=$(date +%s)
  "$bin/leanchecker" "VZero.$s" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; }
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
