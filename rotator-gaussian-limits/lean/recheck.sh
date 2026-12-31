#!/bin/sh
# A further check of the files compiled by build.sh: leanchecker, a program that comes with the Lean toolchain, replays every declaration
# of the compiled files through the kernel of Lean.
#   sh recheck.sh [PROJECT [NAME ...]]      PROJECT as in build.sh; NAME: names of modules, for example RotatorCurrents.Fock, or nanoda (runs nanoda.sh)
# One file per run of leanchecker: a single run over all files needs more than 30 GB of memory. One file needs less than 1 GB.
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; [ $# -gt 0 ] && shift
steps=${*:-RotatorCurrents.Core RotatorCurrents.Count RotatorCurrents.Visit RotatorCurrents.Pieces RotatorCurrents.Order RotatorCurrents.Twice RotatorCurrents.Mixing RotatorCurrents.Loops RotatorCurrents.NineB RotatorCurrents.NineC RotatorCurrents.Series RotatorCurrents.Product RotatorCurrents.Law RotatorCurrents.Ends RotatorCurrents.Ten RotatorCurrents.Ginibre RotatorCurrents.Wick RotatorCurrents.Pairings RotatorCurrents.Spin RotatorCurrents.Mono RotatorCurrents.LocalTime RotatorCurrents.Split RotatorCurrents.Convolve RotatorCurrents.Walk RotatorCurrents.Tree RotatorCurrents.First RotatorCurrents.After RotatorCurrents.Four RotatorCurrents.Reflect RotatorCurrents.Symmetric RotatorCurrents.Double RotatorCurrents.Summary nanoda}
out=$here/build
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; export LEAN_PATH
for s in $steps; do
  t=$(date +%s)
  if [ "$s" = nanoda ]; then sh "$here/nanoda.sh" "$PWD" || exit 1; continue; fi
  "$bin/leanchecker" "$(echo "$s" | tr / .)" > "$out/$s.check" 2>&1 || { echo "FAILED leanchecker $s"; cat "$out/$s.check"; exit 1; }
  echo "OK $s ($(( $(date +%s) - t )) s)"
done
echo "DONE"
