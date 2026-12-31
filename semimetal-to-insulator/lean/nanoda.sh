#!/bin/sh
# A third check, after build.sh: nanoda, a proof checker written in Rust independently of Lean's kernel. leanexport writes the theorems named
# below, with everything they use, Mathlib included; nanoda_bin checks this text. Both programs come with the toolchain of Lean 4.35.0.
#   sh nanoda.sh [PROJECT]      PROJECT as in build.sh
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; out=$here/build
modules="ZeroConductivity.Summary"
names="ZeroConductivity.theorem_two ZeroConductivity.sigma_bound ZeroConductivity.conductivity_eps ZeroConductivity.conductivity_zero ZeroConductivity.conductivity_limits ZeroConductivity.no_absorption ZeroConductivity.no_weight ZeroConductivity.weight_bound ZeroConductivity.weight_volume ZeroConductivity.kubo_real ZeroConductivity.selection_rule ZeroConductivity.corr_bound ZeroConductivity.pair_bound ZeroConductivity.static_bound ZeroConductivity.car ZeroConductivity.density_one ZeroConductivity.current_zero ZeroConductivity.charge_conservation ZeroConductivity.threshold_15 ZeroConductivity.gap_15 ZeroConductivity.zero_at_15 ZeroConductivity.small_torus ZeroConductivity.matsubara ZeroConductivity.two_sites ZeroConductivity.two_sites_rule"
cd "$project" || exit 1
command -v lake > /dev/null || { echo "FAILED: lake not found; install elan and open a new terminal"; exit 1; }
base=$(lake env printenv LEAN_PATH) || exit 1
bin=$(dirname "$(lake env sh -c 'elan which lean 2>/dev/null || command -v lean')")
LEAN_PATH=$base:$out; PATH=$bin:$PATH; export LEAN_PATH PATH
echo '{"use_stdin": true, "permitted_axioms": ["propext","Classical.choice","Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "num_threads": 2, "print_success_message": true}' > "$out/nanoda.json"
t=$(date +%s)
(leanexport $modules -- $names 2> "$out/export.err"; echo $? > "$out/export.rc") | nanoda_bin "$out/nanoda.json" > "$out/nanoda.log" 2>&1
[ "$(cat "$out/export.rc")" = 0 ] || { echo "FAILED leanexport, see build/export.err"; exit 1; }
grep -o 'Checked [0-9]* declarations with no typechecker errors' "$out/nanoda.log" || { echo "FAILED nanoda, see build/nanoda.log"; exit 1; }
echo "OK nanoda ($(( $(date +%s) - t )) s): $names"
