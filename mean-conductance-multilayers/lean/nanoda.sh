#!/bin/sh
# A third check, after build.sh: nanoda, a proof checker written in Rust independently of Lean's kernel. leanexport writes the theorems named
# below, with everything they use, Mathlib included; nanoda_bin checks this text. Both programs come with the toolchain of Lean 4.35.0.
#   sh nanoda.sh [PROJECT]      PROJECT as in build.sh
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; out=$here/build
modules="GMR.Main GMR.Instances"
names="GMR.comp_waves GMR.theorem_one GMR.independent_spacers GMR.independent_spacers_strict GMR.alternating_bound GMR.polarisation_form GMR.random_layers GMR.random_layers_strict GMR.spin_up_parallel GMR.spin_down_parallel GMR.three_layers GMR.three_layers_bound GMR.tendsto_equal GMR.theorem_three_limits GMR.tendsto_generic GMR.giant_magnetoresistance_equal GMR.giant_magnetoresistance_generic GMR.two_layers_agree GMR.instance_one GMR.numbers_two GMR.instance_two GMR.instance_two_random GMR.instance_five GMR.instance_three_equal GMR.instance_three_generic GMR.integrable_equal GMR.integrable_indep GMR.integrable_random GMR.integrable_3D GMR.conductanceIndep_pos GMR.conductanceRandom_pos GMR.fixed_phase_fails GMR.reversed_fails GMR.thin_spacers_fail"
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
