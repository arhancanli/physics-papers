#!/bin/sh
# A third check, after build.sh: nanoda, a proof checker written in Rust independently of Lean's kernel. leanexport writes the theorems named
# below, with everything they use, Mathlib included; nanoda_bin checks this text. Both programs come with the toolchain of Lean 4.35.0.
#   sh nanoda.sh [PROJECT]      PROJECT as in build.sh
here=$(cd "$(dirname "$0")" && pwd); project=${1:-$here}; out=$here/build
modules="RotatorCurrents.Summary"
names="RotatorCurrents.matchings RotatorCurrents.lemma_two_count RotatorCurrents.lemma_nine_a RotatorCurrents.card_through RotatorCurrents.card_inside RotatorCurrents.flip_bijection RotatorCurrents.flip_good RotatorCurrents.proposition_eight_e RotatorCurrents.currents RotatorCurrents.spin_integral RotatorCurrents.identity_three_one RotatorCurrents.lemma_two RotatorCurrents.walk_order RotatorCurrents.second_visits RotatorCurrents.second_order RotatorCurrents.strand_start RotatorCurrents.strand_end RotatorCurrents.sum_visits RotatorCurrents.sum_visits_two RotatorCurrents.sum_through RotatorCurrents.sum_inside RotatorCurrents.exists_end RotatorCurrents.prob_mem RotatorCurrents.corr_zero RotatorCurrents.V_le RotatorCurrents.ginibre RotatorCurrents.moving_leg RotatorCurrents.added_couplings RotatorCurrents.corr_mono RotatorCurrents.pairing_step RotatorCurrents.pairing_bound RotatorCurrents.four_points RotatorCurrents.second_order_pairs RotatorCurrents.card_split RotatorCurrents.card_walk_split RotatorCurrents.convolution RotatorCurrents.local_time RotatorCurrents.beside_a_walk RotatorCurrents.disjoint_walks RotatorCurrents.second_walk RotatorCurrents.walk_split RotatorCurrents.walk_law RotatorCurrents.rangeLaw_sum RotatorCurrents.disjoint_pairings RotatorCurrents.wick_upper RotatorCurrents.wick_defect RotatorCurrents.tree_bound RotatorCurrents.cut_at_first RotatorCurrents.first_vertex RotatorCurrents.first_common_vertex RotatorCurrents.card_after RotatorCurrents.two_visits_V RotatorCurrents.two_visits RotatorCurrents.meet_visits RotatorCurrents.tree_bound_visits RotatorCurrents.orient_double_le RotatorCurrents.V_le_same RotatorCurrents.free_le RotatorCurrents.fold_count RotatorCurrents.reflection RotatorCurrents.symmetric_ends"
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
