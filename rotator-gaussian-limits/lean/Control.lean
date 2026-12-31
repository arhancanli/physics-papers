/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Summary

/-! Red control. `accepted_...`: statements that must be accepted; the last one proves that Lemma 3.3 is false when the two walks have a common vertex.
`refused_...`: the same statements with one hypothesis taken away or the conclusion changed; the proofs must be refused. `build.sh` looks for exactly this.
A refusal says that the proof does not fit, not that the changed statement is false. -/

open Finset RotatorCurrents
open scoped Classical Nat

section
variable {V E : Type*} [Fintype V] [Fintype E] {pos : Half E → V}

namespace accepted_two
theorem t {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    ((cfg pos ∅ (pt x - pt y)).filter fun c => Meets pos c.2 x v).card = (orient pos (pt x + pt y - (2 : ℤ) • pt v)).card * choicesOff pos ∅ (pt x - pt y) :=
  lemma_two_count hxy hx hy
end accepted_two

/-! The end `v` counted once instead of twice. -/
namespace refused_two
theorem t {x y v : V} (hxy : x ≠ y) (hx : x ≠ v) (hy : y ≠ v) :
    ((cfg pos ∅ (pt x - pt y)).filter fun c => Meets pos c.2 x v).card = (orient pos (pt x + pt y - (1 : ℤ) • pt v)).card * choicesOff pos ∅ (pt x - pt y) :=
  lemma_two_count hxy hx hy
end refused_two

namespace accepted_nine
theorem t {s : V → ℤ} {i p x : V} (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0) (si : s i = 1) :
    ((cfg pos ∅ s).filter fun c => MeetsBefore pos c.2 i p x).card ≤ (orient pos (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card * choicesOff pos ∅ s :=
  lemma_nine_a (U := ∅) (by simp) (by simp) (by simp) hpx sp sx si
end accepted_nine

/-! `p` and `x` exchanged in the divergence. -/
namespace refused_nine
theorem t {s : V → ℤ} {i p x : V} (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0) (si : s i = 1) :
    ((cfg pos ∅ s).filter fun c => MeetsBefore pos c.2 i p x).card ≤ (orient pos (s - (2 : ℤ) • pt x + (2 : ℤ) • pt p)).card * choicesOff pos ∅ s :=
  lemma_nine_a (U := ∅) (by simp) (by simp) (by simp) hpx sp sx si
end refused_nine

end

section
variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

namespace accepted_defect
theorem t (hb : ∀ e, 0 ≤ b e) {k : ℕ} {x y : Fin k → V} (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    ∑ σ : Equiv.Perm (Fin k), ∏ i, corr src tgt b (pt (x i) - pt (y (σ i))) - corr src tgt b (∑ i, pt (x i) - ∑ i, pt (y i))
      ≤ ∑ σ : Equiv.Perm (Fin k), (∑ i, ∑ j, if i < j then meet src tgt b (x i) (y (σ i)) (x j) (y (σ j)) else 0) * ∏ i, corr src tgt b (pt (x i) - pt (y (σ i))) :=
  (wick_defect hb hx hy hxy).2
end accepted_defect

/-! Wick's rule without a defect. -/
namespace refused_defect
theorem t (hb : ∀ e, 0 ≤ b e) {k : ℕ} {x y : Fin k → V} (hx : Function.Injective x) (hy : Function.Injective y) (hxy : ∀ i j, x i ≠ y j) :
    ∑ σ : Equiv.Perm (Fin k), ∏ i, corr src tgt b (pt (x i) - pt (y (σ i))) - corr src tgt b (∑ i, pt (x i) - ∑ i, pt (y i)) ≤ 0 :=
  (wick_defect hb hx hy hxy).2
end refused_defect

/-! The defect with one pairing only. -/
namespace refused_four
theorem t (hb : ∀ e, 0 ≤ b e) {x z y t : V} (hxz : x ≠ z) (hxy : x ≠ y) (hxt : x ≠ t) (hzy : z ≠ y) (hzt : z ≠ t) (hyt : y ≠ t) :
    corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) + corr src tgt b (pt x - pt t) * corr src tgt b (pt z - pt y)
        - corr src tgt b (pt x + pt z - pt y - pt t)
      ≤ ∑ v, corr src tgt b (pt x + pt y - (2 : ℤ) • pt v) * corr src tgt b (pt z + pt t - (2 : ℤ) • pt v) :=
  (tree_bound_visits hb hxz hxy hxt hzy hzt hyt).2
end refused_four

namespace accepted_disjoint
theorem t (hb : ∀ e, 0 ≤ b e) {K K' : V → ℕ} (hK : ∀ v, K v = 0 ∨ K' v = 0) :
    ZK src tgt b K 0 * ZK src tgt b K' 0 ≤ Zc src tgt b 0 * ZK src tgt b (K + K') 0 := disjoint_walks hb hK
end accepted_disjoint

/-! Lemma 3.3 without the hypothesis that the walks are disjoint. -/
namespace refused_disjoint
theorem t (hb : ∀ e, 0 ≤ b e) {K K' : V → ℕ} :
    ZK src tgt b K 0 * ZK src tgt b K' 0 ≤ Zc src tgt b 0 * ZK src tgt b (K + K') 0 := disjoint_walks hb (by simp)
end refused_disjoint

/-! The last two-point function forgotten. -/
namespace refused_visits
theorem t (hb : ∀ e, 0 ≤ b e) {x y u v : V} (hxy : x ≠ y) (hx : x ≠ u) (hy : u ≠ y) (huv : u ≠ v) (hyv : y ≠ v) :
    corr src tgt b (pt x - pt y) * prob src tgt b ∅ (pt x - pt y) (fun _ pos π => MeetsAfter pos π x u v)
      ≤ corr src tgt b (pt x - pt u) * (corr src tgt b (pt v - pt u) * corr src tgt b (pt u - pt y)) :=
  two_visits hb hxy hx hy huv hyv
end refused_visits

end

section
variable {d M : ℕ}

namespace accepted_symmetric
theorem t {β : ℝ} (hβ : 0 ≤ β) (j : Fin d) {X : Box d M} (hX : ∀ k, k ≠ j → (X k : ℤ) = 0) (v : Box d M) :
    boxMean d M β (pt X + pt (mirror univ X) - (2 : ℤ) • pt v) ≤ boxMean d M β (pt X + pt (mirror univ X) - pt v - pt (mirror univ v)) := symmetric_ends hβ j hX v
end accepted_symmetric

/-! The two sides exchanged. -/
namespace refused_symmetric
theorem t {β : ℝ} (hβ : 0 ≤ β) (j : Fin d) {X : Box d M} (hX : ∀ k, k ≠ j → (X k : ℤ) = 0) (v : Box d M) :
    boxMean d M β (pt X + pt (mirror univ X) - pt v - pt (mirror univ v)) ≤ boxMean d M β (pt X + pt (mirror univ X) - (2 : ℤ) • pt v) := symmetric_ends hβ j hX v
end refused_symmetric

end

/-! One vertex, no edges, two walks with one visit each: `1 · 1 ≤ 1 · 1/2` is false. -/
namespace accepted_counterexample
lemma one (K : Unit → ℕ) : ZK (V := Unit) (E₀ := Empty) Empty.elim Empty.elim 0 K 0 = 1 / ((K ())! : ℝ) := by
  unfold ZK total
  rw [tsum_eq_single 0 fun n hn => ?_]
  · have h : ∀ f : Fin 0 → Empty, wt (0 : Empty → ℝ) f * (((orient (posOf (Empty.elim : Empty → Unit) Empty.elim f) (0 : Unit → ℤ)).card : ℝ)
        * loc (half (posOf (Empty.elim : Empty → Unit) Empty.elim f)) K) = 1 / ((K ())! : ℝ) := fun f => by
      have h1 : orient (posOf (Empty.elim : Empty → Unit) Empty.elim f) (0 : Unit → ℤ) = univ := by
        ext a; simp only [mem_orient, mem_univ, iff_true]
        funext v; rw [div]; exact sum_eq_zero fun h _ => h.1.elim0
      have h2 : half (posOf (Empty.elim : Empty → Unit) Empty.elim f) () = 0 := by
        have : deg (posOf (Empty.elim : Empty → Unit) Empty.elim f) () = 0 := card_eq_zero.2 (eq_empty_of_forall_notMem fun h _ => h.1.elim0)
        unfold half; rw [this]
      rw [h1, wt, loc]; simp [h2]
    rw [Fintype.sum_unique, h]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have : IsEmpty (Fin (m + 1) → Empty) := ⟨fun f => (f 0).elim⟩
    exact Fintype.sum_empty _

theorem t : ¬∀ K K' : Unit → ℕ, ZK (V := Unit) (E₀ := Empty) Empty.elim Empty.elim 0 K 0 * ZK (V := Unit) (E₀ := Empty) Empty.elim Empty.elim 0 K' 0
    ≤ ZK (V := Unit) (E₀ := Empty) Empty.elim Empty.elim 0 0 0 * ZK (V := Unit) (E₀ := Empty) Empty.elim Empty.elim 0 (K + K') 0 := fun h => by
  have := h (fun _ => 1) (fun _ => 1)
  rw [one, one, one] at this
  norm_num [Nat.factorial] at this
end accepted_counterexample
