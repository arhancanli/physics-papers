/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Ginibre

/-! # Upper bound by pairings, (3.5) for distinct points, and the final form of Proposition 4.2 (b)

The strand that starts at `i` ends at one of the points `y` with charge `-1`. Its reversal gives, for every multigraph,
`O_S(s) ≤ ∑_y O_S(s - 2i + 2y)`, and with (3.2) `<s> ≤ ∑_y G(i,y) <s - i + y>`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

section one_multigraph
variable {V E : Type*} [Fintype V] [Fintype E] {pos : Half E → V} {a : E → Bool} {π : Half E → Half E} {s : V → ℤ} {i y : V}

/-- The strand from `i` ends at `y`. -/
def EndsAt (pos : Half E → V) (π : Half E → Half E) (i y : V) : Prop := ∃ h g, pos h = i ∧ π h = h ∧ pos g = y ∧ π g = g ∧ g ≠ h ∧ Conn π h g

lemma card_ends_at (si : s i = 1) (sy : s y = -1) :
    ((cfg pos ∅ s).filter fun c => EndsAt pos c.2 i y).card ≤ (cfg pos ∅ (s - (2 : ℤ) • pt i + (2 : ℤ) • pt y)).card := by
  have hiy : i ≠ y := fun K => by rw [K, sy] at si; norm_num at si
  refine card_le_card_of_injOn (fun c => (rev (strands pos c.2 i) c.1, c.2)) (fun c hc => ?_) (fun c _ c' _ H => ?_)
  · obtain ⟨h1, h, g, p1, p2, p3, p4, p5, p6⟩ := mem_filter.1 (mem_coe.1 hc)
    obtain ⟨hπ, hs⟩ := mem_cfg.1 h1
    obtain ⟨h', q1, q2, q3, q4⟩ := free_one hπ (v := i) (by simp) (Or.inl (by rw [hs, si]))
    obtain ⟨g', r1, r2, r3, r4⟩ := free_one hπ (v := y) (by simp) (Or.inr (by rw [hs, sy]))
    obtain rfl := q4 h p1 p2
    obtain rfl := r4 g p3 p4
    have fc := cls_free hπ.invol p2 p4 p6 p5
    have hC := closed_cls (π := c.2) h
    refine mem_coe.2 (mem_cfg.2 ?_)
    beta_reduce
    rw [strands_eq p1 p2 q4]
    refine ⟨hπ.rev hC fun h' g' hh hg k1 k2 => ?_, ?_⟩
    · by_cases c1 : pos h' = i
      · rw [q4 h' c1 k1, q4 g' (hg.trans c1) k2]
      by_cases c2 : pos h' = y
      · rw [r4 h' c2 k1, r4 g' (hg.trans c2) k2]
      have no : ∀ k, pos k = pos h' → c.2 k = k → k ∉ cls c.2 h := fun k z1 z2 z3 => by
        rcases (fc k).1 ⟨mem_cls.1 z3, z2⟩ with K | K
        · exact c1 (by rw [← z1, K, p1])
        · exact c2 (by rw [← z1, K, p3])
      rw [out_rev hC, out_rev hC, hπ.maximal h' g' hh hg k1 k2]
      simp [no h' rfl k1, no g' hg k2]
    · rw [div_rev_strand hπ.toPairing p2 p4 p6 p5, hs, q3, hs, si, p1, p3, mul_one]
  · obtain ⟨H1, H2⟩ := Prod.mk.inj H
    refine Prod.ext ?_ H2
    rw [H2] at H1
    rw [← rev_rev (strands pos c'.2 i) c.1, H1, rev_rev]

/-- For one multigraph: `O_S(s) ≤ ∑_y O_S(s - 2i + 2y)`, the sum over the points with charge `-1`. -/
theorem orient_le_sum (si : s i = 1) (neg : ∀ v, s v < 0 → s v = -1) :
    (orient pos s).card ≤ ∑ y with s y = -1, (orient pos (s - (2 : ℤ) • pt i + (2 : ℤ) • pt y)).card := by
  have h1 : (cfg pos ∅ s).card ≤ ∑ y with s y = -1, (cfg pos ∅ (s - (2 : ℤ) • pt i + (2 : ℤ) • pt y)).card := by
    refine (card_le_card (t := (univ.filter fun y => s y = -1).biUnion fun y => (cfg pos ∅ s).filter fun c => EndsAt pos c.2 i y) fun c hc => ?_).trans
      (card_biUnion_le.trans (sum_le_sum fun y hy => card_ends_at si (mem_filter.1 hy).2))
    obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
    obtain ⟨h, q1, q2, q3, q4⟩ := free_one hπ (v := i) (by simp) (Or.inl (by rw [hs, si]))
    obtain ⟨m1, m2, m3, m4⟩ := mate_spec hπ.toPairing q2
    refine mem_biUnion.2 ⟨pos (mate c.2 h), mem_filter.2 ⟨mem_univ _, neg _ ?_⟩, mem_filter.2 ⟨hc, h, mate c.2 h, q1, q2, rfl, m1, m3, m2⟩⟩
    have o1 : sg c.1 (mate c.2 h) = -1 := by rw [sg_not m4, q3, hs, si]
    rw [← hs, div_eq_free hπ.toPairing]
    have o2 : ∀ g ∈ univ.filter (fun g => pos g = pos (mate c.2 h) ∧ c.2 g = g), sg c.1 g = -1 := by
      intro g hg
      obtain ⟨g1, g2⟩ := (mem_filter.1 hg).2
      rw [← o1]; unfold sg; rw [hπ.maximal (mate c.2 h) g (by simp) g1 m1 g2]
    rw [sum_congr rfl o2, sum_const, nsmul_eq_mul]
    have : 0 < (univ.filter fun g => pos g = pos (mate c.2 h) ∧ c.2 g = g).card := card_pos.2 ⟨mate c.2 h, by simp [m1]⟩
    push_cast; omega
  rw [card_cfg] at h1
  refine Nat.le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) (choicesOff_pos pos ∅ s)
  rw [sum_mul]
  refine sum_congr rfl fun y hy => ?_
  have sy := (mem_filter.1 hy).2
  have hiy : i ≠ y := fun K => by rw [K, sy] at si; norm_num at si
  rw [card_cfg, choicesOff_congr (s := s - (2 : ℤ) • pt i + (2 : ℤ) • pt y) (s' := s) fun w _ => ?_]
  by_cases h1 : w = i
  · subst h1; simp [pt, hiy, si]
  · by_cases h2 : w = y
    · subst h2; simp [pt, h1, sy]
    · simp [pt, h1, h2]

end one_multigraph

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- **One step of (3.5)**: `<s> ≤ ∑_y G(i,y) <s - i + y>`, the sum over the points `y` with charge `-1`; `i` has charge `1` and no charge is below `-1`. -/
theorem pairing_step (hb : ∀ e, 0 ≤ b e) {s : V → ℤ} {i : V} (si : s i = 1) (neg : ∀ v, s v < 0 → s v = -1) :
    corr src tgt b s ≤ ∑ y with s y = -1, corr src tgt b (pt i - pt y) * corr src tgt b (s - pt i + pt y) := by
  let N : Finset V := univ.filter fun y => s y = -1
  have no : none ∉ N.image (some : V → Option V) := by simp
  have inj : Set.InjOn (some : V → Option V) N := fun _ _ _ _ h => Option.some_injective _ h
  have := sum_oo_nonneg (src := src) (tgt := tgt) hb (insert none (N.image some)) (fun j => if j = none then -1 else 1) (fun _ => s)
    (fun j => j.elim s fun y => (2 : ℤ) • pt i - (2 : ℤ) • pt y - s) (fun j => j.elim s fun y => pt i - pt y) (fun j => j.elim 0 fun y => s - pt i + pt y)
    (fun j _ => by rcases j with _ | y <;> simp only [Option.elim] <;> abel) (fun j _ => by rcases j with _ | y <;> simp only [Option.elim, two_smul] <;> abel)
    fun n f => by
      have h1 := orient_le_sum (pos := posOf src tgt f) si neg
      have h2 : ∀ y, (orient (posOf src tgt f) ((2 : ℤ) • pt i - (2 : ℤ) • pt y - s)).card = (orient (posOf src tgt f) (s - (2 : ℤ) • pt i + (2 : ℤ) • pt y)).card := fun y => by
        rw [← card_orient_neg]; congr 2; abel
      rw [sum_insert no, sum_image inj]
      simp only [Option.elim, ite_true, reduceCtorEq, ite_false, one_mul, h2, ← mul_sum]
      have h3 : ((orient (posOf src tgt f) s).card : ℝ) ≤ ∑ y ∈ N, ((orient (posOf src tgt f) (s - (2 : ℤ) • pt i + (2 : ℤ) • pt y)).card : ℝ) := by exact_mod_cast h1
      nlinarith [mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) (orient (posOf src tgt f) s).card)]
  rw [sum_insert no, sum_image inj] at this
  simp only [Option.elim, ite_true, reduceCtorEq, ite_false, one_mul, corr_zero hb] at this
  linarith

/-- **Four points**: `<p_x p_z p*_y p*_t> ≤ G(x,y) G(z,t) + G(x,t) G(z,y)`, the upper bound in the tree bound. -/
theorem four_points (hb : ∀ e, 0 ≤ b e) {x z y t : V} (hxz : x ≠ z) (hxy : x ≠ y) (hxt : x ≠ t) (hzy : z ≠ y) (hzt : z ≠ t) (hyt : y ≠ t) :
    corr src tgt b (pt x + pt z - pt y - pt t)
      ≤ corr src tgt b (pt x - pt y) * corr src tgt b (pt z - pt t) + corr src tgt b (pt x - pt t) * corr src tgt b (pt z - pt y) := by
  have val : ∀ v, (pt x + pt z - pt y - pt t : V → ℤ) v = -1 ↔ v = y ∨ v = t := by
    intro v
    by_cases h1 : v = x
    · subst h1; simp [pt, hxz, hxy, hxt]
    by_cases h2 : v = z
    · subst h2; simp [pt, h1, hzy, hzt]
    by_cases h3 : v = y
    · subst h3; simp [pt, h1, h2, hyt]
    by_cases h4 : v = t
    · subst h4; simp [pt, h1, h2, h3]
    · simp [pt, h1, h2, h3, h4]
  have := pairing_step (src := src) (tgt := tgt) hb (s := pt x + pt z - pt y - pt t) (i := x) (by simp [pt, hxz, hxy, hxt]) (fun v hv => by
    rw [val]
    by_contra K
    rw [not_or] at K
    have : (0 : ℤ) ≤ (pt x + pt z - pt y - pt t : V → ℤ) v := by
      simp only [Pi.add_apply, Pi.sub_apply, pt, K.1, K.2, ite_false]; split_ifs <;> norm_num
    omega)
  have e1 : (univ.filter fun v => (pt x + pt z - pt y - pt t : V → ℤ) v = -1) = {y, t} := by
    ext v; rw [mem_filter, val, mem_insert, mem_singleton]; simp
  rw [e1, sum_pair hyt] at this
  refine this.trans (le_of_eq ?_)
  congr 3 <;> abel

/-- **Proposition 4.2 (b), final form**: `P(u first and later w) ≤ [G(x,o) G(u,w) + G(x,u) G(w,o)] G(u,w) / G(x,o)`. -/
theorem second_order_pairs (hb : ∀ e, 0 ≤ b e) {x o u w : V} (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) (hxw : x ≠ w) (how : o ≠ w) (huw : u ≠ w) :
    corr src tgt b (pt x - pt o) * prob₂ src tgt b (pt x - pt o) (pt x - pt o) (fun _ pos π => MeetsBefore pos π x u w)
      ≤ (corr src tgt b (pt x - pt o) * corr src tgt b (pt w - pt u) + corr src tgt b (pt x - pt u) * corr src tgt b (pt w - pt o)) * corr src tgt b (pt u - pt w) :=
  (second_order hb hxo hx ho hxw how huw).trans
    (mul_le_mul_of_nonneg_right (four_points hb hxw hxo hx how.symm huw.symm ho) (corr_nonneg hb _))

end

end RotatorCurrents
