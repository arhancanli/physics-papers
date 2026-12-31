/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Mono

/-! # Reflections (Lemma 2.1 of the paper, planes through vertices), by counting

Fold the graph along the plane. An edge of the folded multigraph lies on one of the two sheets; its orientation and its sheet are the same as two independent
orientations: the first one carries the sum of the charges of two mirror images, the second one their difference, and the second one is free on the plane. If the
plane is contracted to one vertex, the inequality is the count of Lemma 3.2, `O(x + y - 2v) ≤ O(x - y)`, for every folded multigraph. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

section one_multigraph
variable {V E : Type*} [Fintype V] [Fintype E] {pos : Half E → V} {x v y : V}

/-- One half-edge is moved to a new vertex. -/
lemma detach_le (hxv : x ≠ v) {h : Half E} (hh : pos h = x) :
    ((orient pos ((2 : ℤ) • pt x - (2 : ℤ) • pt v)).filter fun a => sg a h = 1).card ≤ ((orient pos (0 : V → ℤ)).filter fun a => sg a h = -1).card := by
  let pos' : Half E → Option V := fun g => if g = h then none else some (pos g)
  have d0 : ∀ a, div pos' a none = sg a h := fun a => by
    rw [div, sum_filter, sum_eq_single h (fun g _ hg => by simp [pos', hg]) (fun H => absurd (mem_univ _) H)]
    simp [pos']
  have d1 : ∀ a w, div pos' a (some w) = div pos a w - if x = w then sg a h else 0 := fun a w => by
    have e : (if x = w then sg a h else 0) = ∑ g, if g = h then (if x = w then sg a h else 0) else 0 := by simp
    rw [eq_sub_iff_add_eq, e, div, div, sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_congr rfl fun g _ => ?_
    by_cases c : g = h
    · simp [pos', c, hh]
    · simp [pos', c]
  have key := orient_visit_le (pos := pos') (x := some x) (y := none) (v := some v) (by simp) (by simpa using hxv) (by simp)
  refine (card_le_card fun a ha => ?_).trans (key.trans (card_le_card fun a ha => ?_))
  · obtain ⟨h1, h2⟩ := mem_filter.1 ha
    rw [mem_orient] at h1 ⊢
    funext w
    cases w with
    | none => rw [d0, h2]; simp [pt]
    | some w =>
      rw [d1, h1, h2]
      by_cases c1 : w = x
      · subst c1; simp [pt, hxv]
      · by_cases c2 : w = v
        · subst c2; simp [pt, c1, hxv]
        · simp [pt, c1, c2, Ne.symm c1]
  · rw [mem_orient] at ha
    have h1 : sg a h = -1 := by rw [← d0, ha]; simp [pt]
    refine mem_filter.2 ⟨mem_orient.2 (funext fun w => ?_), h1⟩
    have h2 := congrFun ha (some w)
    rw [d1, h1] at h2
    by_cases c1 : w = x
    · subst c1; simp [pt] at h2; simpa using h2
    · simp [pt, c1, Ne.symm c1] at h2; simpa using h2

/-- **Closed walks.** `O(2x - 2v) ≤ O(0)` for every multigraph. -/
theorem orient_double_le (hxv : x ≠ v) : (orient pos ((2 : ℤ) • pt x - (2 : ℤ) • pt v)).card ≤ (orient pos (0 : V → ℤ)).card := by
  let H : Finset (Half E) := univ.filter fun h => pos h = x
  have cnt : ∀ (S : Finset (E → Bool)) (t : ℤ), ∑ a ∈ S, (H.filter fun h => sg a h = t).card = ∑ h ∈ H, (S.filter fun a => sg a h = t).card := fun S t => by
    simp only [card_filter]; exact sum_comm
  have tot : ∀ a, ((H.filter fun h => sg a h = 1).card : ℤ) + (H.filter fun h => sg a h = -1).card = H.card ∧
      ((H.filter fun h => sg a h = 1).card : ℤ) - (H.filter fun h => sg a h = -1).card = div pos a x := fun a => by
    have c1 : ∀ t : ℤ, ((H.filter fun h => sg a h = t).card : ℤ) = ∑ h ∈ H, if sg a h = t then (1 : ℤ) else 0 := fun t => by
      rw [card_filter, Nat.cast_sum]; exact sum_congr rfl fun h _ => by split_ifs <;> simp
    have c2 : (H.card : ℤ) = ∑ h ∈ H, (1 : ℤ) := by simp
    have c3 : div pos a x = ∑ h ∈ H, sg a h := rfl
    rw [c1, c1, c2, c3, ← sum_add_distrib, ← sum_sub_distrib]
    constructor <;> refine sum_congr rfl fun h _ => ?_ <;> rcases sg_cases a h with c | c <;> rw [c] <;> norm_num
  have p : ∀ a ∈ orient pos ((2 : ℤ) • pt x - (2 : ℤ) • pt v), 2 * (H.filter fun h => sg a h = 1).card = H.card + 2 := fun a ha => by
    obtain ⟨h1, h2⟩ := tot a
    rw [mem_orient.1 ha] at h2
    have : ((2 : ℤ) • pt x - (2 : ℤ) • pt v : V → ℤ) x = 2 := by simp [pt, hxv]
    rw [this] at h2; omega
  have q : ∀ a ∈ orient pos (0 : V → ℤ), 2 * (H.filter fun h => sg a h = -1).card = H.card := fun a ha => by
    obtain ⟨h1, h2⟩ := tot a
    rw [mem_orient.1 ha, Pi.zero_apply] at h2; omega
  have main : ∑ h ∈ H, ((orient pos ((2 : ℤ) • pt x - (2 : ℤ) • pt v)).filter fun a => sg a h = 1).card
      ≤ ∑ h ∈ H, ((orient pos (0 : V → ℤ)).filter fun a => sg a h = -1).card := sum_le_sum fun h hh => detach_le hxv (mem_filter.1 hh).2
  rw [← cnt, ← cnt] at main
  have m2 := Nat.mul_le_mul_left 2 main
  rw [mul_sum, mul_sum, sum_congr rfl p, sum_congr rfl q, sum_const, sum_const, smul_eq_mul, smul_eq_mul] at m2
  by_contra N
  push Not at N
  nlinarith [Nat.mul_le_mul_right H.card N.le]

lemma div_total (a : E → Bool) : ∑ v, div pos a v = 0 := by
  have h1 : ∑ v, div pos a v = ∑ h, sg a h := by
    simp only [div, sum_filter]; rw [sum_comm]; exact sum_congr rfl fun h _ => by simp
  have := sum_closed (π := id) (D := (univ : Finset (Half E))) ⟨fun _ _ => mem_univ _, fun _ _ => mem_univ _⟩ a
  rw [h1]; exact this

/-- Orientations with prescribed divergence at the vertices of `L` only. -/
def free_orient (pos : Half E → V) (L : Set V) (s : V → ℤ) : Finset (E → Bool) := univ.filter fun a => ∀ j ∈ L, div pos a j = s j

lemma mem_free {L : Set V} {s : V → ℤ} {a : E → Bool} : a ∈ free_orient pos L s ↔ ∀ j ∈ L, div pos a j = s j := by simp [free_orient]

/-- **The count behind the reflection**: outside `L` the divergence is free; then `N(-v - y) ≤ N(y - v)`. -/
theorem free_le {L : Set V} (hv : v ∈ L) (hy : y ∈ L) : (free_orient pos L (-pt v - pt y)).card ≤ (free_orient pos L (pt y - pt v)).card := by
  let pos' : Half E → Option V := fun g => if pos g ∈ L then some (pos g) else none
  have d1 : ∀ a, ∀ w ∈ L, div pos' a (some w) = div pos a w := fun a w hw => by
    simp only [div, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases c : pos g ∈ L
    · simp [pos', c]
    · have c' : pos g ≠ w := fun K => c (by rw [K]; exact hw)
      simp [pos', c, c']
  have d2 : ∀ a, ∀ w, w ∉ L → div pos' a (some w) = 0 := fun a w hw => by
    rw [div, sum_filter]
    refine sum_eq_zero fun g _ => ?_
    by_cases c : pos g ∈ L
    · have c' : pos g ≠ w := fun K => hw (by rw [← K]; exact c)
      simp [pos', c, c']
    · simp [pos', c]
  have d3 : ∀ a, div pos' a none = -∑ w, div pos' a (some w) := fun a => by
    have := div_total (pos := pos') a
    rw [Fintype.sum_option] at this; linarith
  -- both sides as numbers of orientations when everything outside `L` is one vertex
  have e : ∀ s : V → ℤ, (∀ w, w ∉ L → s w = 0) → free_orient pos L s = orient pos' (fun o => o.elim (-∑ w, s w) s) := fun s hs => by
    ext a
    rw [mem_free, mem_orient]
    constructor
    · intro h
      have h1 : ∀ w, div pos' a (some w) = s w := fun w => by
        by_cases c : w ∈ L
        · rw [d1 a w c, h w c]
        · rw [d2 a w c, hs w c]
      funext o
      cases o with
      | none => rw [d3, sum_congr rfl fun w _ => h1 w]; rfl
      | some w => exact h1 w
    · intro h
      exact fun j hj => by rw [← d1 a j hj, h]; rfl
  have out : ∀ u ∈ L, ∀ w, w ∉ L → pt u w = 0 := fun u hu w hw => pt_ne fun K => hw (K ▸ hu)
  have sp : ∀ u : V, ∑ w, pt u w = 1 := fun u => by simp [pt]
  rw [e _ fun w hw => by simp [out v hv w hw, out y hy w hw], e _ fun w hw => by simp [out v hv w hw, out y hy w hw]]
  have s1 : (fun o : Option V => o.elim (-∑ w, (-pt v - pt y : V → ℤ) w) (-pt v - pt y)) = -(pt (some y) + pt (some v) - (2 : ℤ) • pt none) := by
    funext o
    cases o with
    | none => simp [pt, sum_sub_distrib]
    | some w => simp [pt]; ring
  have s2 : (fun o : Option V => o.elim (-∑ w, (pt y - pt v : V → ℤ) w) (pt y - pt v)) = pt (some y) - pt (some v) := by
    funext o
    cases o with
    | none => simp [pt, sum_sub_distrib]
    | some w => simp [pt]
  rw [s1, s2, card_orient_neg]
  by_cases hvy : y = v
  · subst hvy
    have := orient_double_le (pos := pos') (x := none) (v := some y) (by simp)
    rw [sub_self]
    rw [← card_orient_neg] at this
    refine le_trans (le_of_eq ?_) this
    congr 2; rw [two_smul, two_smul]; abel
  · exact orient_visit_le (by simpa using hvy) (by simp) (by simp)

lemma free_neg (L : Set V) (s : V → ℤ) : (free_orient pos L (-s)).card = (free_orient pos L s).card := by
  refine card_nbij' (fun a e => !a e) (fun a e => !a e) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => by simp) (fun a _ => by simp)
  · refine mem_coe.2 (mem_free.2 fun j hj => ?_)
    rw [div_not, Pi.neg_apply, mem_free.1 (mem_coe.1 ha) j hj]; simp
  · refine mem_coe.2 (mem_free.2 fun j hj => ?_)
    rw [div_not, Pi.neg_apply, mem_free.1 (mem_coe.1 ha) j hj]; simp

end one_multigraph

/-! ## Folding -/

section fold
variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {θ : V → V} {L : Set V} {fs ft : E₀ → V}

/-- An end point on the first sheet (`false`) or on the second one. -/
def sheet (θ : V → V) (f : E₀ → V) (q : E₀ × Bool) : V := if q.2 then θ (f q.1) else f q.1

/-- The sum of the charges of two mirror images. -/
def foldSum (θ : V → V) (L : Set V) (s : V → ℤ) (v : V) : ℤ := if v ∈ L then s v + s (θ v) else if θ v = v then s v else 0

lemma pt_mirror (hθ : ∀ v, θ (θ v) = v) (u w : V) : pt (θ u) (θ w) = pt u w := by
  unfold pt
  by_cases h : w = u
  · subst h; simp
  · have : θ w ≠ θ u := fun K => h (by rw [← hθ w, K, hθ])
    simp [h, this]

/-- Orientations of a folded multigraph with all choices of the sheets: a product of two numbers of orientations. -/
lemma fold_count (hθ : ∀ v, θ (θ v) = v) (hL : ∀ v ∈ L, θ v ∉ L) (cover : ∀ v, θ v = v ∨ v ∈ L ∨ θ v ∈ L) (hs : ∀ e, fs e ∈ L ∨ θ (fs e) = fs e)
    (ht : ∀ e, ft e ∈ L ∨ θ (ft e) = ft e) {n : ℕ} (g : Fin n → E₀) (s : V → ℤ) :
    ∑ t : Fin n → Bool, (orient (posOf (sheet θ fs) (sheet θ ft) fun i => (g i, t i)) s).card
      = (orient (posOf fs ft g) (foldSum θ L s)).card * (free_orient (posOf fs ft g) L fun j => s j - s (θ j)).card := by
  -- one point `u` of the first sheet, seen from `j` in `L` and from its image
  have q1 : ∀ u, (u ∈ L ∨ θ u = u) → ∀ j ∈ L, pt u (θ j) = 0 := fun u hu j hj => pt_ne fun K => by
    rcases hu with h | h
    · exact hL j hj (K ▸ h)
    · rw [← K, hθ] at h; exact hL j hj (by rw [← h]; exact hj)
  have q2 : ∀ u, (u ∈ L ∨ θ u = u) → ∀ j ∈ L, pt (θ u) j = 0 := fun u hu j hj => by
    have := q1 u hu j hj
    rwa [← pt_mirror hθ, hθ] at this
  have K1 : ∀ e t a, ∀ j ∈ L, charge (sheet θ fs) (sheet θ ft) (e, t) a j + charge (sheet θ fs) (sheet θ ft) (e, t) a (θ j) = charge fs ft e a j := fun e t a j hj => by
    cases t <;> cases a <;> simp [charge, sheet, pt_mirror hθ, q1 _ (hs e) j hj, q1 _ (ht e) j hj, q2 _ (hs e) j hj, q2 _ (ht e) j hj]
  have K2 : ∀ e t a, ∀ j ∈ L, charge (sheet θ fs) (sheet θ ft) (e, t) a j - charge (sheet θ fs) (sheet θ ft) (e, t) a (θ j) = charge fs ft e (xor a t) j := fun e t a j hj => by
    cases t <;> cases a <;> simp [charge, sheet, pt_mirror hθ, q1 _ (hs e) j hj, q1 _ (ht e) j hj, q2 _ (hs e) j hj, q2 _ (ht e) j hj]
  have K3 : ∀ e t a, ∀ p, θ p = p → charge (sheet θ fs) (sheet θ ft) (e, t) a p = charge fs ft e a p := fun e t a p hp => by
    have m : ∀ u, pt (θ u) p = pt u p := fun u => by conv_lhs => rw [← hp, pt_mirror hθ]
    cases t <;> cases a <;> simp [charge, sheet, m]
  have K4 : ∀ e a, ∀ w, w ∉ L → θ w ≠ w → charge fs ft e a w = 0 := fun e a w h1 h2 => by
    have z : ∀ u, (u ∈ L ∨ θ u = u) → pt u w = 0 := fun u hu => pt_ne fun K => by
      rcases hu with h | h
      · exact h1 (K ▸ h)
      · exact h2 (by rw [K, h])
    cases a <;> simp [charge, z _ (hs e), z _ (ht e)]
  let D : (Fin n → Bool) → (Fin n → Bool) → V → ℤ := fun t a => div (posOf (sheet θ fs) (sheet θ ft) fun i => (g i, t i)) a
  have S1 : ∀ t a, ∀ j ∈ L, D t a j + D t a (θ j) = div (posOf fs ft g) a j := fun t a j hj => by
    simp only [D, div_eq_charge, Finset.sum_apply, ← sum_add_distrib]; exact sum_congr rfl fun i _ => K1 _ _ _ j hj
  have S2 : ∀ t a, ∀ j ∈ L, D t a j - D t a (θ j) = div (posOf fs ft g) (fun i => xor (a i) (t i)) j := fun t a j hj => by
    simp only [D, div_eq_charge, Finset.sum_apply, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => K2 _ _ _ j hj
  have S3 : ∀ t a, ∀ p, θ p = p → D t a p = div (posOf fs ft g) a p := fun t a p hp => by
    simp only [D, div_eq_charge, Finset.sum_apply]; exact sum_congr rfl fun i _ => K3 _ _ _ p hp
  have S4 : ∀ a, ∀ w, w ∉ L → θ w ≠ w → div (posOf fs ft g) a w = 0 := fun a w h1 h2 => by
    simp only [div_eq_charge, Finset.sum_apply]; exact sum_eq_zero fun i _ => K4 _ _ w h1 h2
  have iff : ∀ t a, D t a = s ↔ div (posOf fs ft g) a = foldSum θ L s ∧ ∀ j ∈ L, div (posOf fs ft g) (fun i => xor (a i) (t i)) j = s j - s (θ j) := fun t a => by
    constructor
    · intro h
      refine ⟨funext fun w => ?_, fun j hj => by rw [← S2 t a j hj, h]⟩
      unfold foldSum
      by_cases c1 : w ∈ L
      · simp only [c1, ite_true]; rw [← S1 t a w c1, h]
      · by_cases c2 : θ w = w
        · simp only [c1, c2, ite_true, ite_false]; rw [← S3 t a w c2, h]
        · simp only [c1, c2, ite_false]; exact S4 a w c1 c2
    · rintro ⟨h1, h2⟩
      have both : ∀ j ∈ L, D t a j = s j ∧ D t a (θ j) = s (θ j) := fun j hj => by
        have a1 := S1 t a j hj
        have a2 := S2 t a j hj
        rw [h1] at a1; rw [h2 j hj] at a2
        have : foldSum θ L s j = s j + s (θ j) := by simp [foldSum, hj]
        rw [this] at a1; constructor <;> omega
      funext w
      rcases cover w with c | c | c
      · rw [S3 t a w c, h1]; unfold foldSum
        by_cases c1 : w ∈ L
        · exact absurd (by rw [c]; exact c1) (hL w c1)
        · simp [c1, c]
      · exact (both w c).1
      · have := (both _ c).2; rwa [hθ] at this
  rw [← card_product, ← card_sigma]
  refine card_nbij' (fun q => (q.2, fun i => xor (q.2 i) (q.1 i))) (fun q => ⟨fun i => xor (q.1 i) (q.2 i), q.1⟩) (fun q hq => ?_) (fun q hq => ?_) (fun q _ => ?_) (fun q _ => ?_)
  · have h := (iff q.1 q.2).1 (mem_orient.1 (mem_sigma.1 (mem_coe.1 hq)).2)
    exact mem_coe.2 (mem_product.2 ⟨mem_orient.2 h.1, mem_free.2 h.2⟩)
  · obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hq)
    refine mem_coe.2 (mem_sigma.2 ⟨mem_univ _, mem_orient.2 ((iff _ _).2 ⟨mem_orient.1 h1, ?_⟩)⟩)
    have : (fun i => xor (q.1 i) (xor (q.1 i) (q.2 i))) = q.2 := funext fun i => by cases q.1 i <;> cases q.2 i <;> rfl
    rw [this]; exact mem_free.1 h2
  · obtain ⟨t, a⟩ := q
    simp only [Sigma.mk.injEq, heq_eq_eq, and_true]
    funext i; cases a i <;> cases t i <;> rfl
  · refine Prod.ext rfl (funext fun i => ?_)
    simp only; cases q.1 i <;> cases q.2 i <;> rfl

variable {b : E₀ → ℝ}

/-- Comparison of two sums over currents on the doubled graph through the counts on the folded multigraphs. -/
lemma fold_compare (hb : ∀ e, 0 ≤ b e) (hθ : ∀ v, θ (θ v) = v) (hL : ∀ v ∈ L, θ v ∉ L) (cover : ∀ v, θ v = v ∨ v ∈ L ∨ θ v ∈ L)
    (hs : ∀ e, fs e ∈ L ∨ θ (fs e) = fs e) (ht : ∀ e, ft e ∈ L ∨ θ (ft e) = ft e) {s s' : V → ℤ} (h1 : foldSum θ L s' = foldSum θ L s)
    (h2 : ∀ {n : ℕ} (g : Fin n → E₀), (free_orient (posOf fs ft g) L fun j => s' j - s' (θ j)).card ≤ (free_orient (posOf fs ft g) L fun j => s j - s (θ j)).card) :
    Zc (sheet θ fs) (sheet θ ft) (fun q : E₀ × Bool => b q.1) s' ≤ Zc (sheet θ fs) (sheet θ ft) (fun q : E₀ × Bool => b q.1) s := by
  have e : ∀ (r : V → ℤ) n, ∑ f : Fin n → E₀ × Bool, wt (fun q : E₀ × Bool => b q.1) f * ((orient (posOf (sheet θ fs) (sheet θ ft) f) r).card : ℝ)
      = ∑ g : Fin n → E₀, wt b g * ((∑ t : Fin n → Bool, (orient (posOf (sheet θ fs) (sheet θ ft) fun i => (g i, t i)) r).card : ℕ) : ℝ) := fun r n => by
    rw [← Equiv.sum_comp (Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => E₀) (fun _ => Bool)).symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun g _ => ?_
    rw [Nat.cast_sum, mul_sum]; rfl
  refine Summable.tsum_le_tsum (fun n => ?_) (summable_total fun _ f => orient_le f s') (summable_total fun _ f => orient_le f s)
  rw [e, e]
  refine sum_le_sum fun g _ => mul_le_mul_of_nonneg_left ?_ (wt_nonneg hb g)
  rw [fold_count hθ hL cover hs ht g s', fold_count hθ hL cover hs ht g s, h1]
  exact_mod_cast Nat.mul_le_mul_left _ (h2 g)

/-- Two graphs with the same energy have the same means. -/
lemma same_energy {E₁ : Type*} [Fintype E₁] {src tgt : E₀ → V} {src' tgt' : E₁ → V} {b' : E₁ → ℝ}
    (h : ∀ ψ : V → ℝ, ∑ e, b e * Real.cos (ψ (src e) - ψ (tgt e)) = ∑ e, b' e * Real.cos (ψ (src' e) - ψ (tgt' e))) (s : V → ℤ) :
    corr src tgt b s = corr src' tgt' b' s := by
  have h1 : ∀ s, spinZ src tgt b s = spinZ src' tgt' b' s := fun s => by unfold spinZ; simp only [h]
  have : ((corr src tgt b s : ℝ) : ℂ) = corr src' tgt' b' s := by rw [corr_eq_mean, corr_eq_mean, h1, h1]
  exact_mod_cast this

end fold

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ}

/-- **Reflection (Lemma 2.1, planes through vertices).** `θ` is a reflection of the graph, `L` the vertices strictly on one side of the plane; the vertices of the plane
are fixed; `ε` maps the edges to their mirror images, with equal couplings; no edge crosses the plane. For `v`, `y` in `L`:
(ii) `<p_X p_O p*_v p*_y> ≤ <p_X p_O p*_v p*_{θ y}>` if `X`, `O` lie on the plane or are mirror images; (i) `G(v, θ y) ≤ G(v, y)`. -/
theorem reflection (hb : ∀ e, 0 ≤ b e) {θ : V → V} (hθ : ∀ v, θ (θ v) = v) {L : Set V} (hL : ∀ v ∈ L, θ v ∉ L) (cover : ∀ v, θ v = v ∨ v ∈ L ∨ θ v ∈ L)
    (ε : E₀ ≃ E₀) (hε : ∀ e, b (ε e) = b e ∧ (src (ε e) = θ (src e) ∧ tgt (ε e) = θ (tgt e) ∨ src (ε e) = θ (tgt e) ∧ tgt (ε e) = θ (src e)))
    (side : ∀ e, (src e ∈ L ∨ θ (src e) = src e) ∧ (tgt e ∈ L ∨ θ (tgt e) = tgt e) ∨ (θ (src e) ∈ L ∨ θ (src e) = src e) ∧ (θ (tgt e) ∈ L ∨ θ (tgt e) = tgt e))
    {v y : V} (hv : v ∈ L) (hy : y ∈ L) :
    (∀ X O : V, (θ X = X ∧ θ O = O ∨ θ X = O) → corr src tgt b (pt X + pt O - pt v - pt y) ≤ corr src tgt b (pt X + pt O - pt v - pt (θ y))) ∧
      corr src tgt b (pt v - pt (θ y)) ≤ corr src tgt b (pt v - pt y) := by
  let P : E₀ → Prop := fun e => (src e ∈ L ∨ θ (src e) = src e) ∧ (tgt e ∈ L ∨ θ (tgt e) = tgt e)
  let fs : E₀ → V := fun e => if P e then src e else θ (src e)
  let ft : E₀ → V := fun e => if P e then tgt e else θ (tgt e)
  have cs : ∀ e, fs e ∈ L ∨ θ (fs e) = fs e := fun e => by
    by_cases h : P e
    · simp only [fs, h, ite_true]; exact h.1
    · simp only [fs, h, ite_false]
      exact ((side e).resolve_left h).1.imp id fun K => by rw [hθ, K]
  have ct : ∀ e, ft e ∈ L ∨ θ (ft e) = ft e := fun e => by
    by_cases h : P e
    · simp only [ft, h, ite_true]; exact h.2
    · simp only [ft, h, ite_false]
      exact ((side e).resolve_left h).2.imp id fun K => by rw [hθ, K]
  let b' : E₀ → ℝ := fun e => b e / 2
  have hb' : ∀ e, 0 ≤ b' e := fun e => div_nonneg (hb e) (by norm_num)
  have en : ∀ ψ : V → ℝ, ∑ e, b e * Real.cos (ψ (src e) - ψ (tgt e))
      = ∑ q : E₀ × Bool, b' q.1 * Real.cos (ψ (sheet θ fs q) - ψ (sheet θ ft q)) := fun ψ => by
    have m : ∑ e, b e * Real.cos (ψ (θ (src e)) - ψ (θ (tgt e))) = ∑ e, b e * Real.cos (ψ (src e) - ψ (tgt e)) := by
      rw [← Equiv.sum_comp ε fun e => b e * Real.cos (ψ (src e) - ψ (tgt e))]
      refine sum_congr rfl fun e _ => ?_
      obtain ⟨h1, h2 | h2⟩ := hε e
      · rw [h1, h2.1, h2.2]
      · rw [h1, h2.1, h2.2, ← Real.cos_neg, neg_sub]
    rw [Fintype.sum_prod_type]
    have : ∀ e, ∑ t : Bool, b' e * Real.cos (ψ (sheet θ fs (e, t)) - ψ (sheet θ ft (e, t)))
        = b e / 2 * Real.cos (ψ (θ (src e)) - ψ (θ (tgt e))) + b e / 2 * Real.cos (ψ (src e) - ψ (tgt e)) := fun e => by
      rw [Fintype.sum_bool]
      by_cases h : P e
      · simp [sheet, fs, ft, h, b']
      · simp [sheet, fs, ft, h, b', hθ]; ring
    simp only [this]
    rw [sum_add_distrib]
    have h2 : ∀ F : E₀ → ℝ, ∑ e, b e / 2 * F e = (∑ e, b e * F e) / 2 := fun F => by rw [sum_div]; exact sum_congr rfl fun e _ => by ring
    rw [h2, h2, m]; ring
  have z0 := Zc_zero_pos (src := sheet θ fs) (tgt := sheet θ ft) (b := fun q : E₀ × Bool => b' q.1) fun q => hb' q.1
  -- the points `v`, `y`, and their images, seen from `L`
  have vL : ∀ u ∈ L, ∀ j ∈ L, pt u (θ j) = 0 := fun u hu j hj => pt_ne fun K => hL j hj (K ▸ hu)
  have vL' : ∀ u ∈ L, ∀ j ∈ L, pt (θ u) j = 0 := fun u hu j hj => pt_ne fun K => hL u hu (K ▸ hj)
  have vP : ∀ u ∈ L, ∀ p, θ p = p → pt u p = 0 ∧ pt (θ u) p = 0 := fun u hu p hp => by
    refine ⟨pt_ne fun K => ?_, pt_ne fun K => ?_⟩
    · rw [K] at hp; exact hL u hu (by rw [hp]; exact hu)
    · rw [K, hθ] at hp; exact hL u hu (by rw [← hp]; exact hu)
  refine ⟨fun X O hXO => ?_, ?_⟩
  · rw [same_energy en, same_energy en]
    unfold corr
    refine div_le_div_of_nonneg_right (fold_compare hb' hθ hL cover cs ct (funext fun w => ?_) fun g => ?_) z0.le
    · unfold foldSum
      by_cases c1 : w ∈ L
      · simp only [c1, ite_true, Pi.sub_apply, Pi.add_apply, pt_mirror hθ, vL' y hy w c1, vL y hy w c1]; ring
      · by_cases c2 : θ w = w
        · simp only [c1, c2, ite_true, ite_false, Pi.sub_apply, Pi.add_apply, (vP y hy w c2).1, (vP y hy w c2).2]
        · simp only [c1, c2, ite_false]
    · have sym : ∀ j, (pt X + pt O : V → ℤ) (θ j) = (pt X + pt O : V → ℤ) j := fun j => by
        have k : ∀ u, pt u (θ j) = pt (θ u) j := fun u => by rw [← pt_mirror hθ (θ u), hθ]
        rcases hXO with ⟨h1, h2⟩ | h
        · rw [Pi.add_apply, Pi.add_apply, k, k, h1, h2]
        · rw [Pi.add_apply, Pi.add_apply, k, k, h, ← h, hθ, add_comm]
      have e1 : free_orient (posOf fs ft g) L (fun j => (pt X + pt O - pt v - pt y : V → ℤ) j - (pt X + pt O - pt v - pt y : V → ℤ) (θ j)) = free_orient (posOf fs ft g) L (-pt v - pt y) := by
        ext a
        rw [mem_free, mem_free]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        have := sym j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, vL v hv j hj, vL y hy j hj] at this ⊢
        rw [this]; constructor <;> intro K <;> rw [K] <;> ring
      have e2 : free_orient (posOf fs ft g) L (fun j => (pt X + pt O - pt v - pt (θ y) : V → ℤ) j - (pt X + pt O - pt v - pt (θ y) : V → ℤ) (θ j)) = free_orient (posOf fs ft g) L (pt y - pt v) := by
        ext a
        rw [mem_free, mem_free]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        have := sym j
        simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, vL v hv j hj, vL' y hy j hj, pt_mirror hθ] at this ⊢
        rw [this]; constructor <;> intro K <;> rw [K] <;> ring
      rw [e1, e2]; exact free_le hv hy
  · rw [same_energy en, same_energy en]
    unfold corr
    refine div_le_div_of_nonneg_right (fold_compare hb' hθ hL cover cs ct (funext fun w => ?_) fun g => ?_) z0.le
    · unfold foldSum
      by_cases c1 : w ∈ L
      · simp only [c1, ite_true, Pi.sub_apply, Pi.add_apply, pt_mirror hθ, vL' y hy w c1, vL y hy w c1]; ring
      · by_cases c2 : θ w = w
        · simp only [c1, c2, ite_true, ite_false, Pi.sub_apply, Pi.add_apply, (vP y hy w c2).1, (vP y hy w c2).2]
        · simp only [c1, c2, ite_false]
    · have e1 : free_orient (posOf fs ft g) L (fun j => (pt v - pt (θ y) : V → ℤ) j - (pt v - pt (θ y) : V → ℤ) (θ j)) = free_orient (posOf fs ft g) L (-(-pt v - pt y)) := by
        ext a
        rw [mem_free, mem_free]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        simp only [Pi.sub_apply, Pi.neg_apply, vL v hv j hj, vL' y hy j hj, pt_mirror hθ]
        constructor <;> intro K <;> rw [K] <;> ring
      have e2 : free_orient (posOf fs ft g) L (fun j => (pt v - pt y : V → ℤ) j - (pt v - pt y : V → ℤ) (θ j)) = free_orient (posOf fs ft g) L (-(pt y - pt v)) := by
        ext a
        rw [mem_free, mem_free]
        refine forall_congr' fun j => forall_congr' fun hj => ?_
        simp only [Pi.sub_apply, Pi.neg_apply, vL v hv j hj, vL y hy j hj]
        constructor <;> intro K <;> rw [K] <;> ring
      rw [e1, e2, free_neg, free_neg]; exact free_le hv hy

end

end RotatorCurrents
