/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Convolve

/-! # Lemma 3.1 (i), continued: the sum over a walk and over the rest with its local time -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

section one_multigraph
variable {V E : Type*} [Fintype E] {pos : Half E → V} {U : Set V} {π : Half E → Half E} {s : V → ℤ} {x y : V}

/-- Number of visits of a walk; the vertices of `U`, where nothing is matched, do not count. -/
def time (pos : Half E → V) (U : Set V) (v : V) : ℕ := if v ∈ U then 0 else half pos v

/-- The set of vertices that the strand from `x` visits. -/
def walkRange (pos : Half E → V) (π : Half E → Half E) (x : V) : Finset V := (strands pos π x).image pos

/-- The strand from `x` ends at `y`, and its range has the property `Q`. -/
def EndsWith (pos : Half E → V) (π : Half E → Half E) (x y : V) (Q : Finset V → Prop) : Prop := EndsAt pos π x y ∧ Q (walkRange pos π x)

lemma walkRange_eq {D : Finset E} (hD : trace pos π x = D) : walkRange pos π x = verts (pos ∘ lift (Subtype.val : {e // e ∈ D} → E)) := by
  have st : ∀ k : Half E, k ∈ strands pos π x ↔ k.1 ∈ D := fun k => by
    rw [← hD, trace, mem_filter, strands, mem_filter, mem_filter]
    simp only [mem_univ, true_and]
    constructor
    · rintro ⟨h, h1, h2, h3⟩; exact ⟨h, h1, h2, mem_cls.1 (mem_cls_edge.2 (mem_cls.2 h3))⟩
    · rintro ⟨h, h1, h2, h3⟩; exact ⟨h, h1, h2, mem_cls.1 (mem_cls_edge.1 (mem_cls.2 h3))⟩
  ext v
  simp only [walkRange, verts, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, rfl⟩; exact ⟨(⟨k.1, (st k).1 hk⟩, k.2), rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨lift Subtype.val k, (st _).2 k.1.2, rfl⟩

/-- One walk and the rest, summed over the sets of edges of the walk. -/
theorem card_walk_split (hx : x ∉ U) (sx : s x = 1) (hy : y ∈ U ∨ s y = -1) (Q : Finset V → Prop) :
    ((cfg pos U s).filter fun c => EndsWith pos c.2 x y Q).card
      = ∑ D : Finset E, (if Q (verts (pos ∘ lift (Subtype.val : {e // e ∈ D} → E))) then (walks (pos ∘ lift (Subtype.val : {e // e ∈ D} → E)) U x y).card else 0)
        * (cfg (pos ∘ lift (Subtype.val : {e // ¬e ∈ D} → E)) U (s - pt x + pt y)).card := by
  rw [card_eq_sum_card_fiberwise (f := fun c => trace pos c.2 x) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  refine sum_congr rfl fun D _ => ?_
  rw [filter_filter]
  by_cases q : Q (verts (pos ∘ lift (Subtype.val : {e // e ∈ D} → E)))
  · simp only [q, ite_true]
    have h1 := card_split (pos := pos) (U := U) (s := s) (x := x) (y := y) (fun e => e ∈ D) hx sx hy
    refine Eq.trans ?_ (h1.trans ?_)
    · congr 1
      ext c; simp only [mem_filter]
      constructor
      · rintro ⟨h1, ⟨h2, _⟩, h4⟩; exact ⟨h1, h2, fun e => by rw [h4]⟩
      · rintro ⟨h1, h2, h3⟩
        have h4 : trace pos c.2 x = D := by ext e; exact (h3 e).symm
        exact ⟨h1, ⟨h2, by rw [walkRange_eq h4]; exact q⟩, h4⟩
    · congr!
  · simp only [q, ite_false, zero_mul, card_eq_zero]
    refine filter_eq_empty_iff.2 fun c _ ⟨⟨_, h2⟩, h3⟩ => q ?_
    rwa [walkRange_eq h3] at h2

variable [Fintype V]

lemma choicesOff_half (hs : ∀ v, v ∉ U → (s v).natAbs ≤ 1) {a : E → Bool} (ha : div pos a = s) :
    choicesOff pos U s = ∏ v with v ∉ U, (half pos v)! := by
  refine prod_congr rfl fun v hv => ?_
  have h1 := hs v (mem_filter.1 hv).2
  rw [choices_small h1 ⟨a, ha⟩]
  have h2 := side_deg (pos := pos) (a := a) (v := v)
  have h3 := side_div (pos := pos) (a := a) (v := v)
  rw [ha] at h3
  congr 1; unfold half; omega

lemma unit_charge (x y v : V) (_ : x ≠ y) : ((pt x - pt y : V → ℤ) v).natAbs ≤ 1 := by
  simp only [Pi.sub_apply, pt]; split_ifs with h1 h2 <;> simp

lemma walks_le (hxy : x ≠ y) : ((walks pos U x y).card : ℝ) ≤ (orient pos (pt x - pt y)).card * ∏ v, ((time pos U v)! : ℝ) := by
  have h1 : (walks pos U x y).card ≤ (cfg pos U (pt x - pt y)).card := card_filter_le _ _
  rw [card_cfg] at h1
  by_cases h : (orient pos (pt x - pt y)).card = 0
  · rw [h, zero_mul] at h1
    rw [h, Nat.le_zero.1 h1]; simp
  · obtain ⟨a, ha⟩ := card_ne_zero.1 h
    rw [choicesOff_half (fun v _ => unit_charge x y v hxy) (mem_orient.1 ha), prod_filter] at h1
    have h2 : ∏ v, (if v ∉ U then (half pos v)! else 1) = ∏ v, (time pos U v)! := prod_congr rfl fun v _ => by
      unfold time; by_cases hv : v ∈ U <;> simp [hv]
    rw [h2] at h1
    exact_mod_cast h1

lemma loc_time (k K T : V → ℕ) : loc k (K + T) * ∏ v, ((T v)! : ℝ) ≤ 1 := by
  unfold loc
  rw [← prod_mul_distrib]
  refine prod_le_one₀ (fun v _ => by positivity) fun v _ => ?_
  rw [div_mul_eq_mul_div, div_le_one (by positivity), Pi.add_apply]
  exact_mod_cast (Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add (k v) (T v))).trans (Nat.factorial_le (by omega))

/-- The number of matchings of the whole is the one of the rest times the factor of the local time. -/
lemma weight_split (p : E → Prop) (hx : x ∉ U) (hxy : x ≠ y) (sx : s x = 1) (hy : y ∈ U ∨ s y = -1) (hs : ∀ v, v ∉ U → (s v).natAbs ≤ 1) {K : V → ℕ}
    (hK : ∀ v ∈ U, K v = 0) :
    ((walks (pos ∘ lift (Subtype.val : {e // p e} → E)) U x y).card : ℝ) * (cfg (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) U (s - pt x + pt y)).card
        / choicesOff pos U s * loc (half pos) K
      = (walks (pos ∘ lift (Subtype.val : {e // p e} → E)) U x y).card
        * ((orient (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (s - pt x + pt y)).card
          * loc (half (pos ∘ lift (Subtype.val : {e // ¬p e} → E))) (K + time (pos ∘ lift (Subtype.val : {e // p e} → E)) U)) := by
  by_cases w : (walks (pos ∘ lift (Subtype.val : {e // p e} → E)) U x y).card = 0
  · simp [w]
  by_cases o : (orient (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (s - pt x + pt y)).card = 0
  · simp [card_cfg, o]
  obtain ⟨⟨a₁, π₁⟩, hc⟩ := card_ne_zero.1 w
  obtain ⟨a₂, h2⟩ := card_ne_zero.1 o
  have d1 : div _ a₁ = _ := (mem_cfg.1 (mem_filter.1 hc).1).2
  have d2 := mem_orient.1 h2
  have ds := deg_split (pos := pos) p
  have hy' : ∀ v, v ∉ U → v = y → s y = -1 := fun v hv h => hy.resolve_left (h ▸ hv)
  have D : div pos (joinA p a₁ a₂) = s := by
    have A1 : joinA p a₁ a₂ ∘ Subtype.val = a₁ := funext fun e => by simp [joinA, e.2]
    have A2 : joinA p a₁ a₂ ∘ Subtype.val = a₂ := funext fun e => by simp [joinA, e.2]
    rw [div_split p, A1, A2, d1, d2]; abel
  have r : ∀ v, v ∉ U → ((s - pt x + pt y : V → ℤ) v).natAbs ≤ 1 ∧ ((pt x - pt y : V → ℤ) v = 0 ∨ (s - pt x + pt y : V → ℤ) v = 0) := fun v hv => by
    by_cases c1 : v = x
    · subst c1; simp [pt, hxy, sx]
    by_cases c2 : v = y
    · have := hy' v hv c2
      subst c2; simp [pt, c1, this]
    · simpa [pt, c1, c2] using hs v hv
  have add : ∀ v, v ∉ U → half pos v = half (pos ∘ lift (Subtype.val : {e // p e} → E)) v + half (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) v := fun v hv => by
    have e1 := side_deg (pos := pos ∘ lift (Subtype.val : {e // p e} → E)) (a := a₁) (v := v)
    have e2 := side_div (pos := pos ∘ lift (Subtype.val : {e // p e} → E)) (a := a₁) (v := v)
    have e3 := side_deg (pos := pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (a := a₂) (v := v)
    have e4 := side_div (pos := pos ∘ lift (Subtype.val : {e // ¬p e} → E)) (a := a₂) (v := v)
    have e5 := ds v
    have e6 := (r v hv).2
    rw [d1] at e2; rw [d2] at e4
    unfold half
    rcases e6 with e6 | e6
    · rw [e6] at e2; omega
    · rw [e6] at e4; omega
  rw [card_cfg, choicesOff_half hs D, choicesOff_half (fun v hv => (r v hv).1) d2]
  have key : ((∏ v with v ∉ U, (half (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) v)! : ℕ) : ℝ) / ((∏ v with v ∉ U, (half pos v)! : ℕ) : ℝ) * loc (half pos) K
      = loc (half (pos ∘ lift (Subtype.val : {e // ¬p e} → E))) (K + time (pos ∘ lift (Subtype.val : {e // p e} → E)) U) := by
    unfold loc
    rw [Nat.cast_prod, Nat.cast_prod, prod_filter, prod_filter, ← prod_div_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun v _ => ?_
    by_cases hv : v ∈ U
    · have t0 : time (pos ∘ lift (Subtype.val : {e // p e} → E)) U v = 0 := by simp [time, hv]
      rw [Pi.add_apply, hK v hv, t0]
      simp only [hv, not_true_eq_false, ite_false, add_zero]
      rw [div_self (by positivity), div_self (by positivity), div_self (by positivity), mul_one]
    · have t0 : time (pos ∘ lift (Subtype.val : {e // p e} → E)) U v = half (pos ∘ lift (Subtype.val : {e // p e} → E)) v := by simp [time, hv]
      have t1 : half pos v + K v = half (pos ∘ lift (Subtype.val : {e // ¬p e} → E)) v + (K v + half (pos ∘ lift (Subtype.val : {e // p e} → E)) v) := by
        rw [add v hv]; omega
      rw [Pi.add_apply, t0, t1]
      simp only [hv, not_false_eq_true, ite_true]
      have : ((half pos v)! : ℝ) ≠ 0 := by positivity
      field_simp
  rw [← key]; push_cast; ring

end one_multigraph

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] {src tgt : E₀ → V} {b : E₀ → ℝ} {U : Set V} {s : V → ℤ} {x y : V}

/-- Positions of the half-edges of a multigraph with any set of labels. -/
def posG (src tgt : E₀ → V) {ι : Type*} (f : ι → E₀) : Half ι → V := fun h => if h.2 then tgt (f h.1) else src (f h.1)

/-- Weight of a walk with the edges `g₁` (range with the property `Q`) and the rest `g₂` with divergence `s'` and the local time of the walk. -/
def walkJoint (src tgt : E₀ → V) (U : Set V) (x y : V) (K : V → ℕ) (Q : Finset V → Prop) (s' : V → ℤ) : Joint E₀ := fun _ _ _ _ g₁ g₂ =>
  (if Q (verts (posG src tgt g₁)) then ((walks (posG src tgt g₁) U x y).card : ℝ) else 0)
    * (((orient (posG src tgt g₂) s').card : ℝ) * loc (half (posG src tgt g₂)) (K + time (posG src tgt g₁) U))

lemma walkJoint_nameless (K : V → ℕ) (Q : Finset V → Prop) (s' : V → ℤ) : Nameless (walkJoint src tgt U x y K Q s') := fun {ι κ ι' κ'} _ _ _ _ e₁ e₂ g₁ g₂ => by
  have p1 : posG src tgt (g₁ ∘ e₁) = posG src tgt g₁ ∘ lift e₁ := rfl
  have p2 : posG src tgt (g₂ ∘ e₂) = posG src tgt g₂ ∘ lift e₂ := rfl
  have t1 : time (posG src tgt g₁ ∘ lift e₁) U = time (posG src tgt g₁) U := funext fun v => by unfold time; rw [half_rename]
  unfold walkJoint
  rw [p1, p2, verts_rename, walks_rename, orient_rename, half_rename, t1]

lemma walkJoint_bound (hxy : x ≠ y) (K : V → ℕ) (Q : Finset V → Prop) (s' : V → ℤ) (k m : ℕ) (g₁ : Fin k → E₀) (g₂ : Fin m → E₀) :
    |walkJoint src tgt U x y K Q s' (Fin k) (Fin m) g₁ g₂| ≤ 1 * 2 ^ k * 2 ^ m := by
  have o1 := orient_le (src := src) (tgt := tgt) g₁ (pt x - pt y)
  have o2 := orient_le (src := src) (tgt := tgt) g₂ s'
  rw [Nat.abs_cast] at o1 o2
  have w := walks_le (pos := posG src tgt g₁) (U := U) hxy
  have l := loc_time (half (posG src tgt g₂)) K (time (posG src tgt g₁) U)
  have l0 := loc_nonneg (half (posG src tgt g₂)) (K + time (posG src tgt g₁) U)
  have w' : (if Q (verts (posG src tgt g₁)) then ((walks (posG src tgt g₁) U x y).card : ℝ) else 0) ≤ (walks (posG src tgt g₁) U x y).card := by
    split_ifs <;> simp
  have w0 : (0 : ℝ) ≤ if Q (verts (posG src tgt g₁)) then ((walks (posG src tgt g₁) U x y).card : ℝ) else 0 := by split_ifs <;> positivity
  unfold walkJoint
  rw [abs_of_nonneg (by positivity), one_mul]
  set T : ℝ := ∏ v, ((time (posG src tgt g₁) U v)! : ℝ)
  set L : ℝ := loc (half (posG src tgt g₂)) (K + time (posG src tgt g₁) U)
  have T0 : 0 ≤ T := prod_nonneg fun _ _ => by positivity
  calc _ ≤ ((orient (posG src tgt g₁) (pt x - pt y)).card * T) * (((orient (posG src tgt g₂) s').card : ℝ) * L) :=
        mul_le_mul_of_nonneg_right (w'.trans w) (by positivity)
    _ = ((orient (posG src tgt g₁) (pt x - pt y)).card * ((orient (posG src tgt g₂) s').card : ℝ)) * (L * T) := by ring
    _ ≤ ((orient (posG src tgt g₁) (pt x - pt y)).card * ((orient (posG src tgt g₂) s').card : ℝ)) * 1 := mul_le_mul_of_nonneg_left l (by positivity)
    _ ≤ 2 ^ k * 2 ^ m := by rw [mul_one]; exact mul_le_mul o1 o2 (by positivity) (by positivity)

/-- The sum over the walk and the rest, over all multigraphs and all sets of edges for the walk. -/
lemma walkJoint_total (hxy : x ≠ y) (K : V → ℕ) (Q : Finset V → Prop) (s' : V → ℤ) :
    total b (fun n f => ∑ D : Finset (Fin n), walkJoint src tgt U x y K Q s' {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val))
      = total b fun _ g => (if Q (verts (posOf src tgt g)) then ((walks (posOf src tgt g) U x y).card : ℝ) else 0) * ZK src tgt b (K + time (posOf src tgt g) U) s' := by
  refine (convolution (b := b) (walkJoint_nameless K Q s') (walkJoint_bound hxy K Q s')).trans (tsum_congr fun k => sum_congr rfl fun g _ => ?_)
  beta_reduce
  congr 1
  exact total_smul _ _

lemma walkJoint_fine (hxy : x ≠ y) (K : V → ℕ) (Q : Finset V → Prop) (s' : V → ℤ) :
    Fine b fun n f => ∑ D : Finset (Fin n), walkJoint src tgt U x y K Q s' {e // e ∈ D} {e // ¬e ∈ D} (f ∘ Subtype.val) (f ∘ Subtype.val) :=
  convolution_fine (walkJoint_nameless K Q s') (walkJoint_bound hxy K Q s')

/-- **Lemma 3.1 (i), summed.** All currents of divergence `s` whose strand from `x` ends at `y` and has a range with the property `Q`: first the sum over the walk
(its edges `g`), then the sum over the rest with the local time of the walk. A local time `K` may be given before. -/
theorem walk_split (hx : x ∉ U) (sx : s x = 1) (hy : y ∈ U ∨ s y = -1) (hs : ∀ v, v ∉ U → (s v).natAbs ≤ 1) {K : V → ℕ} (hK : ∀ v ∈ U, K v = 0)
    (Q : Finset V → Prop) :
    total b (fun _ f => (((cfg (posOf src tgt f) U s).filter fun c => EndsWith (posOf src tgt f) c.2 x y Q).card : ℝ)
        / choicesOff (posOf src tgt f) U s * loc (half (posOf src tgt f)) K)
      = total b fun _ g => (if Q (verts (posOf src tgt g)) then ((walks (posOf src tgt g) U x y).card : ℝ) else 0)
          * ZK src tgt b (K + time (posOf src tgt g) U) (s - pt x + pt y) := by
  have hxy : x ≠ y := by
    rintro rfl
    rcases hy with h | h
    · exact hx h
    · rw [sx] at h; norm_num at h
  refine Eq.trans ?_ (walkJoint_total hxy K Q _)
  refine tsum_congr fun n => sum_congr rfl fun f _ => ?_
  beta_reduce
  congr 1
  rw [card_walk_split hx sx hy Q, Nat.cast_sum, sum_div, sum_mul]
  refine sum_congr rfl fun D _ => ?_
  have := weight_split (pos := posOf src tgt f) (fun e => e ∈ D) hx hxy sx hy hs hK
  unfold walkJoint
  have p1 : posG src tgt (f ∘ (Subtype.val : {e // e ∈ D} → Fin n)) = posOf src tgt f ∘ lift Subtype.val := rfl
  have p2 : posG src tgt (f ∘ (Subtype.val : {e // ¬e ∈ D} → Fin n)) = posOf src tgt f ∘ lift Subtype.val := rfl
  rw [p1, p2]
  by_cases q : Q (verts (posOf src tgt f ∘ lift (Subtype.val : {e // e ∈ D} → Fin n)))
  · simp only [q, ite_true]
    push_cast
    convert this
  · simp only [q, ite_false]; simp

/-- With the charges `x - y` only, the strand from `x` ends at `y`. -/
lemma ends_auto {E : Type*} [Fintype E] {pos : Half E → V} (hx : x ∉ U) (hxy : x ≠ y) {c : (E → Bool) × (Half E → Half E)} (hc : c ∈ cfg pos U (pt x - pt y))
    (hU : ∀ v ∈ U, v = y) : EndsAt pos c.2 x y := by
  obtain ⟨hπ, hs⟩ := mem_cfg.1 hc
  obtain ⟨h, h1, h2, h3, h4⟩ := free_one hπ hx (Or.inl (by rw [hs]; simp [pt, hxy]))
  obtain ⟨g, g1, g2, g3, -⟩ := exists_end hπ.toPairing h2
  refine ⟨h, g, h1, h2, ?_, g1, g3, g2⟩
  by_contra K
  have c1 : pos g ≠ x := fun H => g3 (h4 g H g1)
  exact free_none hπ (v := pos g) (fun H => K (hU _ H)) (by rw [hs]; simp [pt, K, c1]) rfl g1

/-- The law of the walk: `Z_{x-y} P(range in Q)` is a sum over walks of the weight with the local time. -/
theorem walk_law (hb : ∀ e, 0 ≤ b e) (hx : x ∉ U) (hxy : x ≠ y) (hU : ∀ v ∈ U, v = y) (Q : Finset V → Prop) :
    Zc src tgt b (pt x - pt y) * prob src tgt b U (pt x - pt y) (fun _ pos π => Q (walkRange pos π x))
      = total b fun _ g => (if Q (verts (posOf src tgt g)) then ((walks (posOf src tgt g) U x y).card : ℝ) else 0) * ZK src tgt b (time (posOf src tgt g) U) 0 := by
  have h1 := walk_split (src := src) (tgt := tgt) (b := b) (U := U) (s := pt x - pt y) (x := x) (y := y) hx (by simp [pt, hxy])
    (Or.inr (by simp [pt, hxy.symm])) (fun v _ => unit_charge x y v hxy) (K := 0) (fun _ _ => rfl) Q
  rw [show (pt x - pt y - pt x + pt y : V → ℤ) = 0 by abel] at h1
  simp only [zero_add, loc_zero, mul_one] at h1
  rw [← h1, Zc_mul_prob hb]
  refine tsum_congr fun n => sum_congr rfl fun f _ => ?_
  beta_reduce
  congr 4
  ext c; simp only [mem_filter]
  exact ⟨fun ⟨h, q⟩ => ⟨h, ends_auto hx hxy h hU, q⟩, fun ⟨h, _, q⟩ => ⟨h, q⟩⟩

end

end RotatorCurrents
