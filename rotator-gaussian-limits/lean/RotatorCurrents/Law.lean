/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Product

/-! # Two orientations of one multigraph: Proposition 4.2 (a), (b) and Lemma 5.2 (i) to (iv)

A multigraph has two independent uniform orientations `a₀` (divergence `s₀`) and `a` (divergence `s`), and `a` is matched uniformly. For `s₀ = s = x - o` this is
the current `x - o` together with an independent current without sources. For `s₀ = X + O - 2v`, `s = X - O` it is the sum `a` of two independent currents
`X → v` and `v → O`. -/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

variable {V E₀ : Type*} [Fintype V] [Fintype E₀] (src tgt : E₀ → V) (b : E₀ → ℝ)

/-- Probability of an event of the matched orientation `a` under the law with two orientations: a multigraph `S` has the weight
`u(S) O_S(s₀) O_S(s)`, and given `S` the pair (`a`, matching) is uniform. -/
def prob₂ (s₀ s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) : ℝ :=
  total b (fun n f => ((orient (posOf src tgt f) s₀).card : ℝ) *
      ((((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s))
    / total b fun _ f => ((orient (posOf src tgt f) s₀).card : ℝ) * (orient (posOf src tgt f) s).card

variable {src tgt b}

lemma out_not {E : Type*} (a : E → Bool) (h : Half E) : out (fun e => !a e) h = !out a h := by
  show (h.2 == !a h.1) = !(h.2 == a h.1)
  cases h.2 <;> cases a h.1 <;> rfl

lemma sg_compl {E : Type*} (a : E → Bool) (h : Half E) : sg (fun e => !a e) h = -sg a h := by
  unfold sg; rw [out_not]; cases out a h <;> simp

lemma card_orient_neg {E : Type*} [Fintype E] (pos : Half E → V) (s : V → ℤ) : (orient pos (-s)).card = (orient pos s).card := by
  have h1 : ∀ a : E → Bool, div pos (fun e => !a e) = -div pos a := fun a => funext fun v => by
    simp only [div, Pi.neg_apply, ← sum_neg_distrib]
    exact sum_congr rfl fun h _ => sg_compl a h
  refine card_nbij' (fun a e => !a e) (fun a e => !a e) (fun a ha => ?_) (fun a ha => ?_) (fun a _ => by simp) (fun a _ => by simp)
  · have := mem_orient.1 (mem_coe.1 ha); exact mem_coe.2 (mem_orient.2 (by rw [h1, this, neg_neg]))
  · have := mem_orient.1 (mem_coe.1 ha); exact mem_coe.2 (mem_orient.2 (by rw [h1, this]))

/-- All means are real and do not change when all charges change sign. -/
lemma corr_neg (s : V → ℤ) : corr src tgt b (-s) = corr src tgt b s := by
  unfold corr Zc; simp only [card_orient_neg]

/-- The weighted sum over the multigraphs converges absolutely. -/
def Fine (b : E₀ → ℝ) (F : ∀ n, (Fin n → E₀) → ℝ) : Prop := Summable fun n => ∑ f : Fin n → E₀, wt b f * F n f

lemma fine_mul {F G : ∀ n, (Fin n → E₀) → ℝ} (hF : ∀ n f, |F n f| ≤ 2 ^ n) (hG : ∀ n f, |G n f| ≤ 2 ^ n) : Fine b fun n f => F n f * G n f := by
  have h1 : ∀ n (f : Fin n → E₀), |F n f * G n f / 2 ^ n| ≤ 2 ^ n := fun n f => by
    rw [abs_div, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ n), div_le_iff₀ (by positivity)]
    exact mul_le_mul (hF n f) (hG n f) (abs_nonneg _) (by positivity)
  have h2 := summable_total (b := fun e => 2 * b e) h1
  refine h2.congr fun n => sum_congr rfl fun f _ => ?_
  have : wt (fun e => 2 * b e) f = 2 ^ n * wt b f := by
    unfold wt
    rw [prod_congr rfl fun i _ => mul_div_assoc 2 (b (f i)) 2, prod_mul_distrib, prod_const, Finset.card_univ, Fintype.card_fin, mul_div_assoc]
  rw [this]; field_simp

lemma total_mono' (hb : ∀ e, 0 ≤ b e) {F G : ∀ n, (Fin n → E₀) → ℝ} (hF : Fine b F) (hG : Fine b G) (H : ∀ n f, F n f ≤ G n f) : total b F ≤ total b G :=
  Summable.tsum_le_tsum (fun n => sum_le_sum fun f _ => mul_le_mul_of_nonneg_left (H n f) (wt_nonneg hb f)) hF hG

lemma total_sum {ι : Type*} (J : Finset ι) {F : ι → ∀ n, (Fin n → E₀) → ℝ} (hF : ∀ j ∈ J, Fine b (F j)) :
    Fine b (fun n f => ∑ j ∈ J, F j n f) ∧ total b (fun n f => ∑ j ∈ J, F j n f) = ∑ j ∈ J, total b (F j) := by
  have h1 : ∀ n, ∑ f : Fin n → E₀, wt b f * ∑ j ∈ J, F j n f = ∑ j ∈ J, ∑ f : Fin n → E₀, wt b f * F j n f := fun n => by
    rw [sum_comm]; exact sum_congr rfl fun f _ => mul_sum _ _ _
  constructor
  · unfold Fine; simp only [h1]; exact summable_sum hF
  · unfold total; simp only [h1]; exact Summable.tsum_finsetSum hF

/-- The denominator times the probability is the weighted sum over the event. -/
lemma den_mul_prob₂ (hb : ∀ e, 0 ≤ b e) (s₀ s : V → ℤ) (P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop) :
    total b (fun _ f => ((orient (posOf src tgt f) s₀).card : ℝ) * (orient (posOf src tgt f) s).card) * prob₂ src tgt b s₀ s P
      = total b fun n f => ((orient (posOf src tgt f) s₀).card : ℝ) *
      ((((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s) := by
  rw [prob₂]
  by_cases h : total b (fun _ f => ((orient (posOf src tgt f) s₀).card : ℝ) * (orient (posOf src tgt f) s).card) = 0
  · rw [h, zero_mul]
    refine le_antisymm (total_nonneg hb fun _ _ => by positivity) ?_
    rw [← h]
    exact total_mono' hb (fine_mul (fun n f => orient_le f _) (fun n f => ratio_abs f ∅ s _)) (fine_mul (fun n f => orient_le f _) (fun n f => orient_le f _))
      fun n f => mul_le_mul_of_nonneg_left (ratio_le f ∅ s _) (Nat.cast_nonneg _)
  · rw [mul_div_cancel₀ _ h]

/-- **The transfer principle.** A count that holds for every multigraph, `N(P) ≤ c N(P') + M ∑_j O_S(t_j)`, gives a bound for the law with two
orientations: half the sum and half the difference of the divergences appear. -/
theorem law_le_add (hb : ∀ e, 0 ≤ b e) {s₀ s s₁ s₂ : V → ℤ} (e1 : s₀ = s₁ + s₂) (e2 : s = s₁ - s₂) {ι : Type*} (J : Finset ι) {t t₁ t₂ : ι → V → ℤ}
    (e3 : ∀ j ∈ J, s₀ = t₁ j + t₂ j) (e4 : ∀ j ∈ J, t j = t₁ j - t₂ j) (c : ℕ) {P P' : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop}
    (H : ∀ n (f : Fin n → E₀), ((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card
      ≤ c * ((cfg (posOf src tgt f) ∅ s).filter fun c => P' n (posOf src tgt f) c.2).card
        + (∑ j ∈ J, (orient (posOf src tgt f) (t j)).card) * choicesOff (posOf src tgt f) ∅ s) :
    corr src tgt b s₁ * corr src tgt b s₂ * prob₂ src tgt b s₀ s P
      ≤ c * (corr src tgt b s₁ * corr src tgt b s₂ * prob₂ src tgt b s₀ s P') + ∑ j ∈ J, corr src tgt b (t₁ j) * corr src tgt b (t₂ j) := by
  have hO := fun n (f : Fin n → E₀) (s : V → ℤ) => orient_le (src := src) (tgt := tgt) f s
  have den := two_orientations (src := src) (tgt := tgt) (b := b) s₁ s₂
  rw [← e1, ← e2] at den
  have h1 : ∀ j ∈ J, total b (fun n f => ((orient (posOf src tgt f) s₀).card : ℝ) * (orient (posOf src tgt f) (t j)).card) = Zc src tgt b (t₁ j) * Zc src tgt b (t₂ j) := by
    intro j hj; rw [← two_orientations, ← e3 j hj, ← e4 j hj]
  have h2 := total_sum (b := b) J (F := fun j n f => ((orient (posOf src tgt f) s₀).card : ℝ) * (orient (posOf src tgt f) (t j)).card)
    fun j _ => fine_mul (fun n f => hO n f _) (fun n f => hO n f _)
  have fP := fun Q : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop =>
    fine_mul (b := b) (F := fun n f => ((orient (posOf src tgt f) s₀).card : ℝ)) (fun n f => hO n f _)
      (fun n f => ratio_abs (src := src) (tgt := tgt) f ∅ s fun c => Q n (posOf src tgt f) c.2)
  have num : total b (fun n f => ((orient (posOf src tgt f) s₀).card : ℝ) *
      ((((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s))
      ≤ c * total b (fun n f => ((orient (posOf src tgt f) s₀).card : ℝ) *
      ((((cfg (posOf src tgt f) ∅ s).filter fun c => P' n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s))
        + ∑ j ∈ J, Zc src tgt b (t₁ j) * Zc src tgt b (t₂ j) := by
    rw [← sum_congr rfl h1, ← h2.2]
    have f1 := (fP P').mul_left (c : ℝ)
    have h3 : (c : ℝ) * total b (fun n f => ((orient (posOf src tgt f) s₀).card : ℝ) *
        ((((cfg (posOf src tgt f) ∅ s).filter fun c => P' n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s))
        + total b (fun n f => ∑ j ∈ J, ((orient (posOf src tgt f) s₀).card : ℝ) * (orient (posOf src tgt f) (t j)).card)
        = ∑' n, ((c : ℝ) * (∑ f : Fin n → E₀, wt b f * (((orient (posOf src tgt f) s₀).card : ℝ) *
        ((((cfg (posOf src tgt f) ∅ s).filter fun c => P' n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s)))
          + ∑ f : Fin n → E₀, wt b f * ∑ j ∈ J, ((orient (posOf src tgt f) s₀).card : ℝ) * (orient (posOf src tgt f) (t j)).card) := by
      rw [total, total, ← tsum_mul_left]
      exact (f1.tsum_add h2.1).symm
    rw [h3]
    refine Summable.tsum_le_tsum (fun n => ?_) (fP P) (f1.add h2.1)
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun f _ => ?_
    have h4 : (((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s
        ≤ c * ((((cfg (posOf src tgt f) ∅ s).filter fun c => P' n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s)
          + ∑ j ∈ J, ((orient (posOf src tgt f) (t j)).card : ℝ) := by
      have hM : (0 : ℝ) < choicesOff (posOf src tgt f) ∅ s := by exact_mod_cast choicesOff_pos _ _ _
      rw [div_le_iff₀ hM, add_mul, mul_assoc, div_mul_cancel₀ _ hM.ne']
      exact_mod_cast H n f
    have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (wt_nonneg hb f) (Nat.cast_nonneg (orient (posOf src tgt f) s₀).card))
    rw [← mul_sum]
    calc _ = _ := by rw [mul_assoc]
      _ ≤ _ := h5
      _ = _ := by ring
  rw [← den_mul_prob₂ hb, ← den_mul_prob₂ hb, den] at num
  have hz := (Zc_zero_pos (src := src) (tgt := tgt) hb)
  have h3 : ∀ u v : V → ℤ, corr src tgt b u * corr src tgt b v = Zc src tgt b u * Zc src tgt b v / (Zc src tgt b 0 * Zc src tgt b 0) := fun u v => by
    unfold corr; rw [div_mul_div_comm]
  simp only [h3]
  rw [← sum_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right num (by positivity)

/-- The transfer principle without the event `P'`. -/
theorem law_le (hb : ∀ e, 0 ≤ b e) {s₀ s s₁ s₂ : V → ℤ} (e1 : s₀ = s₁ + s₂) (e2 : s = s₁ - s₂) {ι : Type*} (J : Finset ι) {t t₁ t₂ : ι → V → ℤ}
    (e3 : ∀ j ∈ J, s₀ = t₁ j + t₂ j) (e4 : ∀ j ∈ J, t j = t₁ j - t₂ j) {P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop}
    (H : ∀ n (f : Fin n → E₀), ((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card
      ≤ (∑ j ∈ J, (orient (posOf src tgt f) (t j)).card) * choicesOff (posOf src tgt f) ∅ s) :
    corr src tgt b s₁ * corr src tgt b s₂ * prob₂ src tgt b s₀ s P ≤ ∑ j ∈ J, corr src tgt b (t₁ j) * corr src tgt b (t₂ j) := by
  have := law_le_add hb e1 e2 J e3 e4 0 (P := P) (P' := P) fun n f => by simpa using H n f
  simpa using this

/-- The same with equality, for an event that is counted exactly. -/
theorem law_eq (hb : ∀ e, 0 ≤ b e) {s₀ s s₁ s₂ t t₁ t₂ : V → ℤ} (e1 : s₀ = s₁ + s₂) (e2 : s = s₁ - s₂) (e3 : s₀ = t₁ + t₂) (e4 : t = t₁ - t₂)
    {P : ∀ n, (Half (Fin n) → V) → (Half (Fin n) → Half (Fin n)) → Prop}
    (H : ∀ n (f : Fin n → E₀), ((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card
      = (orient (posOf src tgt f) t).card * choicesOff (posOf src tgt f) ∅ s) :
    corr src tgt b s₁ * corr src tgt b s₂ * prob₂ src tgt b s₀ s P = corr src tgt b t₁ * corr src tgt b t₂ := by
  have hO := fun n (f : Fin n → E₀) (s : V → ℤ) => orient_le (src := src) (tgt := tgt) f s
  have hle := law_le (src := src) (tgt := tgt) hb e1 e2 (univ : Finset (Fin 1)) (t := fun _ => t) (t₁ := fun _ => t₁) (t₂ := fun _ => t₂) (fun _ _ => e3)
    (fun _ _ => e4) (P := P) fun n f => by
      rw [Fin.sum_univ_one]; exact (H n f).le
  rw [Fin.sum_univ_one] at hle
  refine le_antisymm hle ?_
  have den := two_orientations (src := src) (tgt := tgt) (b := b) s₁ s₂
  have num := two_orientations (src := src) (tgt := tgt) (b := b) t₁ t₂
  rw [← e1, ← e2] at den
  rw [← e3, ← e4] at num
  have h1 : ∀ n (f : Fin n → E₀), (((cfg (posOf src tgt f) ∅ s).filter fun c => P n (posOf src tgt f) c.2).card : ℝ) / choicesOff (posOf src tgt f) ∅ s
      = (orient (posOf src tgt f) t).card := fun n f => by
    rw [H n f, Nat.cast_mul, mul_div_cancel_right₀ _ (by exact_mod_cast (choicesOff_pos _ _ _).ne')]
  have h2 : prob₂ src tgt b s₀ s P = Zc src tgt b t₁ * Zc src tgt b t₂ / (Zc src tgt b s₁ * Zc src tgt b s₂) := by
    rw [prob₂, ← num, den]; simp only [h1]
  have h3 : Zc src tgt b t₁ * Zc src tgt b t₂ ≤ Zc src tgt b s₁ * Zc src tgt b s₂ := by
    rw [← num, ← den]
    refine total_mono' hb (fine_mul (fun n f => hO n f _) (fun n f => hO n f _)) (fine_mul (fun n f => hO n f _) (fun n f => hO n f _)) fun n f => ?_
    rw [← h1]
    exact mul_le_mul_of_nonneg_left (ratio_le f ∅ s _) (Nat.cast_nonneg _)
  have h4 : 0 ≤ Zc src tgt b t₁ * Zc src tgt b t₂ := mul_nonneg (Zc_nonneg hb _) (Zc_nonneg hb _)
  rw [h2]
  by_cases h0 : Zc src tgt b s₁ * Zc src tgt b s₂ = 0
  · have h5 : Zc src tgt b t₁ * Zc src tgt b t₂ = 0 := le_antisymm (h3.trans h0.le) h4
    have : corr src tgt b t₁ * corr src tgt b t₂ = 0 := by
      unfold corr; rw [div_mul_div_comm, h5, zero_div]
    rw [this, h5]; simp
  · refine le_of_eq ?_
    unfold corr
    rw [div_mul_div_comm, div_mul_div_comm, div_mul_eq_mul_div, mul_div_cancel₀ _ h0]

/-- If the strand visits two vertices it visits one of them first. -/
lemma meets_order {E : Type*} [Fintype E] {pos : Half E → V} {π : Half E → Half E} {i x v : V} (hx : i ≠ x) (hv : i ≠ v) (h1 : Meets pos π i x) (h2 : Meets pos π i v)
    (hu : ∀ h h', pos h = i → pos h' = i → π h = h → π h' = h' → h = h') : MeetsBefore pos π i x v ∨ MeetsBefore pos π i v x := by
  obtain ⟨h, g, a1, a2, a3, a4⟩ := h1
  obtain ⟨h', g', b1, b2, b3, b4⟩ := h2
  obtain rfl := hu h h' a1 b1 a2 b2
  by_contra K
  rw [not_or] at K
  have cutle : ∀ (w : V), w = x ∨ w = v → ∀ k, Conn (cutAt pos {x, v} π) h k → Conn (cutAt pos {w} π) h k := fun w hw k hk =>
    hk.mono fun j => by
      by_cases hj : pos j ∈ ({x, v} : Set V)
      · left; simp [cutAt, hj]
      · have : pos j ∉ ({w} : Set V) := fun H => hj (by have H : pos j = w := H; rw [H]; rcases hw with rfl | rfl <;> simp)
        right; rw [cutAt_of_not hj, cutAt_of_not this]
  have fr : ∀ w, i ≠ w → cutAt pos {w} π h = h := fun w hw => by rw [cutAt_of_not (by simpa [a1] using hw), a2]
  have avoid : ∀ k, Conn (cutAt pos {x, v} π) h k → pos k ∉ ({x, v} : Set V) := by
    intro k hk hkx
    rcases hkx with hkx | hkx
    · exact K.1 ⟨⟨h, k, a1, fr v hv, hkx, cutle v (Or.inr rfl) k hk⟩, h, g', a1, a2, b3, b4⟩
    · exact K.2 ⟨⟨h, k, a1, fr x hx, hkx, cutle x (Or.inl rfl) k hk⟩, h, g, a1, a2, a3, a4⟩
  exact avoid g (a4.to_cut avoid) (by simp [a3])

/-- Two visits: the count for both orders. -/
lemma card_both {E : Type*} [Fintype E] {pos : Half E → V} {s : V → ℤ} {i p x : V} (hpx : p ≠ x) (sp : s p = 0) (sx : s x = 0) (si : s i = 1) :
    ((cfg pos ∅ s).filter fun c => Meets pos c.2 i p ∧ Meets pos c.2 i x).card
      ≤ ((orient pos (s - (2 : ℤ) • pt p + (2 : ℤ) • pt x)).card + (orient pos (s - (2 : ℤ) • pt x + (2 : ℤ) • pt p)).card) * choicesOff pos ∅ s := by
  have hix : i ≠ x := fun K => by rw [K, sx] at si; simp at si
  have hip : i ≠ p := fun K => by rw [K, sp] at si; simp at si
  rw [add_mul]
  refine le_trans ?_ (Nat.add_le_add (card_order (pos := pos) (U := ∅) (by simp) (by simp) (by simp) hpx sp sx si)
    (card_order (pos := pos) (U := ∅) (by simp) (by simp) (by simp) hpx.symm sx sp si))
  refine le_trans (card_le_card fun c hc => ?_) (card_union_le _ _)
  obtain ⟨h1, h2, h3⟩ := mem_filter.1 hc
  obtain ⟨hπ, hs⟩ := mem_cfg.1 h1
  obtain ⟨h, a1, a2, a3, a4⟩ := free_one hπ (v := i) (by simp) (Or.inl (by rw [hs, si]))
  rcases meets_order hip hix h2 h3 (fun h h' b1 b2 b3 b4 => (a4 h b1 b3).trans (a4 h' b2 b4).symm) with H | H
  · exact mem_union_left _ (mem_filter.2 ⟨h1, H⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨h1, H⟩)

variable {x o u w y v X O : V}

/-- **Proposition 4.2 (a).** With an independent current without sources added, the strand `x → o` of the new orientation visits `u` with probability
`G(x,u) G(u,o) / G(x,o)`. -/
theorem second_visits (hb : ∀ e, 0 ≤ b e) (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) :
    corr src tgt b (pt x - pt o) * prob₂ src tgt b (pt x - pt o) (pt x - pt o) (fun _ pos π => Meets pos π x u)
      = corr src tgt b (pt x - pt u) * corr src tgt b (pt u - pt o) := by
  have := law_eq (src := src) (tgt := tgt) hb (s₀ := pt x - pt o) (s := pt x - pt o) (s₁ := pt x - pt o) (s₂ := 0) (t₁ := pt x - pt u) (t₂ := pt u - pt o)
    (by simp) (by simp) (by abel) (by rw [two_smul]; abel) (P := fun _ pos π => Meets pos π x u) fun _ _ => card_visit hxo hx ho
  rwa [corr_zero hb, mul_one] at this

/-- **Proposition 4.2 (b).** The probability that the strand visits `u` first and `w` later is at most `S(x,w;o,u) G(u,w) / G(x,o)`. -/
theorem second_order (hb : ∀ e, 0 ≤ b e) (hxo : x ≠ o) (hx : x ≠ u) (ho : o ≠ u) (hxw : x ≠ w) (how : o ≠ w) (huw : u ≠ w) :
    corr src tgt b (pt x - pt o) * prob₂ src tgt b (pt x - pt o) (pt x - pt o) (fun _ pos π => MeetsBefore pos π x u w)
      ≤ corr src tgt b (pt x + pt w - pt o - pt u) * corr src tgt b (pt u - pt w) := by
  have := law_le (src := src) (tgt := tgt) hb (s₀ := pt x - pt o) (s := pt x - pt o) (s₁ := pt x - pt o) (s₂ := 0) (by simp) (by simp) (univ : Finset (Fin 1))
    (t := fun _ => pt x - pt o - (2 : ℤ) • pt u + (2 : ℤ) • pt w) (t₁ := fun _ => pt x + pt w - pt o - pt u) (t₂ := fun _ => pt u - pt w)
    (fun _ _ => by abel) (fun _ _ => by simp only [two_smul]; abel) (P := fun _ pos π => MeetsBefore pos π x u w) fun n f => by
      simpa using card_order (pos := posOf src tgt f) (U := ∅) (s := pt x - pt o) (i := x) (p := u) (x := w) (by simp) (by simp) (by simp) huw
        (by simp [pt, hx.symm, ho.symm]) (by simp [pt, hxw.symm, how.symm]) (by simp [pt, hxo])
  simpa [corr_zero hb] using this

/-- **Lemma 5.2 (i), (ii).** For the sum of independent currents `X → v`, `v → O`: `P(k visits x) = S(X,O;v,x) G(v,x) / (G(X,v) G(v,O))`; `x = v` is allowed and is (i). -/
theorem sum_visits (hb : ∀ e, 0 ≤ b e) (hXO : X ≠ O) (hX : X ≠ x) (hO : O ≠ x) :
    corr src tgt b (pt X - pt v) * corr src tgt b (pt O - pt v) * prob₂ src tgt b (pt X + pt O - (2 : ℤ) • pt v) (pt X - pt O) (fun _ pos π => Meets pos π X x)
      = corr src tgt b (pt X + pt O - pt v - pt x) * corr src tgt b (pt x - pt v) :=
  law_eq hb (by rw [two_smul]; abel) (by abel) (by rw [two_smul]; abel) (by rw [two_smul]; abel) fun _ _ => card_visit hXO hX hO

/-- **Lemma 5.2 (iii), (iv).** `P(k visits x and y) ≤ [S(X,y;v,x) S(O,x;v,y) + S(X,x;v,y) S(O,y;v,x)] / (G(X,v) G(v,O))`; `y = v` is allowed and is (iii). -/
theorem sum_visits_two (hb : ∀ e, 0 ≤ b e) (hXO : X ≠ O) (hXx : X ≠ x) (hOx : O ≠ x) (hXy : X ≠ y) (hOy : O ≠ y) (hxy : x ≠ y) :
    corr src tgt b (pt X - pt v) * corr src tgt b (pt O - pt v)
        * prob₂ src tgt b (pt X + pt O - (2 : ℤ) • pt v) (pt X - pt O) (fun _ pos π => Meets pos π X x ∧ Meets pos π X y)
      ≤ corr src tgt b (pt X + pt y - pt v - pt x) * corr src tgt b (pt O + pt x - pt v - pt y)
        + corr src tgt b (pt X + pt x - pt v - pt y) * corr src tgt b (pt O + pt y - pt v - pt x) := by
  have := law_le (src := src) (tgt := tgt) hb (s₀ := pt X + pt O - (2 : ℤ) • pt v) (s := pt X - pt O) (s₁ := pt X - pt v) (s₂ := pt O - pt v)
    (by rw [two_smul]; abel) (by abel) (univ : Finset (Fin 2))
    (t := ![pt X - pt O - (2 : ℤ) • pt x + (2 : ℤ) • pt y, pt X - pt O - (2 : ℤ) • pt y + (2 : ℤ) • pt x])
    (t₁ := ![pt X + pt y - pt v - pt x, pt X + pt x - pt v - pt y]) (t₂ := ![pt O + pt x - pt v - pt y, pt O + pt y - pt v - pt x])
    (fun j _ => by fin_cases j <;> simp [two_smul] <;> abel) (fun j _ => by fin_cases j <;> simp [two_smul] <;> abel)
    (P := fun _ pos π => Meets pos π X x ∧ Meets pos π X y) fun n f => by
      refine inst_le _ _ _ _ ((card_both (pos := posOf src tgt f) (s := pt X - pt O) (i := X) hxy
        (by simp [pt, hXx.symm, hOx.symm]) (by simp [pt, hXy.symm, hOy.symm]) (by simp [pt, hXO])).trans (le_of_eq ?_))
      rw [Fin.sum_univ_two]; rfl
  simpa [Fin.sum_univ_two] using this

end

end RotatorCurrents
