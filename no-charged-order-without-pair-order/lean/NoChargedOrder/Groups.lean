/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Words

/-!
# Groups of pairs

`groups`: `⟨(Q*)^k P^k⟩ ≤ k! ∏_{j<k} (1 - j/r) ⟨Q* P⟩^k` for `P = ∑ f_x b_x`, `Q = ∑ g_x b_x`, `f, g ≥ 0`.
`four_cap`: the inequality for one product of pair operators on four sets of sites, with weights.
`quartet`: `⟨b*_y b*_{y'} b_{x'} b_x⟩ ≤ 2 (G(y,x) G(y',x') + G(y,x') G(y',x))`.
`mono_pairs`: a product of pair operators in two disjoint regions is at most `K^K ε^|p|`.
-/

open Matrix Finset
open scoped ComplexConjugate Kronecker ComplexOrder Nat

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

theorem An_star (f : Λ → ℝ) : (An f)ᴴ = Cr f := by
  rw [An_eq, Cr_eq, conjTranspose_sum]; exact sum_congr rfl fun x _ => by rw [conjTranspose_smul]; simp

theorem choose_prod (r k : ℕ) (hr : 0 < r) (hk : k ≤ r) : (r.choose k : ℝ) * k ! = r ^ k * ∏ j ∈ range k, (1 - (j : ℝ) / r) := by
  have h1 : (r.descFactorial k : ℝ) = ∏ j ∈ range k, ((r : ℝ) - j) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (by have := mem_range.1 hj; omega)]
  have h2 : (r.descFactorial k : ℝ) = r.choose k * k ! := by rw [Nat.descFactorial_eq_factorial_mul_choose]; push_cast; ring
  rw [← h2, h1, ← card_range k, ← prod_const, card_range, ← prod_mul_distrib]
  have : (r : ℝ) ≠ 0 := by positivity
  exact prod_congr rfl fun j _ => by field_simp

section
variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

/-- **Groups of pairs** (Theorem 2.1 of the paper).  Let `f, g ≥ 0` be weights, `P = ∑ f_x b_x`, `Q = ∑ g_x b_x`, and let `r > 0` be the smaller one of
the numbers of sites with `f_x ≠ 0` and with `g_x ≠ 0`.  Then `m_k = ⟨(Q*)^k P^k⟩` is real, `≥ 0`, and at most `k! ∏_{j<k} (1 - j/r) m_1^k`. -/
theorem groups (f g : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (r : ℕ)
    (hr : r = min (univ.filter fun x => f x ≠ 0).card (univ.filter fun x => g x ≠ 0).card) (hr0 : 0 < r) (k : ℕ) :
    0 ≤ avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ ^ k * (∑ x, (f x : ℂ) • b x) ^ k) ∧
    (avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ ^ k * (∑ x, (f x : ℂ) • b x) ^ k)).re
      ≤ k ! * (∏ j ∈ range k, (1 - (j : ℝ) / r)) * (avg ρ ((∑ x, (g x : ℂ) • b x)ᴴ * ∑ x, (f x : ℂ) • b x)).re ^ k := by
  rw [← An_eq, ← An_eq, An_star]
  have z : ∀ x, (0 : ℝ) ≤ (0 : Λ → ℝ) x := fun _ => le_rfl
  have hzf : ∀ j, (univ.filter fun x => f x ≠ 0).card < j → An f ^ j = 0 := fun j hj =>
    An_pow_zero f _ (fun x hx => by simpa using hx) j hj
  have hzg : ∀ j, (univ.filter fun x => g x ≠ 0).card < j → Cr g ^ j = 0 := fun j hj =>
    Cr_pow_zero g _ (fun x hx => by simpa using hx) j hj
  refine ⟨(((NN.Cr g hg).pow k).mul ((NN.An f hf).pow k)).nonneg h, ?_⟩
  rcases Nat.lt_or_ge r k with hk | hk
  · have h0 : Cr g ^ k * An f ^ k = 0 := by
      rcases min_choice (univ.filter fun x => f x ≠ 0).card (univ.filter fun x => g x ≠ 0).card with h1 | h1
      · rw [hzf k (by omega), mul_zero]
      · rw [hzg k (by omega), zero_mul]
    have h1 : ∏ j ∈ range k, (1 - (j : ℝ) / r) = 0 := prod_eq_zero (mem_range.2 hk) (by rw [div_self (by positivity), sub_self])
    rw [h0, h1, avg_zero]; simp
  · have hn : ∀ i j i' j', r < j + j' → i + i' = j + j' → avg ρ (four g 0 0 f i j i' j') = 0 := by
      intro i j i' j' h1 h2
      have : four g 0 0 f i j i' j' = 0 := by
        rw [four, An_zero, Cr_zero]
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · rcases Nat.eq_zero_or_pos i' with rfl | hi'
          · rcases min_choice (univ.filter fun x => f x ≠ 0).card (univ.filter fun x => g x ≠ 0).card with h3 | h3
            · rw [hzf j' (by omega), mul_zero]
            · rw [hzg i (by omega)]; simp
          · rw [zero_pow hi'.ne']; simp
        · rw [zero_pow hj.ne']; simp
      rw [this, avg_zero]
    have h1 := coeff_bound h g 0 0 f hg z z hf r hn k
    have hcard : r ≤ Fintype.card Λ := by
      rw [hr]; exact (min_le_left _ _).trans (card_le_univ _)
    have h2 := tm_le h g 0 0 f hg z z hf k 0 0 k (by omega) (by omega) (by omega) (by omega)
    rw [zero_add] at h2
    have h3 : (R ρ g 0 0 f).coeff 1 = (avg ρ (Cr g * An f)).re := by
      rw [R_one h.cons, An_zero, Cr_zero]; simp [avg_zero]
    rw [h3] at h1
    have h4 : tm ρ g 0 0 f k 0 0 k = (k ! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ * (avg ρ (Cr g ^ k * An f ^ k)).re := by simp [tm, four]
    rw [h4] at h2
    have h5 := h2.trans h1
    set m := (avg ρ (Cr g ^ k * An f ^ k)).re
    set m1 := (avg ρ (Cr g * An f)).re
    have hk0 : (0 : ℝ) < k ! := by positivity
    have hrr : (0 : ℝ) < r := by positivity
    calc m = (k ! : ℝ) * k ! * ((k ! : ℝ)⁻¹ * (k ! : ℝ)⁻¹ * m) := by field_simp
      _ ≤ (k ! : ℝ) * k ! * ((r.choose k : ℝ) * (m1 / r) ^ k) := by gcongr
      _ = (k ! : ℝ) * ((r.choose k : ℝ) * k !) * (m1 / r) ^ k := by ring
      _ = _ := by rw [choose_prod r k hr0 hk, div_pow]; field_simp

end

/-! ### Products of pair operators -/

/-- Weights on a list of sites. -/
def rs (l : List Λ) (f : Λ → ℝ) : Λ → ℝ := fun x => if x ∈ l then f x else 0

omit [Fintype Λ] in
theorem rs_nonneg (l : List Λ) (f : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (x : Λ) : 0 ≤ rs l f x := by
  unfold rs; split_ifs
  · exact hf x
  · exact le_rfl

omit [Fintype Λ] in
theorem rs_nil (f : Λ → ℝ) : rs [] f = 0 := by ext x; simp [rs]

theorem lin_rs (a : Λ → Matrix (Conf Λ) (Conf Λ) ℂ) (l : List Λ) (f : Λ → ℝ) :
    lin a (fun x => (rs l f x : ℂ)) = ∑ x ∈ l.toFinset, (f x : ℂ) • a x := by
  rw [lin_apply]
  symm
  calc _ = ∑ x ∈ l.toFinset, (rs l f x : ℂ) • a x := sum_congr rfl fun x hx => by rw [rs, if_pos (List.mem_toFinset.1 hx)]
    _ = _ := sum_subset (subset_univ _) fun x _ hx => by rw [rs, if_neg (by simpa using hx)]; simp

theorem An_rs_pow (l : List Λ) (hl : l.Nodup) (f : Λ → ℝ) :
    An (rs l f) ^ l.length = (((l.length ! : ℝ) * (l.map f).prod : ℝ) : ℂ) • (l.map b).prod := by
  rw [An, ann, lin_rs, sum_pow_card (pa cE) (pa_comm car) (pa_sq car) (fun x => (f x : ℂ)) l hl]
  congr 1
  push_cast
  rw [← Complex.ofRealHom_eq_coe, map_list_prod, List.map_map]; rfl

theorem Cr_rs_pow (l : List Λ) (hl : l.Nodup) (f : Λ → ℝ) :
    Cr (rs l f) ^ l.length = (((l.length ! : ℝ) * (l.map f).prod : ℝ) : ℂ) • (l.map fun x => (b x)ᴴ).prod := by
  have e : (fun x : Λ => (b x)ᴴ) = pc dE := by funext x; rw [pc_dE]
  rw [e, Cr, cre, lin_rs, sum_pow_card (pc dE) (pc_comm car) (pc_sq car) (fun x => (f x : ℂ)) l hl]
  congr 1
  push_cast
  rw [← Complex.ofRealHom_eq_coe, map_list_prod, List.map_map]; rfl

theorem An_rs_zero (l : List Λ) (f : Λ → ℝ) (k : ℕ) (hk : l.length < k) : An (rs l f) ^ k = 0 :=
  An_pow_zero _ l.toFinset (fun x hx => by rw [rs, if_neg (by simpa using hx)]) k ((List.toFinset_card_le l).trans_lt hk)

/-- `∏_{X₂} b* ∏_{W₂} b ∏_{W₁} b* ∏_{X₁} b`. -/
def pw (X₂ W₂ W₁ X₁ : List Λ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  (X₂.map fun x => (b x)ᴴ).prod * (W₂.map b).prod * (W₁.map fun x => (b x)ᴴ).prod * (X₁.map b).prod

theorem NN.list (l : List Λ) : NN (l.map NoChargedOrder.b).prod ∧ NN (l.map fun x => (NoChargedOrder.b x)ᴴ).prod := by
  induction l with
  | nil => simpa using NN.one
  | cons x l ih => simpa using ⟨(NN.b x).mul ih.1, (NN.bd x).mul ih.2⟩

theorem pw_NN (X₂ W₂ W₁ X₁ : List Λ) : NN (pw X₂ W₂ W₁ X₁) :=
  (((NN.list X₂).2.mul (NN.list W₂).1).mul (NN.list W₁).2).mul (NN.list X₁).1

section
variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

theorem four_cap (X₂ W₂ W₁ X₁ : List Λ) (n₂ : X₂.Nodup) (m₂ : W₂.Nodup) (m₁ : W₁.Nodup) (n₁ : X₁.Nodup) (K : ℕ) (hK : W₂.length + X₁.length = K)
    (hK' : X₂.length + W₁.length = K) (f₂ g₂ f₁ g₁ : Λ → ℝ) (hf₂ : ∀ x, 0 ≤ f₂ x) (hg₂ : ∀ x, 0 ≤ g₂ x) (hf₁ : ∀ x, 0 ≤ f₁ x) (hg₁ : ∀ x, 0 ≤ g₁ x) :
    (avg ρ (pw X₂ W₂ W₁ X₁)).re * ((X₂.map f₂).prod * (W₂.map g₂).prod * (W₁.map f₁).prod * (X₁.map g₁).prod)
      ≤ ((R ρ (rs X₂ f₂) (rs W₂ g₂) (rs W₁ f₁) (rs X₁ g₁)).coeff 1 / K) ^ K := by
  have p1 := rs_nonneg X₂ f₂ hf₂
  have p2 := rs_nonneg W₂ g₂ hg₂
  have p3 := rs_nonneg W₁ f₁ hf₁
  have p4 := rs_nonneg X₁ g₁ hg₁
  have hc : ∀ l : List Λ, l.Nodup → l.length ≤ Fintype.card Λ := fun l hl => by
    rw [← List.toFinset_card_of_nodup hl]; exact card_le_univ _
  have h1 := coeff_bound h _ _ _ _ p1 p2 p3 p4 K (fun i j i' j' h1 h2 => by
    have : four (rs X₂ f₂) (rs W₂ g₂) (rs W₁ f₁) (rs X₁ g₁) i j i' j' = 0 := by
      rw [four]
      rcases Nat.lt_or_ge W₂.length j with h3 | h3
      · rw [An_rs_zero W₂ g₂ j h3]; simp
      · rw [An_rs_zero X₁ g₁ j' (by omega)]; simp
    rw [this, avg_zero]) K
  have h2 := tm_le h _ _ _ _ p1 p2 p3 p4 X₂.length W₂.length W₁.length X₁.length (hc _ n₂) (hc _ m₂) (hc _ m₁) (hc _ n₁)
  rw [hK] at h2
  rw [Nat.choose_self, Nat.cast_one, one_mul] at h1
  refine le_trans (le_of_eq ?_) (h2.trans h1)
  have e : four (rs X₂ f₂) (rs W₂ g₂) (rs W₁ f₁) (rs X₁ g₁) X₂.length W₂.length W₁.length X₁.length
      = ((((X₂.length ! : ℝ) * (X₂.map f₂).prod) * ((W₂.length ! : ℝ) * (W₂.map g₂).prod) * ((W₁.length ! : ℝ) * (W₁.map f₁).prod)
        * ((X₁.length ! : ℝ) * (X₁.map g₁).prod) : ℝ) : ℂ) • pw X₂ W₂ W₁ X₁ := by
    rw [four, Cr_rs_pow _ n₂, An_rs_pow _ m₂, Cr_rs_pow _ m₁, An_rs_pow _ n₁, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm, pw]
    push_cast; rfl
  rw [tm, e, avg_smul, Complex.re_ofReal_mul]
  have f1 : (X₂.length ! : ℝ) ≠ 0 := by positivity
  have f2 : (W₂.length ! : ℝ) ≠ 0 := by positivity
  have f3 : (W₁.length ! : ℝ) ≠ 0 := by positivity
  have f4 : (X₁.length ! : ℝ) ≠ 0 := by positivity
  field_simp

theorem avg_CrAn (f g : Λ → ℝ) : (avg ρ (Cr f * An g)).re = ∑ y, ∑ x, f y * g x * G ρ y x := by
  have : Cr f * An g = ∑ y, ∑ x, ((f y * g x : ℝ) : ℂ) • ((b y)ᴴ * b x) := by
    rw [Cr_eq, An_eq, sum_mul_sum]
    exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [smul_mul_smul_comm, Complex.ofReal_mul]
  rw [this, avg_sum, Complex.re_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [avg_sum, Complex.re_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [avg_smul, avg_pair h, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Products of `p` creation and `p` annihilation operators of on-site pairs, with weights. -/
theorem pairs_cap (Y X : List Λ) (hY : Y.Nodup) (hX : X.Nodup) (p : ℕ) (pY : Y.length = p) (pX : X.length = p) (g f : Λ → ℝ)
    (hg : ∀ x, 0 ≤ g x) (hf : ∀ x, 0 ≤ f x) :
    (avg ρ ((Y.map fun y => (b y)ᴴ).prod * (X.map b).prod)).re * ((Y.map g).prod * (X.map f).prod)
      ≤ ((∑ y ∈ Y.toFinset, ∑ x ∈ X.toFinset, g y * f x * G ρ y x) / p) ^ p := by
  have z : ∀ x, (0 : ℝ) ≤ (0 : Λ → ℝ) x := fun _ => le_rfl
  have h1 := four_cap h Y [] [] X hY List.nodup_nil List.nodup_nil hX p (by simpa using pX) (by simpa using pY) g 0 0 f hg z z hf
  rw [R_one h.cons, rs_nil, An_zero, Cr_zero, avg_CrAn h] at h1
  simp only [pw, List.map_nil, List.prod_nil, mul_one, mul_zero, zero_mul, avg_zero, Complex.zero_re, zero_add, add_zero] at h1
  refine h1.trans (le_of_eq ?_)
  congr 2
  symm
  calc _ = ∑ y ∈ Y.toFinset, ∑ x, rs Y g y * rs X f x * G ρ y x := by
        refine sum_congr rfl fun y hy => ?_
        calc _ = ∑ x ∈ X.toFinset, rs Y g y * rs X f x * G ρ y x := sum_congr rfl fun x hx => by
              rw [rs, rs, if_pos (List.mem_toFinset.1 hy), if_pos (List.mem_toFinset.1 hx)]
          _ = _ := sum_subset (subset_univ _) fun x _ hx => by rw [rs, rs, if_neg (show x ∉ X by simpa using hx)]; simp
    _ = _ := sum_subset (subset_univ _) fun y _ hy => sum_eq_zero fun x _ => by rw [rs, if_neg (by simpa using hy)]; simp

end

/-- The elementary step from the capacity of a `2 × 2` matrix to its permanent. -/
theorem two_by_two (D a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h : ∀ g g' f f' : ℝ, 0 ≤ g → 0 ≤ g' → 0 ≤ f → 0 ≤ f' → D * (g * g' * (f * f')) ≤ ((g * f * a + g * f' * b + (g' * f * c + g' * f' * d)) / 2) ^ 2) :
    D ≤ 2 * (a * d + b * c) := by
  have key : ∀ t : ℝ, 0 < t → D * t ≤ (t * a + b) * (t * c + d) := by
    intro t ht
    set p := t * a + b with hp
    set q := t * c + d with hq
    have hp0 : 0 ≤ p := by positivity
    have hq0 : 0 ≤ q := by positivity
    have h1 : ∀ g g' : ℝ, 0 ≤ g → 0 ≤ g' → D * (g * g' * t) ≤ ((g * p + g' * q) / 2) ^ 2 := by
      intro g g' hg hg'
      have := h g g' t 1 hg hg' ht.le zero_le_one
      calc _ = D * (g * g' * (t * 1)) := by ring
        _ ≤ _ := this
        _ = _ := by rw [hp, hq]; ring
    by_contra hc
    have hD : 0 < D * t := lt_of_le_of_lt (mul_nonneg hp0 hq0) (not_le.1 hc)
    rcases hp0.eq_or_lt with h2 | h2
    · have h3 := h1 (q ^ 2 / (D * t) + 1) 1 (by positivity) zero_le_one
      rw [← h2] at h3
      have h4 : D * ((q ^ 2 / (D * t) + 1) * 1 * t) = q ^ 2 + D * t := by
        calc _ = q ^ 2 / (D * t) * (D * t) + D * t := by ring
          _ = _ := by rw [div_mul_cancel₀ _ hD.ne']
      rw [h4] at h3
      nlinarith [sq_nonneg q]
    · rcases hq0.eq_or_lt with h3 | h3
      · have h4 := h1 1 (p ^ 2 / (D * t) + 1) zero_le_one (by positivity)
        rw [← h3] at h4
        have h5 : D * (1 * (p ^ 2 / (D * t) + 1) * t) = p ^ 2 + D * t := by
          calc _ = p ^ 2 / (D * t) * (D * t) + D * t := by ring
            _ = _ := by rw [div_mul_cancel₀ _ hD.ne']
        rw [h5] at h4
        nlinarith [sq_nonneg p]
      · have h4 := h1 q p h3.le h2.le
        have h5 : ((q * p + p * q) / 2) ^ 2 = (p * q) * (p * q) := by ring
        rw [h5] at h4
        have h6 : D * t * (p * q) ≤ p * q * (p * q) := by linarith
        exact hc (le_of_mul_le_mul_right h6 (mul_pos h2 h3))
  rcases ha.eq_or_lt with rfl | ha
  · by_contra hc'
    push Not at hc'
    have h1 : 0 < D - b * c := by nlinarith [mul_nonneg hb hc]
    have h2 := key (b * d / (D - b * c) + 1) (by positivity)
    have h3 : (D - b * c) * (b * d / (D - b * c) + 1) = b * d + (D - b * c) := by field_simp
    nlinarith
  · rcases hb.eq_or_lt with rfl | hb
    · by_contra hc'
      push Not at hc'
      have h1 : 0 < D - a * d := by nlinarith [mul_nonneg ha.le hd]
      have hac : 0 ≤ a * c := by positivity
      set t := (D - a * d) / (a * c + 1) with ht
      have ht0 : 0 < t := by positivity
      have h2 := key t ht0
      have h3 : t * (a * c + 1) = D - a * d := by rw [ht]; field_simp
      have h4 : D * t ≤ t * (a * (t * c + d)) := by linarith
      have h5 : D ≤ a * (t * c + d) := le_of_mul_le_mul_left (by linarith) ht0
      nlinarith
    · have h1 := key (b / a) (by positivity)
      have h2 : (b / a * a + b) * (b / a * c + d) = (b / a) * (2 * (a * d + b * c)) := by field_simp; ring
      rw [h2, mul_comm] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)

section
variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

/-- **Two pairs** (a quartet of electrons): `⟨b*_y b*_{y'} b_{x'} b_x⟩ ≤ 2 (G(y,x) G(y',x') + G(y,x') G(y',x))`, for all sites. -/
theorem quartet (y y' x' x : Λ) : 0 ≤ avg ρ ((b y)ᴴ * (b y')ᴴ * b x' * b x) ∧
    (avg ρ ((b y)ᴴ * (b y')ᴴ * b x' * b x)).re
      ≤ 2 * (G ρ y x * G ρ y' x' + G ρ y x' * G ρ y' x) := by
  have p := G_nonneg h
  refine ⟨((((NN.bd y).mul (NN.bd y')).mul (NN.b x')).mul (NN.b x)).nonneg h, ?_⟩
  have hr : 0 ≤ 2 * (G ρ y x * G ρ y' x' + G ρ y x' * G ρ y' x) := by
    have := p y x; have := p y' x'; have := p y x'; have := p y' x; positivity
  have hb : ∀ z : Λ, b z * b z = 0 := fun z => pa_sq car z
  rcases eq_or_ne y y' with rfl | hy
  · have : (b y)ᴴ * (b y)ᴴ = 0 := by rw [← conjTranspose_mul, hb, conjTranspose_zero]
    rw [this, zero_mul, zero_mul, avg_zero]; simpa using hr
  rcases eq_or_ne x x' with rfl | hx
  · rw [mul_assoc, hb, mul_zero, avg_zero]; simpa using hr
  refine two_by_two _ _ _ _ _ (p y x) (p y x') (p y' x) (p y' x') fun g g' f f' hg hg' hf hf' => ?_
  have h1 := pairs_cap h [y, y'] [x, x'] (by simpa using hy) (by simpa using hx) 2 rfl rfl (fun z => if z = y then g else g')
    (fun z => if z = x then f else f') (fun z => by split_ifs <;> assumption) (fun z => by split_ifs <;> assumption)
  have e : ([y, y'].map fun y => (b y)ᴴ).prod * ([x, x'].map b).prod = (b y)ᴴ * (b y')ᴴ * b x' * b x := by
    have : b x * b x' = b x' * b x := pa_comm car x x'
    simp [this, mul_assoc]
  rw [e] at h1
  have s1 : ∀ F : Λ → ℝ, ∑ z ∈ [y, y'].toFinset, F z = F y + F y' := fun F => by simp [sum_pair hy]
  have s2 : ∀ F : Λ → ℝ, ∑ z ∈ [x, x'].toFinset, F z = F x + F x' := fun F => by simp [sum_pair hx]
  rw [s1, s2, s2] at h1
  simpa [hy.symm, hx.symm] using h1

end

end NoChargedOrder
