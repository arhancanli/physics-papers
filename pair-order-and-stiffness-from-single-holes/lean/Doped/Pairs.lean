import Doped.Chains
import Doped.Smear

/-!
# Pair order of hard-core bosons at every density (`pairs`)

`⟨f, a_x₁ a_x₂ a*_y₁ a*_y₂ f⟩ ≥ κ` for every two disjoint pairs of neighbours, at every distance.
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace Pointwise

namespace Doped

theorem inj4 {α : Type*} {a b c d : α} (h1 : a ≠ b) (h2 : a ≠ c) (h3 : a ≠ d) (h4 : b ≠ c) (h5 : b ≠ d) (h6 : c ≠ d) : Function.Injective ![a, b, c, d] := by
  intro i j h
  have h' := h.symm
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h h1 | exact absurd h h2 | exact absurd h h3 | exact absurd h h4 | exact absurd h h5 | exact absurd h h6 | exact absurd h' h1 | exact absurd h' h2 | exact absurd h' h3 | exact absurd h' h4 | exact absurd h' h5 | exact absurd h' h6

theorem ind_nonneg (p : Prop) [Decidable p] : (0 : ℝ) ≤ if p then 1 else 0 := by split_ifs <;> norm_num

section General
variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

theorem norm_dB_le (x : Λ) (f : Hc Λ) : ‖dB x f‖ ≤ ‖f‖ := by
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg f) |>.2
  have := norm_cd x f; nlinarith [sq_nonneg ‖cB x f‖]

/-- A mean of creators has norm at most one. -/
theorem norm_Dw_le {w : Λ → ℝ} (h0 : ∀ x, 0 ≤ w x) (h1 : ∑ x, w x = 1) (f : Hc Λ) : ‖Dw (fun x => (w x : ℂ)) f‖ ≤ ‖f‖ := by
  rw [Dw_ap]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x, ‖(w x : ℂ) • dB x f‖ ≤ ∑ x, w x * ‖f‖ := sum_le_sum fun x _ => by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h0 x)]
        exact mul_le_mul_of_nonneg_left (norm_dB_le x f) (h0 x)
    _ = ‖f‖ := by rw [← sum_mul, h1, one_mul]

theorem Dw_comm (w w' : Λ → ℂ) (f : Hc Λ) : Dw w (Dw w' f) = Dw w' (Dw w f) := by
  have e : ∀ v v' : Λ → ℂ, Dw v (Dw v' f) = ∑ x, ∑ y, (v x * v' y) • dB x (dB y f) := fun v v' => by
    rw [Dw_ap, Dw_ap]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum, smul_sum]
    exact sum_congr rfl fun y _ => by rw [map_smul, smul_smul]
  rw [e, e, sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_comm, ← Module.End.mul_apply, dd_comm, Module.End.mul_apply]

theorem re_inner_sum_smul {ι κ : Type*} (s : Finset ι) (t : Finset κ) (a : ι → ℝ) (b : κ → ℝ) (F : ι → Hc Λ) (G : κ → Hc Λ) :
    (⟪∑ i ∈ s, (a i : ℂ) • F i, ∑ j ∈ t, (b j : ℂ) • G j⟫_ℂ).re = ∑ i ∈ s, ∑ j ∈ t, a i * b j * (⟪F i, G j⟫_ℂ).re := by
  rw [sum_inner, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]

/-- The mean of `a_x₁ a_x₂ a*_y₁ a*_y₂`. -/
noncomputable def Gd (f : Hc Λ) (x₁ x₂ y₁ y₂ : Λ) : ℝ := (⟪dB x₁ (dB x₂ f), dB y₁ (dB y₂ f)⟫_ℂ).re

theorem Gd_le {f : Hc Λ} (hf : ‖f‖ = 1) (x₁ x₂ y₁ y₂ : Λ) : Gd f x₁ x₂ y₁ y₂ ≤ 1 := by
  have h : ∀ x y, ‖dB x (dB y f)‖ ≤ 1 := fun x y => (norm_dB_le _ _).trans ((norm_dB_le _ _).trans hf.le)
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  exact (mul_le_mul (h _ _) (h _ _) (norm_nonneg _) zero_le_one).trans (by norm_num)

theorem Gd_eq (u : Finset Λ → ℝ) {x₁ x₂ y₁ y₂ : Λ} (h1 : x₁ ≠ x₂) (h2 : y₁ ≠ y₂) (h3 : x₁ ≠ y₁) (h4 : x₁ ≠ y₂) (h5 : x₂ ≠ y₁) (h6 : x₂ ≠ y₂) :
    Gd (rv u) x₁ x₂ y₁ y₂ = GG u y₁ y₂ x₁ x₂ := by
  rw [Gd, GG, hc_inner, Complex.re_sum, ← sum_filter_add_sum_filter_not univ fun S : Finset Λ => x₁ ∈ S ∧ x₂ ∈ S ∧ y₁ ∈ S ∧ y₂ ∈ S]
  have z : ∑ S ∈ univ.filter (fun S : Finset Λ => ¬ (x₁ ∈ S ∧ x₂ ∈ S ∧ y₁ ∈ S ∧ y₂ ∈ S)),
      (conj (dB x₁ (dB x₂ (rv u)) S) * dB y₁ (dB y₂ (rv u)) S).re = 0 := sum_eq_zero fun S hS => by
    have hS := (mem_filter.mp hS).2
    simp only [dB_ap, mem_erase]
    by_cases a1 : x₁ ∈ S
    · by_cases a2 : x₂ ∈ S
      · by_cases a3 : y₁ ∈ S
        · have a4 : y₂ ∉ S := fun a4 => hS ⟨a1, a2, a3, a4⟩
          simp [a4]
        · simp [a3]
      · simp [a2]
    · simp [a1]
  rw [z, add_zero]
  refine sum_nbij' (fun S => (S.erase x₁).erase x₂) (fun T => insert x₁ (insert x₂ T)) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    have hS := (mem_filter.mp hS).2
    simp [hS, h3.symm, h4.symm, h5.symm, h6.symm]
  · intro T hT
    have hT := (mem_filter.mp hT).2
    simp [hT]
  · intro S hS
    have hS := (mem_filter.mp hS).2
    rw [insert_erase (mem_erase.mpr ⟨h1.symm, hS.2.1⟩), insert_erase hS.1]
  · intro T hT
    have hT := (mem_filter.mp hT).2
    rw [erase_insert (by simp [h1, hT.2.2.1]), erase_insert hT.2.2.2]
  · intro S hS
    have hS := (mem_filter.mp hS).2
    have e : (Equiv.swap y₁ x₁ * Equiv.swap y₂ x₂) • ((S.erase x₁).erase x₂) = (S.erase y₁).erase y₂ := by
      ext z
      rw [mul_smul, mem_sw, mem_sw]
      simp only [mem_erase]
      by_cases c1 : z = y₁
      · rw [c1, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h4 h1]; simp
      by_cases c2 : z = x₁
      · rw [c2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2 h5.symm]; simp [h3, h4, h3.symm, h5.symm, hS]
      rw [Equiv.swap_apply_of_ne_of_ne c1 c2]
      by_cases c3 : z = y₂
      · rw [c3, Equiv.swap_apply_left]; simp
      by_cases c4 : z = x₂
      · rw [c4, Equiv.swap_apply_right]; simp [h5, h6, h4.symm, h6.symm, hS]
      rw [Equiv.swap_apply_of_ne_of_ne c3 c4]
      tauto
    rw [e]
    simp only [dB_ap]
    rw [if_pos hS.1, if_pos (mem_erase.mpr ⟨h1.symm, hS.2.1⟩), if_pos hS.2.2.1, if_pos (mem_erase.mpr ⟨h2.symm, hS.2.2.2⟩), rv_ap, rv_ap,
      Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- A mean over two points near `v` and two points near `v'`: coincidences have a small weight. -/
theorem mean_four {a b : Λ → ℝ} (a0 : ∀ x, 0 ≤ a x) (b0 : ∀ x, 0 ≤ b x) (a1 : ∑ x, a x = 1) (b1 : ∑ x, b x = 1) {m g : ℝ} (hb : ∀ x, b x ≤ m)
    (F : Λ → Λ → Λ → Λ → ℝ) (hF : ∀ x₁ x₂ y₁ y₂, 0 < a x₁ → 0 < a x₂ → 0 < b y₁ → 0 < b y₂ →
      F x₁ x₂ y₁ y₂ ≤ g + ((if x₁ = y₁ then 1 else 0) + (if x₁ = y₂ then 1 else 0) + (if x₂ = y₁ then 1 else 0) + (if x₂ = y₂ then 1 else 0))) :
    ∑ x₁, ∑ x₂, ∑ y₁, ∑ y₂, a x₁ * a x₂ * (b y₁ * b y₂) * F x₁ x₂ y₁ y₂ ≤ g + 4 * m := by
  have inner : ∀ x₁ x₂, ∑ y₁, ∑ y₂, b y₁ * b y₂ * (g + ((if x₁ = y₁ then 1 else 0) + (if x₁ = y₂ then 1 else 0) + (if x₂ = y₁ then 1 else 0) + (if x₂ = y₂ then 1 else 0)))
      ≤ g + 4 * m := fun x₁ x₂ => by
    have c1 : ∀ x : Λ, ∑ y₁, ∑ y₂, b y₁ * b y₂ * (if x = y₁ then 1 else 0) = b x := fun x => by
      have : ∀ y₁, ∑ y₂, b y₁ * b y₂ * (if x = y₁ then (1 : ℝ) else 0) = if x = y₁ then b y₁ else 0 := fun y₁ => by
        rw [← sum_mul, ← mul_sum, b1]; split_ifs <;> ring
      simp only [this]; rw [sum_ite_eq univ x b, if_pos (mem_univ _)]
    have c2 : ∀ x : Λ, ∑ y₁, ∑ y₂, b y₁ * b y₂ * (if x = y₂ then 1 else 0) = b x := fun x => by
      rw [sum_comm]; simpa only [mul_comm (b _) (b _)] using c1 x
    have c3 : ∑ y₁, ∑ y₂, b y₁ * b y₂ * g = g := by simp only [← sum_mul, ← mul_sum, b1, mul_one, one_mul]
    simp only [mul_add, sum_add_distrib]
    rw [c1, c2, c1, c2, c3]
    linarith [hb x₁, hb x₂]
  have outer : ∑ x₁, ∑ x₂, a x₁ * a x₂ * (g + 4 * m) = g + 4 * m := by simp only [← sum_mul, ← mul_sum, a1, mul_one, one_mul]
  rw [← outer]
  refine sum_le_sum fun x₁ _ => sum_le_sum fun x₂ _ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (inner x₁ x₂) (mul_nonneg (a0 _) (a0 _)))
  rw [mul_sum]
  refine sum_le_sum fun y₁ _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun y₂ _ => ?_
  rw [mul_assoc]
  rcases (a0 x₁).eq_or_lt with h | h1
  · rw [← h]; simp
  rcases (a0 x₂).eq_or_lt with h | h2
  · rw [← h]; simp
  rcases (b0 y₁).eq_or_lt with h | h3
  · rw [← h]; simp
  rcases (b0 y₂).eq_or_lt with h | h4
  · rw [← h]; simp
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hF _ _ _ _ h1 h2 h3 h4) (by positivity)) (by positivity)
end General

theorem deg_xy (L : ℕ) [NeZero L] (hL : 3 ≤ L) (x : Tor 3 L) : ∑ y, (xy hL).t x y ≤ 6 := by simp only [xy_t]; exact (deg_tn x).le

variable {L : ℕ} [NeZero L]

theorem wk_near (hL : 3 ≤ L) : ∀ (n : ℕ) (v x : Tor 3 L), 0 < wk n v x → Near (xy hL) n v x
  | 0, v, x, h => by
    rw [wk] at h
    by_cases e : x = v
    · rw [e]; exact Near.refl _ _
    · rw [if_neg e] at h; exact absurd h (lt_irrefl _)
  | n + 1, v, x, h => by
    by_cases h1 : 0 < wk n v x
    · exact (wk_near hL n v x h1).mono (Nat.le_succ n)
    have h1 : wk n v x = 0 := le_antisymm (not_lt.mp h1) (wk_nonneg n v x)
    rw [wk, h1, mul_zero, zero_add] at h
    have h2 : 0 < ∑ y, (tn v y : ℝ) * wk n y x := by linarith
    obtain ⟨y, -, h3⟩ := exists_lt_of_sum_lt (by simpa using h2 : ∑ _y : Tor 3 L, (0 : ℝ) < ∑ y, (tn v y : ℝ) * wk n y x)
    have h4 : 0 < wk n y x := (wk_nonneg n y x).lt_of_ne fun e => by rw [← e, mul_zero] at h3; exact lt_irrefl _ h3
    have h5 : 0 < tn v y := Nat.pos_of_ne_zero fun e => by rw [e] at h3; simp at h3
    exact Near.cons (by rw [xy_t]; exact_mod_cast h5) (wk_near hL n y x h4)

noncomputable def bs : Module.End ℂ (Hc (Tor 3 L)) := Cw fun _ => ((Vol 3 L)⁻¹ : ℂ)

theorem norm_be_le (f : Hc (Tor 3 L)) : ‖be f‖ ≤ ‖f‖ := by
  have hV := Vol_pos (d := 3) (L := L)
  have := norm_Dw_le (w := fun _ : Tor 3 L => (Vol 3 L)⁻¹) (fun _ => inv_nonneg.mpr hV.le)
    (by rw [sum_const, card_univ, nsmul_eq_mul]; exact mul_inv_cancel₀ hV.ne') f
  simpa [be] using this

theorem bs_sq (f : Hc (Tor 3 L)) : ‖bs f‖ ^ 2 = (∑ x, ∑ y, ⟪cB x f, cB y f⟫_ℂ).re / Vol 3 L ^ 2 := by
  have h : bs f = ∑ x, (((Vol 3 L)⁻¹ : ℝ) : ℂ) • cB x f := by
    rw [bs, Cw]; simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_congr rfl fun x _ => by rw [← Complex.ofReal_inv, Complex.conj_ofReal]
  have h1 : ‖bs f‖ ^ 2 = (⟪bs f, bs f⟫_ℂ).re := by rw [hc_self, Complex.ofReal_re]
  rw [h1, h, re_inner_sum_smul, Complex.re_sum, sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [Complex.re_sum, sum_div]
  exact sum_congr rfl fun y _ => by rw [div_eq_mul_inv, sq, mul_inv]; ring

theorem be_sq (f : Hc (Tor 3 L)) : ‖bs f‖ ^ 2 - ‖f‖ ^ 2 / Vol 3 L ≤ ‖be f‖ ^ 2 := by
  have hV := Vol_pos (d := 3) (L := L)
  have h : be f = ∑ x, (((Vol 3 L)⁻¹ : ℝ) : ℂ) • dB x f := by
    rw [be, Dw_ap]; exact sum_congr rfl fun x _ => by rw [Complex.ofReal_inv]
  have h1 : ‖be f‖ ^ 2 = (⟪be f, be f⟫_ℂ).re := by rw [hc_self, Complex.ofReal_re]
  rw [h1, h, re_inner_sum_smul, bs_sq, Complex.re_sum, sum_div, sum_comm]
  have e : ‖f‖ ^ 2 / Vol 3 L = ∑ x : Tor 3 L, ∑ y : Tor 3 L, (if x = y then ‖f‖ ^ 2 / Vol 3 L ^ 2 else 0) := by
    simp only [sum_ite_eq, mem_univ, if_true]
    rw [sum_const, card_univ, nsmul_eq_mul, show (Fintype.card (Tor 3 L) : ℝ) = Vol 3 L from rfl]; field_simp
  rw [e, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [Complex.re_sum, sum_div, ← sum_sub_distrib]
  refine sum_le_sum fun y _ => ?_
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos rfl, hc_self, hc_self, Complex.ofReal_re, Complex.ofReal_re, ← sub_div, div_eq_mul_inv, sq (Vol 3 L), mul_inv, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have := norm_cd x f; nlinarith [sq_nonneg ‖dB x f‖]
  · rw [if_neg hxy, sub_zero, inner_cd hxy, div_eq_mul_inv, sq, mul_inv, mul_comm]

/-- **Four sites with a large amplitude**: two near `v`, two near `v'`. -/
theorem four {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : ∃ g : ℝ, 0 < g ∧ ∃ n L₀ : ℕ, ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L), L₀ ≤ L →
    ∀ N : ℕ, N ≤ Fintype.card (Tor 3 L) → 1 ≤ N → 2 * N ≤ Fintype.card (Tor 3 L) → ∀ f, (xy hL).GS N f →
    k ≤ (∑ x, ∑ y, ⟪cB x f, cB y f⟫_ℂ).re / Vol 3 L ^ 2 → ∀ v v' : Tor 3 L, ∃ x₁ x₂ y₁ y₂,
      Near (xy hL) n v x₁ ∧ Near (xy hL) n v x₂ ∧ Near (xy hL) n v' y₁ ∧ Near (xy hL) n v' y₂ ∧
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ x₁ ≠ y₁ ∧ x₁ ≠ y₂ ∧ x₂ ≠ y₁ ∧ x₂ ≠ y₂ ∧ g < Gd f x₁ x₂ y₁ y₂ := by
  set g₁ := k ^ 2 / 8 with hg₁
  have g0 : 0 < g₁ := by positivity
  have g1 : g₁ ≤ 1 / 8 := by rw [hg₁]; nlinarith
  obtain ⟨n, hn⟩ := smear (show 0 < (g₁ / 16) ^ 2 by positivity)
  refine ⟨g₁ / 4, by positivity, n, ⌈32 / g₁⌉₊, fun L _ hL hL₀ N hN h1 h2 f h hc v v' => ?_⟩
  have hV := Vol_pos (d := 3) (L := L)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have hVL : (L : ℝ) ≤ Vol 3 L := by rw [Vol_eq]; exact le_self_pow₀ hL1 (by norm_num)
  have hi : 1 / Vol 3 L ≤ g₁ / 32 := by
    have : 32 / g₁ ≤ Vol 3 L := ((Nat.le_ceil _).trans (by exact_mod_cast hL₀)).trans hVL
    rw [div_le_iff₀ g0] at this
    rw [div_le_iff₀ hV]; linarith
  have hs := hn L hL N hN h1 h2 f h
  have gc0 : ∀ p, 0 ≤ gc f p := fun p => div_nonneg (sq_nonneg _) hV.le
  have lp : ∀ p : Tor 3 L, 0 ≤ lam p ^ n := fun p => pow_nonneg (lam_nonneg p) n
  have near : ∀ w : Tor 3 L, ‖Bw n w f - be f‖ ≤ g₁ / 16 := fun w => by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [smear_eq hN h]
    refine le_trans (div_le_div_of_nonneg_right (sum_le_sum fun p _ => ?_) hV.le) hs
    have : lam p ^ (2 * n) ≤ lam p ^ n := pow_le_pow_of_le_one (lam_nonneg p) (lam_le p) (by omega)
    nlinarith [gc0 p, lp p, mul_le_mul_of_nonneg_right this (gc0 p)]
  have wm : ∀ w x : Tor 3 L, wk n w x ≤ g₁ / 16 := fun w x => by
    refine (wk_le n w x).trans ?_
    rw [← add_sum_erase univ _ (mem_univ (0 : Tor 3 L)), lam_zero, one_pow, add_div]
    have : (∑ p ∈ univ.erase (0 : Tor 3 L), lam p ^ n) / Vol 3 L ≤ (g₁ / 16) ^ 2 :=
      le_trans (div_le_div_of_nonneg_right (sum_le_sum fun p _ => by nlinarith [gc0 p, lp p, mul_nonneg (lp p) (gc0 p)]) hV.le) hs
    nlinarith
  have nf := h.norm
  -- the condensate, twice
  have b1 : ‖be f‖ ≤ 1 := (norm_be_le f).trans nf.le
  have b2 : k / 2 ≤ ‖be f‖ ^ 2 := by
    have := be_sq f
    rw [bs_sq, nf] at this
    have h3 : (1 : ℝ) ^ 2 / Vol 3 L ≤ k / 2 := by rw [one_pow]; refine hi.trans ?_; rw [hg₁]; nlinarith
    linarith
  have b3 : ‖be f‖ ^ 2 ≤ ‖bs (be f)‖ := by
    have h3 : ((‖be f‖ ^ 2 : ℝ) : ℂ) = ⟪f, bs (be f)⟫_ℂ := by rw [← hc_self]; exact Dw_adj _ _ _
    have h4 := norm_inner_le_norm (𝕜 := ℂ) f (bs (be f))
    rw [← h3, nf, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h4
    exact h4
  have b4 : g₁ ≤ ‖be (be f)‖ ^ 2 := by
    have h3 := be_sq (be f)
    have h4 : ‖be f‖ ^ 2 / Vol 3 L ≤ g₁ / 32 := by
      refine le_trans ?_ hi
      exact div_le_div_of_nonneg_right (by nlinarith [norm_nonneg (be f)]) hV.le
    have h5 : (k / 2) ^ 2 ≤ ‖bs (be f)‖ ^ 2 := pow_le_pow_left₀ (by positivity) (b2.trans b3) 2
    have h6 : (k / 2) ^ 2 = 2 * g₁ := by rw [hg₁]; ring
    linarith
  have nB : ∀ (w : Tor 3 L) (u : Hc (Tor 3 L)), ‖Bw n w u‖ ≤ ‖u‖ := fun w u => norm_Dw_le (wk_nonneg n w) (wk_sum n w) u
  have near2 : ∀ w : Tor 3 L, ‖Bw n w (Bw n w f) - be (be f)‖ ≤ g₁ / 8 := fun w => by
    have h3 : Bw n w (Bw n w f) - be (be f) = Bw n w (Bw n w f - be f) + be (Bw n w f - be f) := by
      rw [map_sub, map_sub, show be (Bw n w f) = Bw n w (be f) from Dw_comm _ _ _]; abel
    rw [h3]
    have h4 := (nB w (Bw n w f - be f)).trans (near w)
    have h5 := (norm_be_le (Bw n w f - be f)).trans (near w)
    exact (norm_add_le _ _).trans (by linarith)
  have big : g₁ * (3 / 4) ≤ (⟪Bw n v (Bw n v f), Bw n v' (Bw n v' f)⟫_ℂ).re := by
    set A := Bw n v (Bw n v f)
    set B := Bw n v' (Bw n v' f)
    set Z := be (be f)
    have n1 : ‖B‖ ≤ 1 := (nB _ _).trans ((nB _ _).trans nf.le)
    have n2 : ‖Z‖ ≤ 1 := (norm_be_le _).trans b1
    have e : ⟪A, B⟫_ℂ = ⟪Z, Z⟫_ℂ + ⟪A - Z, B⟫_ℂ + ⟪Z, B - Z⟫_ℂ := by rw [inner_sub_left, inner_sub_right]; ring
    have i1 : -(g₁ / 8) ≤ (⟪A - Z, B⟫_ℂ).re := by
      have h3 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) (A - Z) B))).1
      nlinarith [near2 v, norm_nonneg (A - Z), norm_nonneg B]
    have i2 : -(g₁ / 8) ≤ (⟪Z, B - Z⟫_ℂ).re := by
      have h3 := (abs_le.mp ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) Z (B - Z)))).1
      nlinarith [near2 v', norm_nonneg (B - Z), norm_nonneg Z]
    rw [e, Complex.add_re, Complex.add_re, hc_self, Complex.ofReal_re]; linarith
  by_contra hno
  push_neg at hno
  have exp : ∀ w : Tor 3 L, Bw n w (Bw n w f) = ∑ q : Tor 3 L × Tor 3 L, ((wk n w q.1 * wk n w q.2 : ℝ) : ℂ) • dB q.1 (dB q.2 f) := fun w => by
    rw [Bw, Dw_ap, Dw_ap, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum, smul_sum]
    exact sum_congr rfl fun y _ => by rw [map_smul, smul_smul, Complex.ofReal_mul]
  rw [exp v, exp v', re_inner_sum_smul] at big
  simp only [Fintype.sum_prod_type] at big
  have up := mean_four (wk_nonneg n v) (wk_nonneg n v') (wk_sum n v) (wk_sum n v') (m := g₁ / 16) (g := g₁ / 4) (wm v')
    (fun x₁ x₂ y₁ y₂ => Gd f x₁ x₂ y₁ y₂) fun x₁ x₂ y₁ y₂ p1 p2 p3 p4 => by
      have le1 := Gd_le nf x₁ x₂ y₁ y₂
      have i1 := ind_nonneg (x₁ = y₁)
      have i2 := ind_nonneg (x₁ = y₂)
      have i3 := ind_nonneg (x₂ = y₁)
      have i4 := ind_nonneg (x₂ = y₂)
      by_cases c1 : x₁ = x₂
      · have : Gd f x₁ x₂ y₁ y₂ = 0 := by rw [Gd, c1, ← Module.End.mul_apply, dB_sq]; simp
        rw [this]; linarith
      by_cases c2 : y₁ = y₂
      · have : Gd f x₁ x₂ y₁ y₂ = 0 := by rw [Gd, c2, ← Module.End.mul_apply (dB y₂), dB_sq]; simp
        rw [this]; linarith
      by_cases c3 : x₁ = y₁
      · rw [if_pos c3]; linarith
      by_cases c4 : x₁ = y₂
      · rw [if_pos c4]; linarith
      by_cases c5 : x₂ = y₁
      · rw [if_pos c5]; linarith
      by_cases c6 : x₂ = y₂
      · rw [if_pos c6]; linarith
      have := hno x₁ x₂ y₁ y₂ (wk_near hL n v x₁ p1) (wk_near hL n v x₂ p2) (wk_near hL n v' y₁ p3) (wk_near hL n v' y₂ p4) c1 c2 c3 c4 c5 c6
      rw [if_neg c3, if_neg c4, if_neg c5, if_neg c6]; linarith
  have : g₁ * (3 / 4) ≤ g₁ / 4 + 4 * (g₁ / 16) := big.trans up
  linarith

/-- **Pair order of hard-core bosons at every density.** -/
theorem pairs {δ : ℝ} (hδ : 0 < δ) : ∃ κ : ℝ, 0 < κ ∧ ∃ L₀ : ℕ, ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L), L₀ ≤ L →
    ∀ N : ℕ, N ≤ Fintype.card (Tor 3 L) → δ ≤ N / Vol 3 L → N / Vol 3 L ≤ 1 - δ → ∀ f, (xy hL).GS N f →
    ∀ a : Fin 4 → Tor 3 L, Function.Injective a → 1 ≤ (xy hL).t (a 0) (a 1) → 1 ≤ (xy hL).t (a 2) (a 3) →
    κ ≤ GG (fun S => (f S).re) (a 0) (a 1) (a 2) (a 3) := by
  by_cases hδ1 : 1 < 2 * δ
  · exact ⟨1, one_pos, 0, fun L _ hL _ N _ h1 h2 => absurd (h1.trans h2) (by linarith)⟩
  push_neg at hδ1
  have k0 : 0 < δ * (1 - δ) := mul_pos hδ (by linarith)
  obtain ⟨L₁, hc⟩ := condensate k0
  obtain ⟨g, g0, n, L₂, h4⟩ := four (k := δ * (1 - δ) / 100) (by positivity) (by nlinarith)
  obtain ⟨κ, κ0, hm⟩ := move deg_xy (64 * (n + 1)) (half_pos g0)
  have half : ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L), max L₁ L₂ ≤ L →
      ∀ N : ℕ, N ≤ Fintype.card (Tor 3 L) → δ ≤ N / Vol 3 L → N / Vol 3 L ≤ 1 - δ → 2 * N ≤ Fintype.card (Tor 3 L) → ∀ f, (xy hL).GS N f →
      ∀ a : Fin 4 → Tor 3 L, Function.Injective a → 1 ≤ (xy hL).t (a 0) (a 1) → 1 ≤ (xy hL).t (a 2) (a 3) →
      κ ≤ GG (fun S => (f S).re) (a 0) (a 1) (a 2) (a 3) := fun L _ hL hL₀ N hN d1 d2 h2 f h a ha t1 t2 => by
    have hV := Vol_pos (d := 3) (L := L)
    have h1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun e => by rw [e] at d1; simp at d1; linarith
    have cn := hc L hL ((le_max_left _ _).trans hL₀) N hN (by nlinarith) f h
    obtain ⟨x₁, x₂, y₁, y₂, n1, n2, n3, n4, c1, c2, c3, c4, c5, c6, big⟩ := h4 L hL ((le_max_right _ _).trans hL₀) N hN h1 h2 f h cn (a 2) (a 0)
    obtain ⟨hu, e⟩ := low_of_gs h
    rw [e, Gd_eq _ c1 c2 c3 c4 c5 c6] at big
    by_contra hlt
    push_neg at hlt
    have hz : Function.Injective ![y₁, y₂, x₁, x₂] := inj4 c2 c3.symm c5.symm c4.symm c6.symm c1
    have near : ∀ i, Near (xy hL) (n + 1) (a i) (![y₁, y₂, x₁, x₂] i) := by
      intro i
      fin_cases i
      · exact n3.mono (Nat.le_succ n)
      · exact Near.cons (by rw [(xy hL).symm]; exact t1) n4
      · exact n1.mono (Nat.le_succ n)
      · exact Near.cons (by rw [(xy hL).symm]; exact t2) n2
    obtain ⟨π, p1, p2⟩ := reach ha hz near
    have := hm L hL N hN _ hu π p1 (a 0) (a 1) (a 2) (a 3) hlt.le
    rw [p2, p2, p2, p2] at this
    have this : GG (fun S => (f S).re) y₁ y₂ x₁ x₂ ≤ g / 2 := this
    linarith
  refine ⟨κ, κ0, max L₁ L₂, fun L _ hL hL₀ N hN d1 d2 f h a ha t1 t2 => ?_⟩
  by_cases h2 : 2 * N ≤ Fintype.card (Tor 3 L)
  · exact half L hL hL₀ N hN d1 d2 h2 f h a ha t1 t2
  haveI : Nonempty (Tor 3 L) := ⟨0⟩
  have hV := Vol_pos (d := 3) (L := L)
  have e1 : ((Fintype.card (Tor 3 L) - N : ℕ) : ℝ) / Vol 3 L = 1 - N / Vol 3 L := by
    rw [Nat.cast_sub hN, sub_div, show (Fintype.card (Tor 3 L) : ℝ) = Vol 3 L from rfl, div_self hV.ne']
  have inj : Function.Injective ![a 2, a 3, a 0, a 1] := inj4 (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide)) (ha.ne (by decide))
  have := half L hL hL₀ (Fintype.card (Tor 3 L) - N) (Nat.sub_le _ _) (by rw [e1]; linarith) (by rw [e1]; linarith) (by omega) _ (gs_co _ hN h)
    ![a 2, a 3, a 0, a 1] inj t2 t1
  rw [← GG_co]
  exact this

end Doped
