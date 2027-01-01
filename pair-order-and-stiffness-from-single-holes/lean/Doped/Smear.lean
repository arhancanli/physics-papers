import Doped.Bosons

/-!
# Smearing: a boson that is added near `v` and a boson that is added anywhere

`wk n v x` is the probability that a lazy random walk of `n` steps goes from `v` to `x`. `Bw n v = ∑ x, wk n v x a*_x` and `be = V⁻¹ ∑ x, a*_x`.
In the ground state `‖(Bw n v - be) f‖` is small for large `n`, uniformly in the size of the lattice (`smear`). The input is `master` of `HardCore`.
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace

namespace Doped
variable {L : ℕ} [NeZero L]

theorem sum_tn {R : Type*} [CommRing R] (v : Tor 3 L) (g : Tor 3 L → R) :
    ∑ y, (tn v y : R) * g y = ∑ j : Fin 3, (g (v + ev j) + g (v - ev j)) := by
  simp only [tn, Nat.cast_sum, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_mul, add_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_add_distrib, sum_ite_eq' univ (v + ev j) g, if_pos (mem_univ _)]
  congr 1
  have : ∀ y, (v = y + ev j) = (y = v - ev j) := fun y => propext (by rw [eq_sub_iff_add_eq, eq_comm])
  simp only [this]
  rw [sum_ite_eq' univ (v - ev j) g, if_pos (mem_univ _)]

theorem deg_tn (x : Tor 3 L) : ∑ y, (tn x y : ℝ) = 6 := by
  have := sum_tn (R := ℝ) x fun _ => 1
  simp only [mul_one] at this
  rw [this]; simp; norm_num

noncomputable def wk : ℕ → Tor 3 L → Tor 3 L → ℝ
  | 0, v, x => if x = v then 1 else 0
  | n + 1, v, x => 1 / 2 * wk n v x + 1 / 12 * ∑ y, (tn v y : ℝ) * wk n y x

theorem wk_nonneg : ∀ (n : ℕ) (v x : Tor 3 L), 0 ≤ wk n v x
  | 0, v, x => by rw [wk]; split_ifs <;> norm_num
  | n + 1, v, x => by
    rw [wk]
    have h1 := wk_nonneg n v x
    have h2 : 0 ≤ ∑ y, (tn v y : ℝ) * wk n y x := sum_nonneg fun y _ => mul_nonneg (Nat.cast_nonneg _) (wk_nonneg n y x)
    positivity

theorem wk_sum : ∀ (n : ℕ) (v : Tor 3 L), ∑ x, wk n v x = 1
  | 0, v => by simp [wk]
  | n + 1, v => by
    simp only [wk]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm]
    simp only [← mul_sum, wk_sum n, mul_one, deg_tn]
    norm_num

theorem VneC : (Vol 3 L : ℂ) ≠ 0 := by exact_mod_cast (Vol_pos (d := 3) (L := L)).ne'

/-- The Fourier multiplier of one step. -/
noncomputable def lam (p : Tor 3 L) : ℝ := (1 + Cs p / 3) / 2

theorem re_ge (p x : Tor 3 L) : -1 ≤ (chr p x).re := by
  have := (abs_le.mp (Complex.abs_re_le_norm (chr p x))).1
  rwa [chr_norm] at this

theorem Cs_le (p : Tor 3 L) : Cs p ≤ 3 := by
  have : Cs p ≤ ∑ _j : Fin 3, (1 : ℝ) := sum_le_sum fun j _ => re_le p (ev j)
  simpa using this
theorem Cs_ge (p : Tor 3 L) : -3 ≤ Cs p := by
  have : ∑ _j : Fin 3, (-1 : ℝ) ≤ Cs p := sum_le_sum fun j _ => re_ge p (ev j)
  simpa using this
theorem lam_nonneg (p : Tor 3 L) : 0 ≤ lam p := by have := Cs_ge p; rw [lam]; linarith
theorem lam_le (p : Tor 3 L) : lam p ≤ 1 := by have := Cs_le p; rw [lam]; linarith
theorem lam_zero : lam (0 : Tor 3 L) = 1 := by rw [lam, Cs]; simp [chr_zero]

theorem wk_four (p : Tor 3 L) : ∀ (n : ℕ) (v : Tor 3 L), ∑ x, (wk n v x : ℂ) * chr p x = (lam p : ℂ) ^ n * chr p v
  | 0, v => by
    rw [sum_eq_single_of_mem v (mem_univ v) fun x _ hx => by rw [wk, if_neg hx]; simp, wk, if_pos rfl]; simp
  | n + 1, v => by
    have e1 : ∀ x, ((wk (n + 1) v x : ℝ) : ℂ) * chr p x = 1 / 2 * ((wk n v x : ℂ) * chr p x) + 1 / 12 * ∑ y, (tn v y : ℂ) * ((wk n y x : ℂ) * chr p x) := fun x => by
      rw [wk]; push_cast
      rw [add_mul, mul_assoc, mul_assoc, sum_mul]
      congr 2
      exact sum_congr rfl fun y _ => by ring
    simp only [e1]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, sum_comm, wk_four p n v]
    have e2 : ∀ y, ∑ x, (tn v y : ℂ) * ((wk n y x : ℂ) * chr p x) = (tn v y : ℂ) * ((lam p : ℂ) ^ n * chr p y) := fun y => by
      rw [← mul_sum, wk_four p n y]
    simp only [e2]
    rw [sum_tn]
    have e3 : ∀ j : Fin 3, (lam p : ℂ) ^ n * chr p (v + ev j) + (lam p : ℂ) ^ n * chr p (v - ev j)
        = (lam p : ℂ) ^ n * chr p v * (2 * ((chr p (ev j)).re : ℂ)) := fun j => by
      rw [sub_eq_add_neg, chr_add, chr_add, chr_neg_right, chr_neg]
      have h := Complex.add_conj (chr p (ev j))
      push_cast at h
      linear_combination ((lam p : ℂ) ^ n * chr p v) * h
    simp only [e3]
    rw [← mul_sum, ← mul_sum, pow_succ]
    have e4 : ((lam p : ℝ) : ℂ) = (1 + (∑ j : Fin 3, ((chr p (ev j)).re : ℂ)) / 3) / 2 := by rw [lam, Cs]; push_cast; rfl
    rw [e4]; ring

theorem wk_inv (n : ℕ) (v x : Tor 3 L) : (Vol 3 L : ℂ) * (wk n v x : ℂ) = ∑ p, (lam p : ℂ) ^ n * (chr p v * conj (chr p x)) := by
  have e1 : ∀ p : Tor 3 L, (lam p : ℂ) ^ n * (chr p v * conj (chr p x)) = ∑ z, (wk n v z : ℂ) * (conj (chr p x) * chr p z) := fun p => by
    rw [← mul_assoc, ← wk_four, sum_mul]; exact sum_congr rfl fun z _ => by ring
  simp only [e1]
  rw [sum_comm]
  simp only [← mul_sum, chr_orth']
  simp [mul_comm]

/-- No point is reached with a large probability. -/
theorem wk_le (n : ℕ) (v x : Tor 3 L) : wk n v x ≤ (∑ p : Tor 3 L, lam p ^ n) / Vol 3 L := by
  have hV := Vol_pos (d := 3) (L := L)
  rw [le_div_iff₀ hV, mul_comm]
  have h1 := congrArg norm (wk_inv n v x)
  rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hV.le (wk_nonneg n v x))] at h1
  rw [h1]
  refine (norm_sum_le _ _).trans (le_of_eq (sum_congr rfl fun p _ => ?_))
  rw [norm_mul, norm_mul, RCLike.norm_conj, chr_norm, chr_norm, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (lam_nonneg p)]
  ring

/-- The boson near `v`, and the boson anywhere. -/
noncomputable def Bw (n : ℕ) (v : Tor 3 L) : Module.End ℂ (Hc (Tor 3 L)) := Dw fun x => (wk n v x : ℂ)
noncomputable def be : Module.End ℂ (Hc (Tor 3 L)) := Dw fun _ => ((Vol 3 L)⁻¹ : ℂ)

theorem dB_modes (x : Tor 3 L) (f : Hc (Tor 3 L)) : dB x f = ∑ p, ((Vol 3 L)⁻¹ * conj (chr p x) : ℂ) • Dw (chr p) f := by
  simp only [Dw_ap, smul_sum, smul_smul]
  rw [sum_comm]
  have e : ∀ z : Tor 3 L, ∑ p, ((Vol 3 L)⁻¹ * conj (chr p x) * chr p z : ℂ) • dB z f = (if x = z then (1 : ℂ) else 0) • dB z f := fun z => by
    rw [← sum_smul]; congr 1
    simp only [mul_assoc]
    rw [← mul_sum, chr_orth']
    split_ifs
    · rw [Complex.ofReal_inv]; exact inv_mul_cancel₀ (VneC (L := L))
    · exact mul_zero _
  simp only [e, ite_smul, one_smul, zero_smul]
  rw [sum_ite_eq univ x fun z => dB z f, if_pos (mem_univ _)]

theorem smear_modes (n : ℕ) (v : Tor 3 L) (f : Hc (Tor 3 L)) :
    Bw n v f - be f = ∑ p ∈ univ.erase (0 : Tor 3 L), ((Vol 3 L)⁻¹ * ((lam p : ℂ) ^ n * conj (chr p v)) : ℂ) • Dw (chr p) f := by
  have h1 : Bw n v f = ∑ p, ((Vol 3 L)⁻¹ * ((lam p : ℂ) ^ n * conj (chr p v)) : ℂ) • Dw (chr p) f := by
    rw [Bw, Dw_ap]
    conv_lhs => enter [2, x]; rw [dB_modes x f, smul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    simp only [smul_smul]
    rw [← sum_smul]; congr 1
    have h2 := congrArg conj (wk_four p n v)
    rw [map_sum, map_mul, map_pow, Complex.conj_ofReal] at h2
    rw [← h2, mul_sum]
    exact sum_congr rfl fun x _ => by rw [map_mul, Complex.conj_ofReal]; ring
  rw [h1, ← add_sum_erase univ _ (mem_univ (0 : Tor 3 L)), lam_zero, chr_zero]
  have h3 : be f = ((Vol 3 L)⁻¹ : ℂ) • Dw (chr (0 : Tor 3 L)) f := by
    rw [be, Dw_ap, Dw_ap, smul_sum]
    exact sum_congr rfl fun x _ => by rw [smul_smul, chr_zero, mul_one]
  rw [h3]; simp

variable {hL : 3 ≤ L} {N : ℕ} (hN : N ≤ Fintype.card (Tor 3 L)) {f : Hc (Tor 3 L)} (h : (xy hL).GS N f)
include hN h

theorem smear_eq (n : ℕ) (v : Tor 3 L) :
    ‖Bw n v f - be f‖ ^ 2 = (∑ p ∈ univ.erase (0 : Tor 3 L), lam p ^ (2 * n) * gc f p) / Vol 3 L := by
  have hV := Vol_pos (d := 3) (L := L)
  have h1 : ((‖Bw n v f - be f‖ ^ 2 : ℝ) : ℂ) = (((∑ p ∈ univ.erase (0 : Tor 3 L), lam p ^ (2 * n) * gc f p) / Vol 3 L : ℝ) : ℂ) := by
    rw [← hc_self, smear_modes, sum_inner]
    simp only [inner_sum, inner_smul_left, inner_smul_right, U_U hN h, mul_ite, mul_zero]
    push_cast
    rw [sum_div]
    refine sum_congr rfl fun p hp => ?_
    rw [sum_ite_eq _ p, if_pos hp]
    simp only [map_mul, map_inv₀, map_pow, Complex.conj_ofReal, Complex.conj_conj]
    have h2 := chr_conj p v
    have h3 := VneC (L := L)
    field_simp
    linear_combination ((lam p : ℂ) ^ n * (lam p : ℂ) ^ n * (gc f p : ℂ)) * h2
  exact_mod_cast h1

theorem G_le : Gb f ≤ N / Vol 3 L :=
  (re_inner_le_half _ _).trans (by rw [dens hN h, dens hN h]; linarith)

theorem corner {p : Tor 3 L} (hp : p ≠ 0) (hS : ¬ (0 ≤ Cs p ∧ 0 < wt2 p)) : lam p ≤ 2 / 3 := by
  by_cases h1 : 0 ≤ Cs p
  · have h2 := Aw_corner (η := 1) (fun h2 => hS ⟨h1, h2⟩) hp
    rw [Aw_Cs] at h2; rw [lam]; linarith
  · rw [lam]; push_neg at h1; linarith

omit hN h in
theorem inv_sqrt_le {p : Tor 3 L} (hw : 0 < wt2 p) : 1 / √(wt2 p) ≤ (L : ℝ) / 2 * (1 / (mxd (p + p) : ℝ)) := by
  have hL0 : (0 : ℝ) < L := Lpos
  have m1 : (1 : ℝ) ≤ mxd (p + p) := by exact_mod_cast dbl_pos hw
  have h1 := eps_mx (p + p)
  have h2 : (2 * (mxd (p + p) : ℝ) / L) ≤ √(wt2 p) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [wt2_dbl, div_pow, mul_pow]
    calc 2 ^ 2 * (mxd (p + p) : ℝ) ^ 2 / (L : ℝ) ^ 2 = 16 * (mxd (p + p) : ℝ) ^ 2 / (L : ℝ) ^ 2 / 4 := by ring
      _ ≤ _ := by linarith
  calc 1 / √(wt2 p) ≤ 1 / (2 * (mxd (p + p) : ℝ) / L) := one_div_le_one_div_of_le (by positivity) h2
    _ = _ := by field_simp

omit hN h in
theorem sum_mxd : ∑ q : Tor 3 L, 1 / (mxd q : ℝ) ≤ 6 * (L : ℝ) ^ 2 := by
  have hL0 : (0 : ℝ) < L := Lpos
  have hL1 : 1 ≤ L := NeZero.one_le
  set n := (L - 1) / 2 with hn
  have h1 : 2 * n + 1 ≤ L := by omega
  have h2 : L ≤ 2 * (n + 1) := by omega
  rw [← sum_filter_add_sum_filter_not univ fun q : Tor 3 L => mxd q ≤ n]
  have h3 := shell1 h1
  have h1' : 2 * (n : ℝ) + 1 ≤ L := by exact_mod_cast h1
  have h2' : (L : ℝ) ≤ 2 * (n + 1) := by exact_mod_cast h2
  have h4 : ∑ q ∈ univ.filter (fun q : Tor 3 L => ¬ mxd q ≤ n), 1 / (mxd q : ℝ) ≤ 2 * (L : ℝ) ^ 2 := by
    calc _ ≤ ∑ q ∈ univ.filter (fun q : Tor 3 L => ¬ mxd q ≤ n), 2 / (L : ℝ) := by
          refine sum_le_sum fun q hq => ?_
          have h5 : (n : ℝ) + 1 ≤ mxd q := by exact_mod_cast Nat.lt_of_not_le (mem_filter.mp hq).2
          rw [div_le_div_iff₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) hL0]; linarith
      _ ≤ ∑ q : Tor 3 L, 2 / (L : ℝ) := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = _ := by
          rw [sum_const, card_univ, nsmul_eq_mul, show (Fintype.card (Tor 3 L) : ℝ) = (L : ℝ) ^ 3 from Vol_eq]; field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

omit hN h in
theorem fiber (q : Tor 3 L) : #(univ.filter fun p : Tor 3 L => p + p = q) ≤ 8 := by
  rcases (univ.filter fun p : Tor 3 L => p + p = q).eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [h0]; simp
  refine le_trans (card_le_card_of_injOn (fun p => p - p₀) ?_ fun a _ b _ hab => sub_left_injective hab) card_zeros
  intro p hp
  have h1 := (mem_filter.mp hp).2
  have h2 := (mem_filter.mp hp₀).2
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq]
  rw [wt2_dbl, show p - p₀ + (p - p₀) = (p + p) - (p₀ + p₀) by abel, h1, h2, sub_self, eps]
  simp

omit hN h in
/-- The sum over momenta, with the factor `lam ^ n`. -/
theorem sum_modes {e : ℝ} (he : 0 ≤ e) (he4 : e ≤ 1 / 4) (n : ℕ) :
    ∑ p ∈ univ.filter (fun p : Tor 3 L => 0 ≤ Cs p ∧ 0 < wt2 p), lam p ^ n * (1 / √(wt2 p)) ≤ Vol 3 L * (7 * e ^ 2 + 24 * (1 - e ^ 2) ^ n) := by
  have hL0 : (0 : ℝ) < L := Lpos
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have e2 : 0 ≤ 1 - e ^ 2 := by nlinarith
  rw [Vol_eq, ← sum_filter_add_sum_filter_not _ fun p : Tor 3 L => 1 - e ^ 2 < lam p, mul_add]
  refine add_le_add ?_ ?_
  · set r := ⌊e * L⌋₊ with hr
    have r1 : (r : ℝ) ≤ e * L := Nat.floor_le (by positivity)
    have r2 : (4 : ℝ) * r ≤ L := by nlinarith
    have r2' : 4 * r ≤ L := by exact_mod_cast r2
    have h1 : ∀ p ∈ (univ.filter fun p : Tor 3 L => 0 ≤ Cs p ∧ 0 < wt2 p).filter (fun p => 1 - e ^ 2 < lam p),
        mxd p ≤ r ∧ lam p ^ n * (1 / √(wt2 p)) ≤ (L : ℝ) / 4 * (1 / (mxd p : ℝ)) := fun p hp => by
      have h2 := (mem_filter.mp (mem_filter.mp hp).1).2.2
      have h3 := (mem_filter.mp hp).2
      have h4 : eps p = 12 * (1 - lam p) := by
        rw [eps_eq, lam, Cs, sum_sub_distrib, ← mul_sum]; simp; ring
      have h5 := eps_mx p
      have h6 : mxd p ≤ r := by
        refine Nat.le_floor ?_
        rw [h4, div_le_iff₀ (by positivity)] at h5
        refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
        nlinarith [sq_nonneg (L : ℝ), mul_lt_mul_of_pos_right h3 (show (0 : ℝ) < (L : ℝ) ^ 2 by positivity)]
      refine ⟨h6, ?_⟩
      have h7 := (mx_le p r).mp h6
      have h8 : mxd (p + p) = 2 * mxd p := by
        have a0 := dz_dbl (k := p 0) (by have := h7 0; omega)
        have a1 := dz_dbl (k := p 1) (by have := h7 1; omega)
        have a2 := dz_dbl (k := p 2) (by have := h7 2; omega)
        simp only [mxd, Pi.add_apply, a0, a1, a2]; omega
      calc lam p ^ n * (1 / √(wt2 p)) ≤ 1 * ((L : ℝ) / 2 * (1 / (mxd (p + p) : ℝ))) :=
            mul_le_mul (pow_le_one₀ (lam_nonneg p) (lam_le p)) (inv_sqrt_le h2) (by positivity) zero_le_one
        _ = _ := by rw [h8]; push_cast; rw [one_mul, one_div, one_div, mul_inv]; ring
    calc _ ≤ ∑ p ∈ (univ.filter fun p : Tor 3 L => 0 ≤ Cs p ∧ 0 < wt2 p).filter (fun p => 1 - e ^ 2 < lam p), (L : ℝ) / 4 * (1 / (mxd p : ℝ)) :=
          sum_le_sum fun p hp => (h1 p hp).2
      _ ≤ ∑ p ∈ univ.filter (fun p : Tor 3 L => mxd p ≤ r), (L : ℝ) / 4 * (1 / (mxd p : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg (fun p hp => mem_filter.mpr ⟨mem_univ _, (h1 p hp).1⟩) fun _ _ _ => by positivity
      _ ≤ (L : ℝ) / 4 * (13 * r * (r + 1)) := by
          rw [← mul_sum]
          refine mul_le_mul_of_nonneg_left (shell1 ?_) (by positivity)
          rcases Nat.eq_zero_or_pos r with h0 | h0
          · rw [h0]; exact NeZero.one_le
          · omega
      _ ≤ (L : ℝ) / 4 * (26 * (e * L) ^ 2) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have r3 : (r : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero r
          have r4 : (r : ℝ) ^ 2 ≤ (e * L) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg r) r1 2
          nlinarith
      _ ≤ _ := by nlinarith [mul_nonneg (pow_nonneg hL0.le 3) (sq_nonneg e)]
  · calc _ ≤ ∑ p ∈ (univ.filter fun p : Tor 3 L => 0 ≤ Cs p ∧ 0 < wt2 p).filter (fun p => ¬ 1 - e ^ 2 < lam p),
            (1 - e ^ 2) ^ n * ((L : ℝ) / 2 * (1 / (mxd (p + p) : ℝ))) := by
          refine sum_le_sum fun p hp => mul_le_mul ?_ (inv_sqrt_le (mem_filter.mp (mem_filter.mp hp).1).2.2) (by positivity) (pow_nonneg e2 n)
          exact pow_le_pow_left₀ (lam_nonneg p) (not_lt.mp (mem_filter.mp hp).2) n
      _ ≤ ∑ p : Tor 3 L, (1 - e ^ 2) ^ n * ((L : ℝ) / 2 * (1 / (mxd (p + p) : ℝ))) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => mul_nonneg (pow_nonneg e2 n) (by positivity)
      _ = (1 - e ^ 2) ^ n * ((L : ℝ) / 2 * ∑ p : Tor 3 L, 1 / (mxd (p + p) : ℝ)) := by rw [← mul_sum, ← mul_sum]
      _ ≤ (1 - e ^ 2) ^ n * ((L : ℝ) / 2 * (8 * (6 * (L : ℝ) ^ 2))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (pow_nonneg e2 n)
          refine le_trans ?_ (mul_le_mul_of_nonneg_left sum_mxd (by norm_num))
          rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := fun p : Tor 3 L => p + p) (fun _ _ => mem_univ _), mul_sum]
          refine sum_le_sum fun q _ => ?_
          calc _ = ∑ p ∈ univ.filter (fun p : Tor 3 L => p + p = q), 1 / (mxd q : ℝ) :=
                sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
            _ ≤ _ := by
                rw [sum_const, nsmul_eq_mul]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast fiber q) (by positivity)
      _ = _ := by ring

theorem smear_bound (h1 : 1 ≤ N) (h2 : 2 * N ≤ Fintype.card (Tor 3 L)) {μ e : ℝ} (hμ : 0 < μ) (he : 0 ≤ e) (he4 : e ≤ 1 / 4) (n : ℕ) :
    (∑ p ∈ univ.erase (0 : Tor 3 L), lam p ^ n * (gc f p + 1)) / Vol 3 L
      ≤ 3 * (2 / 3) ^ n + 9 / 2 / μ ^ 2 + (2 / 3 * μ + 4) * (7 * e ^ 2 + 24 * (1 - e ^ 2) ^ n) := by
  have hV := Vol_pos (d := 3) (L := L)
  have hr0 : 0 < (N : ℝ) / Vol 3 L := div_pos (by exact_mod_cast h1) hV
  have hr1 : (N : ℝ) / Vol 3 L ≤ 1 / 2 := by
    rw [div_le_iff₀ hV]; have : 2 * (N : ℝ) ≤ Vol 3 L := by rw [Vol]; exact_mod_cast h2
    linarith
  have g0 := G_nonneg hN h
  have g1 := G_le hN h
  have cz : ∀ {p : Tor 3 L}, p ≠ 0 → ¬ (0 ≤ Cs p ∧ 0 < wt2 p) → lam p ≤ 2 / 3 := fun hp hS => corner hN h hp hS
  set S := univ.filter fun p : Tor 3 L => 0 ≤ Cs p ∧ 0 < wt2 p with hS
  have gcl : ∀ p, gc f p + 1 ≤ ga f p + 2 := fun p => by rw [gc_eq hN h]; linarith
  have m := master hN h h1 h2 S (Mb := 18) (by norm_num) fun p hp => by
    have hc := (mem_filter.mp hp).2.1
    have hc3 := Cs_le p
    refine ⟨hc, ?_⟩
    have a1 : Gb f / (N / Vol 3 L) ≤ 1 := (div_le_one hr0).mpr g1
    have a2 : 0 ≤ Gb f / (N / Vol 3 L) := div_nonneg g0 hr0.le
    have a3 : Gb f ^ 2 ≤ 1 / 4 := by nlinarith
    have a4 : Cs p * Gb f ^ 2 ≤ 3 * (1 / 4) := mul_le_mul hc3 a3 (sq_nonneg _) (by norm_num)
    have a5 : 0 ≤ Cs p * (1 - 2 * (N / Vol 3 L)) ^ 2 := mul_nonneg hc (sq_nonneg _)
    have a6 : (1 - 2 * (N / Vol 3 L)) * (Gb f / (N / Vol 3 L)) ≤ 1 * 1 := mul_le_mul (by linarith) a1 a2 (by norm_num)
    nlinarith
  have s1 : ∑ p ∈ (univ.erase (0 : Tor 3 L)).filter (fun p => ¬ (0 ≤ Cs p ∧ 0 < wt2 p)), lam p ^ n * (gc f p + 1) ≤ (2 / 3) ^ n * (3 * Vol 3 L) := by
    calc _ ≤ ∑ p ∈ (univ.erase (0 : Tor 3 L)).filter (fun p => ¬ (0 ≤ Cs p ∧ 0 < wt2 p)), (2 / 3 : ℝ) ^ n * (ga f p + 2) := by
          refine sum_le_sum fun p hp => ?_
          have hp1 := mem_filter.mp hp
          have hp2 := cz (mem_erase.mp hp1.1).1 hp1.2
          have : 0 ≤ gc f p + 1 := by have : 0 ≤ gc f p := div_nonneg (sq_nonneg _) hV.le
                                      linarith
          exact mul_le_mul (pow_le_pow_left₀ (lam_nonneg p) hp2 n) (gcl p) this (by positivity)
      _ ≤ ∑ p : Tor 3 L, (2 / 3 : ℝ) ^ n * (ga f p + 2) := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => by
          have := ga_nonneg (ψ := f) p; positivity
      _ = (2 / 3 : ℝ) ^ n * (N + Vol 3 L * 2) := by
          rw [← mul_sum, sum_add_distrib, sum_ga hN h, sum_const, card_univ, nsmul_eq_mul]; rfl
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_iff₀ hV] at hr1; linarith
  have s2 : ∑ p ∈ (univ.erase (0 : Tor 3 L)).filter (fun p => 0 ≤ Cs p ∧ 0 < wt2 p), lam p ^ n * (gc f p + 1)
      ≤ 1 / (3 * μ ^ 2) * (3 / 4 * 18 * (Vol 3 L * Gb f)) + (2 / 3 * μ + 4) * (Vol 3 L * (7 * e ^ 2 + 24 * (1 - e ^ 2) ^ n)) := by
    have tp : ∀ p ∈ S, lam p ^ n * (ga f p + 2) ≤ 1 / (3 * μ ^ 2) * (ws p * ga f p ^ 3) + (2 / 3 * μ + 4) * (lam p ^ n * (1 / √(wt2 p))) := fun p hp => by
      have hp1 := (mem_filter.mp hp).2
      have l0 : 0 < lam p := by rw [lam]; linarith [hp1.1]
      have l1 : 0 < lam p ^ n := pow_pos l0 n
      have l2 : lam p ^ n ≤ 1 := pow_le_one₀ l0.le (lam_le p)
      have w0 : 0 < √(wt2 p) := Real.sqrt_pos.mpr hp1.2
      have a1 := mode_le l1 hp1.2 (ga_nonneg (ψ := f) p) hμ
      have a2 : lam p ^ n * √(lam p ^ n / wt2 p) ≤ lam p ^ n * (1 / √(wt2 p)) := by
        refine mul_le_mul_of_nonneg_left ?_ l1.le
        rw [Real.sqrt_div l1.le]
        exact div_le_div_of_nonneg_right (Real.sqrt_le_one.mpr l2) w0.le
      have a3 : √(wt2 p) ≤ 2 := by
        rw [Real.sqrt_le_left (by norm_num)]
        have : wt2 p ≤ ∑ _j : Fin 3, (1 : ℝ) := sum_le_sum fun j _ => by
          have := Complex.abs_im_le_norm (chr p (ev j))
          rw [chr_norm] at this
          rw [← sq_abs]; nlinarith [abs_nonneg (chr p (ev j)).im]
        simp at this; linarith
      have a4 : 1 / 2 ≤ 1 / √(wt2 p) := one_div_le_one_div_of_le w0 a3
      have a5 := mul_le_mul_of_nonneg_left a4 l1.le
      have a6 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 2 / 3 * μ by positivity)
      have a7 : ws p = wt2 p := rfl
      rw [a7]; nlinarith
    calc _ ≤ ∑ p ∈ S, lam p ^ n * (ga f p + 2) := by
          refine (sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (gcl p) (pow_nonneg (lam_nonneg p) n)).trans ?_
          refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => ?_
          · rw [hS]; exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
          · have := ga_nonneg (ψ := f) p; have := lam_nonneg p; positivity
      _ ≤ _ := sum_le_sum tp
      _ ≤ _ := by
          rw [sum_add_distrib, ← mul_sum, ← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left m (by positivity)) (mul_le_mul_of_nonneg_left (sum_modes he he4 n) (by positivity))
  rw [← sum_filter_add_sum_filter_not _ fun p : Tor 3 L => 0 ≤ Cs p ∧ 0 < wt2 p, div_le_iff₀ hV]
  have g2 : 1 / (3 * μ ^ 2) * (3 / 4 * 18 * (Vol 3 L * Gb f)) ≤ 9 / 2 / μ ^ 2 * Vol 3 L := by
    have : 1 / (3 * μ ^ 2) * (3 / 4 * 18 * (Vol 3 L * Gb f)) = 9 / 2 / μ ^ 2 * (Vol 3 L * Gb f) := by field_simp; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  nlinarith

omit hN h in
/-- **Smearing.** For large `n` the sum is small, for every size of the lattice. -/
theorem smear {ε : ℝ} (hε : 0 < ε) : ∃ n : ℕ, ∀ (L : ℕ) [NeZero L] (hL : 3 ≤ L) (N : ℕ), N ≤ Fintype.card (Tor 3 L) → 1 ≤ N →
    2 * N ≤ Fintype.card (Tor 3 L) → ∀ f, (xy hL).GS N f →
    (∑ p ∈ univ.erase (0 : Tor 3 L), lam p ^ n * (gc f p + 1)) / Vol 3 L ≤ ε := by
  set μ := √(18 / ε) with hμ
  have μ0 : 0 < μ := Real.sqrt_pos.mpr (by positivity)
  have μ2 : μ ^ 2 = 18 / ε := Real.sq_sqrt (by positivity)
  set C := 2 / 3 * μ + 4 with hC
  have C0 : 0 < C := by positivity
  set e := √(min (1 / 16) (ε / (28 * C))) with he
  have m0 : 0 < min (1 / 16) (ε / (28 * C)) := lt_min (by norm_num) (by positivity)
  have e0 : 0 < e := Real.sqrt_pos.mpr m0
  have e2 : e ^ 2 = min (1 / 16) (ε / (28 * C)) := Real.sq_sqrt m0.le
  have e4 : e ≤ 1 / 4 := by
    have : e ^ 2 ≤ 1 / 16 := e2 ▸ min_le_left _ _
    nlinarith
  have e5 : C * (7 * e ^ 2) ≤ ε / 4 := by
    have : e ^ 2 ≤ ε / (28 * C) := e2 ▸ min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at this; linarith
  have t1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ)) (by norm_num) (by norm_num)).const_mul 3
  have t2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - e ^ 2) (by nlinarith) (by nlinarith [pow_pos e0 2])).const_mul (C * 24)
  rw [mul_zero] at t1 t2
  obtain ⟨n, n1, n2⟩ := ((t1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (t2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists
  refine ⟨n, fun L _ hL N hN h1 h2 f h => (smear_bound hN h h1 h2 μ0 e0.le e4 n).trans ?_⟩
  have : 9 / 2 / μ ^ 2 = ε / 4 := by rw [μ2]; field_simp; norm_num
  rw [this]
  nlinarith

end Doped
