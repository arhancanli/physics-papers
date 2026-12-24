/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTLocal
import Mathlib.Analysis.Fourier.ZMod

/-!
# Lattice Green function and the infrared bound at one point

`G x = V⁻¹ ∑_{q ≠ 0} cos(q·x) / eps q`. It satisfies `-Δ G = δ₀ - 1/V` and has mean `0`. With `h = G` in `infrared_form` no Fourier transform of the
spins is needed. Results, `C` the mean of `Ψ` at a bond, `f` the indicator of the favoured colour, `M` its average over the torus:

* `bond_var_le`: `d ⟨(f_x - f_y)²⟩ ≤ C` for a bond;
* `C_le`: `(1 - 1/d) C ≤ c`, in dimension 3 `C ≤ (3/2) c`;
* `finite_volume_bound`: `⟨f_0⟩ - ⟨M²⟩ ≤ (3/2) c G(0)` in dimension 3: the inequality `θ (1 - θ) ≤ K(w)` of the paper before the limit.
-/

open Finset ComplexConjugate

namespace Potts
variable {d n : ℕ} [NeZero n]

section character
/-- `e^{iq·x}`, `q` in units of `2π/(2n)`. -/
noncomputable def chr (p x : Tor d n) : ℂ := ZMod.stdAddChar (∑ j, p j * x j)
theorem chr_comm (p x : Tor d n) : chr p x = chr x p := by rw [chr, chr]; congr 1; exact sum_congr rfl fun _ _ => mul_comm _ _
theorem chr_add (p x y : Tor d n) : chr p (x + y) = chr p x * chr p y := by
  rw [chr, chr, chr, ← AddChar.map_add_eq_mul, ← sum_add_distrib]; simp only [Pi.add_apply, mul_add]
theorem chr_norm (p x : Tor d n) : ‖chr p x‖ = 1 := by rw [chr, ZMod.stdAddChar_apply]; exact Circle.norm_coe _
theorem chr_ne_zero (p x : Tor d n) : chr p x ≠ 0 := norm_ne_zero_iff.mp (by rw [chr_norm]; exact one_ne_zero)
theorem chr_conj (p x : Tor d n) : conj (chr p x) * chr p x = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, chr_norm]; norm_num
theorem chr_zero (x : Tor d n) : chr 0 x = 1 := by
  rw [chr, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 2 * n))]; congr 1; exact sum_eq_zero fun j _ => zero_mul _
theorem chr_neg (p x : Tor d n) : chr p (-x) = conj (chr p x) := by
  have h : chr p (-x) * chr p x = 1 := by rw [← chr_add, neg_add_cancel, chr_comm, chr_zero]
  exact mul_right_cancel₀ (chr_ne_zero p x) (h.trans (chr_conj p x).symm)
theorem chr_ev (p : Tor d n) (j : Fin d) : chr p (Pi.single j 1) = ZMod.stdAddChar (p j) := by
  rw [chr]; congr 1
  rw [sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one]
  · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
  · simp

/-- `eps q = 2 ∑_j (1 - cos q_j)`. -/
noncomputable def eps (p : Tor d n) : ℝ := ∑ j, (2 - 2 * (chr p (Pi.single j 1)).re)
theorem re_le (p x : Tor d n) : (chr p x).re ≤ 1 := (Complex.re_le_norm _).trans (chr_norm p x).le
theorem eps_pos {q : Tor d n} (hq : q ≠ 0) : 0 < eps q := by
  obtain ⟨j, hj⟩ : ∃ j, q j ≠ 0 := by by_contra h; push Not at h; exact hq (funext h)
  refine sum_pos' (fun i _ => by linarith [re_le q (Pi.single i 1)]) ⟨j, mem_univ j, ?_⟩
  have h1 : (chr q (Pi.single j 1)).re ≠ 1 := fun h => by
    have h2 := Complex.normSq_eq_norm_sq (chr q (Pi.single j 1))
    rw [chr_norm, Complex.normSq_apply, h] at h2
    have h3 : (chr q (Pi.single j 1)).im = 0 := by nlinarith
    have h4 : chr q (Pi.single j 1) = 1 := Complex.ext h (by rw [h3]; rfl)
    rw [chr_ev, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 2 * n))] at h4
    exact hj (ZMod.injective_stdAddChar h4)
  linarith [lt_of_le_of_ne (re_le q (Pi.single j 1)) h1]

theorem sum_chr {x : Tor d n} (hx : x ≠ 0) : ∑ q, chr q x = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by by_contra h; push Not at h; exact hx (funext h)
  have h1 : ∑ q, chr q x = (∑ q, chr q x) * ZMod.stdAddChar (x j) := by
    rw [sum_mul]
    refine (Fintype.sum_equiv (Equiv.addRight (Pi.single j 1 : Tor d n)) _ _ fun q => ?_).symm
    rw [Equiv.coe_addRight, chr_comm (q + _), chr_add, chr_ev, chr_comm x q]
  have h2 : ZMod.stdAddChar (x j) ≠ (1 : ℂ) := fun h => by
    rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := 2 * n))] at h
    exact hj (ZMod.injective_stdAddChar h)
  have h3 : (∑ q, chr q x) * (1 - ZMod.stdAddChar (x j)) = 0 := by rw [mul_sub, mul_one, ← h1, sub_self]
  exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 h2.symm)
end character

/-- Minus the lattice Laplacian. -/
noncomputable def lap (h : Tor d n → ℝ) (x : Tor d n) : ℝ := ∑ j, (2 * h x - h (x + Pi.single j 1) - h (x - Pi.single j 1))

/-- Summation by parts. -/
theorem sum_grad (h f : Tor d n → ℝ) : ∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) * (f (bs e) - f (bt e)) = ∑ x, lap h x * f x := by
  have h1 : ∀ j : Fin d, ∑ x : Tor d n, (h x - h (x + Pi.single j 1)) * f (x + Pi.single j 1) = ∑ x : Tor d n, (h (x - Pi.single j 1) - h x) * f x :=
    fun j => Fintype.sum_equiv (Equiv.addRight (Pi.single j 1 : Tor d n)) _ _ fun x => by simp only [Equiv.coe_addRight, add_sub_cancel_right]
  simp only [lap, sum_mul]
  rw [Fintype.sum_prod_type, sum_comm, sum_comm (s := (univ : Finset (Tor d n)))]
  refine sum_congr rfl fun j _ => ?_
  simp only [bs, bt, mul_sub, sum_sub_distrib]
  rw [h1 j, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

/-- Number of sites. -/
noncomputable def Vo (d n : ℕ) [NeZero n] : ℝ := Fintype.card (Tor d n)
theorem Vo_pos : 0 < Vo d n := by unfold Vo; exact_mod_cast Fintype.card_pos

/-- The lattice Green function without its zero mode. -/
noncomputable def Gr (x : Tor d n) : ℝ := (Vo d n)⁻¹ * ∑ q ∈ univ.erase (0 : Tor d n), (chr q x).re / eps q

theorem lap_Gr (x : Tor d n) : lap Gr x = (if x = 0 then 1 else 0) - (Vo d n)⁻¹ := by
  have h1 : ∀ q ∈ univ.erase (0 : Tor d n), ∑ j, (2 * ((chr q x).re / eps q) - (chr q (x + Pi.single j 1)).re / eps q
      - (chr q (x - Pi.single j 1)).re / eps q) = (chr q x).re := by
    intro q hq
    have he := (eps_pos (ne_of_mem_erase hq)).ne'
    have h2 : ∀ j, 2 * ((chr q x).re / eps q) - (chr q (x + Pi.single j 1)).re / eps q - (chr q (x - Pi.single j 1)).re / eps q
        = (chr q x).re / eps q * (2 - 2 * (chr q (Pi.single j 1)).re) := by
      intro j
      rw [sub_eq_add_neg x, chr_add, chr_add, chr_neg, Complex.mul_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    simp_rw [h2]
    rw [← mul_sum]; exact div_mul_cancel₀ _ he
  have h3 : lap Gr x = (Vo d n)⁻¹ * ∑ q ∈ univ.erase (0 : Tor d n), (chr q x).re := by
    rw [← sum_congr rfl h1, sum_comm, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [Gr, sum_sub_distrib, mul_sub, ← mul_sum]; ring
  have h4 : ∑ q ∈ univ.erase (0 : Tor d n), (chr q x).re = (if x = 0 then Vo d n else 0) - 1 := by
    rw [sum_erase_eq_sub (mem_univ _), chr_zero, Complex.one_re, ← Complex.re_sum]
    congr 1
    split_ifs with hx
    · subst hx
      have : ∀ q : Tor d n, chr q 0 = 1 := fun q => by rw [chr_comm, chr_zero]
      simp only [this]
      rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Vo]; exact Complex.natCast_re _
    · rw [sum_chr hx, Complex.zero_re]
  rw [h3, h4]
  have := (Vo_pos (d := d) (n := n)).ne'
  split_ifs <;> field_simp <;> ring

theorem sum_Gr : ∑ x : Tor d n, Gr x = 0 := by
  simp only [Gr]
  rw [← mul_sum, sum_comm]
  refine mul_eq_zero_of_right _ (sum_eq_zero fun q hq => ?_)
  rw [← sum_div, ← Complex.re_sum, sum_congr rfl fun x _ => chr_comm q x, sum_chr (ne_of_mem_erase hq), Complex.zero_re, zero_div]

theorem Gr_zero : (Gr (0 : Tor d n)) = (Vo d n)⁻¹ * ∑ q ∈ univ.erase (0 : Tor d n), 1 / eps q := by
  rw [Gr]; congr 1
  exact sum_congr rfl fun q _ => by rw [chr_comm, chr_zero, Complex.one_re]

variable {T : Type*} [Fintype T] [DecidableEq T]

theorem Psi_nonneg {w : ℝ} (hw : 0 < w) (a b : Option T) : 0 ≤ Psi w a b := by
  have h1 : 0 ≤ Pq w a b := by rcases a with _ | a <;> rcases b with _ | b <;> simp only [Pq] <;> positivity
  have h2 : 0 ≤ cw T w := by unfold cw; positivity
  have h3 := Wq_pos hw a b
  unfold Psi; positivity

/-- The infrared bound for expectations. `C` is the mean of `Ψ` at any bond. -/
theorem infrared_av [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (h : Tor d n → ℝ) (e0 : Tor d n × Fin d) :
    av w ζ (fun s : Tor d n → Option T => (∑ x, lap h x * fav (s x)) ^ 2)
      ≤ (∑ x, lap h x * h x) * av w ζ fun s : Tor d n → Option T => Psi w (s (bs e0)) (s (bt e0)) := by
  have h1 := div_le_div_of_nonneg_right (infrared_form (T := T) hw ζ h) (Zp_pos (T := T) (d := d) (n := n) hw ζ).le
  have h2 : ∀ s : Tor d n → Option T, ∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) * (fav (s (bs e)) - fav (s (bt e)))
      = ∑ x, lap h x * fav (s x) := fun s => sum_grad h fun x => fav (s x)
  simp only [h2] at h1
  refine h1.trans (le_of_eq ?_)
  have h3 : av w ζ (fun s : Tor d n → Option T => ∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) ^ 2 * Psi w (s (bs e)) (s (bt e)))
      = ∑ e : Tor d n × Fin d, (h (bs e) - h (bt e)) ^ 2 * av w ζ fun s : Tor d n → Option T => Psi w (s (bs e0)) (s (bt e0)) := by
    rw [av_sum]
    exact sum_congr rfl fun e _ => by rw [av_const_mul, av_bond w ζ (Psi w) e e0]
  refine h3.trans ?_
  rw [← sum_mul, ← sum_grad]
  congr 1; exact sum_congr rfl fun e _ => by ring

/-- `d ⟨(f_x - f_y)²⟩ ≤ C`. -/
theorem bond_var_le [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (hn : 2 ≤ d) (e0 : Tor d n × Fin d) :
    d * av w ζ (fun s : Tor d n → Option T => (fav (s (bs e0)) - fav (s (bt e0))) ^ 2)
      ≤ av w ζ fun s : Tor d n → Option T => Psi w (s (bs e0)) (s (bt e0)) := by
  set C := av w ζ fun s : Tor d n → Option T => Psi w (s (bs e0)) (s (bt e0)) with hC
  have hC0 : 0 ≤ C := by rw [← av_const (T := T) (d := d) (n := n) hw ζ 0]; exact av_mono hw ζ fun s => Psi_nonneg hw _ _
  have key : ∀ j : Fin d, av w ζ (fun s : Tor d n → Option T => (fav (s (bs e0)) - fav (s (bt e0))) ^ 2)
      ≤ (2 * Gr (0 : Tor d n) - Gr (0 + Pi.single j 1 : Tor d n) - Gr (0 - Pi.single j 1 : Tor d n)) * C := by
    intro j
    let a : Tor d n := Pi.single j 1
    let h : Tor d n → ℝ := fun x => Gr x - Gr (x - a)
    have h1 : ∀ x, lap h x = (if x = 0 then 1 else 0) - if x = a then 1 else 0 := by
      intro x
      have e1 : lap h x = lap Gr x - lap Gr (x - a) := by
        simp only [lap, h, ← sum_sub_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [show x + Pi.single i 1 - a = x - a + Pi.single i 1 by abel, show x - Pi.single i 1 - a = x - a - Pi.single i 1 by abel]; ring
      rw [e1, lap_Gr, lap_Gr]; simp only [sub_eq_zero]; ring
    have h2 : ∀ g : Tor d n → ℝ, ∑ x, lap h x * g x = g 0 - g a := fun g => by
      simp only [h1, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true]
    have h3 := infrared_av (T := T) hw ζ h e0
    rw [h2] at h3
    simp only [h2] at h3
    have h4 := av_bond (T := T) (d := d) (n := n) w ζ (fun u v => (fav u - fav v) ^ 2) e0 (0, j)
    simp only [bs, bt, zero_add] at h4 h3 ⊢
    rw [h4]
    refine h3.trans (le_of_eq ?_)
    show (h 0 - h a) * C = _
    simp only [h, a, sub_self, zero_sub]; ring
  have h5 := sum_le_sum fun j (_ : j ∈ (univ : Finset (Fin d))) => key j
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← sum_mul] at h5
  have h6 := lap_Gr (0 : Tor d n)
  rw [if_pos rfl, lap] at h6
  rw [h6] at h5
  have h7 : (0 : ℝ) < (Vo d n)⁻¹ := inv_pos.2 Vo_pos
  nlinarith

/-- `(1 - 1/d) C ≤ c`, written without division. -/
theorem C_le [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (hn : 2 ≤ d) (e0 : Tor d n × Fin d) :
    (d - 1 : ℝ) * av w ζ (fun s : Tor d n → Option T => Psi w (s (bs e0)) (s (bt e0))) ≤ d * cw T w := by
  have h1 := bond_var_le (T := T) hw ζ hn e0
  have h2 := mul_le_mul_of_nonneg_left (psi_le (T := T) hw ζ e0) (Nat.cast_nonneg (α := ℝ) d)
  linarith

/-- The share of the favoured colour in a configuration. -/
noncomputable def share (s : Tor d n → Option T) : ℝ := (Vo d n)⁻¹ * ∑ x, fav (s x)

/-- **The infrared bound at one point, finite volume, dimension 3** (Propositions 3.3 to 3.5 of the paper before the limit): on the torus `(ℤ/2n)³`,
for every `w > 0` and every field `ζ`, `⟨f_0⟩ - ⟨M²⟩ ≤ (3/2) c(w) G(0)`, `G(0) = V⁻¹ ∑_{q ≠ 0} 1 / eps q`. -/
theorem finite_volume_bound [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) :
    av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) - av w ζ (fun s : Tor 3 n → Option T => share s ^ 2)
      ≤ 3 / 2 * cw T w * ((Vo 3 n)⁻¹ * ∑ q ∈ univ.erase (0 : Tor 3 n), 1 / eps q) := by
  have hV := (Vo_pos (d := 3) (n := n)).ne'
  let e0 : Tor 3 n × Fin 3 := (0, 0)
  have h1 := infrared_av (T := T) hw ζ (Gr (d := 3) (n := n)) e0
  have h2 : ∀ g : Tor 3 n → ℝ, ∑ x, lap Gr x * g x = g 0 - (Vo 3 n)⁻¹ * ∑ x, g x := fun g => by
    simp only [lap_Gr, sub_mul, ite_mul, one_mul, zero_mul, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, ← mul_sum]
  rw [h2, sum_Gr, mul_zero, sub_zero] at h1
  simp only [h2] at h1
  have h3 := C_le (T := T) hw ζ (by norm_num) e0
  norm_num at h3
  have hG : 0 ≤ Gr (0 : Tor 3 n) := by
    rw [Gr_zero]
    exact mul_nonneg (inv_pos.2 Vo_pos).le (sum_nonneg fun q hq => (div_pos one_pos (eps_pos (ne_of_mem_erase hq))).le)
  have h4 : av w ζ (fun s : Tor 3 n → Option T => fav (s 0) * share s) = av w ζ fun s : Tor 3 n → Option T => share s ^ 2 := by
    have e1 : ∀ x : Tor 3 n, av w ζ (fun s : Tor 3 n → Option T => fav (s x) * share s) = av w ζ fun s : Tor 3 n → Option T => fav (s 0) * share s := by
      intro x
      rw [← av_shift w ζ x fun s : Tor 3 n → Option T => fav (s 0) * share s]
      have : ∀ s : Tor 3 n → Option T, share (fun y => s (y + x)) = share s := fun s => by
        unfold share; congr 1; exact Equiv.sum_comp (Equiv.addRight x) fun y => fav (s y)
      simp only [this, zero_add]
    have e2 : ∀ s : Tor 3 n → Option T, share s ^ 2 = (Vo 3 n)⁻¹ * ∑ x, fav (s x) * share s := fun s => by
      rw [← sum_mul, ← mul_assoc, sq]; rfl
    simp only [e2]
    rw [av_const_mul, av_sum, sum_congr rfl fun x _ => e1 x, sum_const, card_univ, nsmul_eq_mul]
    exact (inv_mul_cancel_left₀ hV _).symm
  have h5 : av w ζ (fun s : Tor 3 n → Option T => (fav (s 0) - (Vo 3 n)⁻¹ * ∑ x, fav (s x)) ^ 2)
      = av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) - av w ζ fun s : Tor 3 n → Option T => share s ^ 2 := by
    have e3 : ∀ s : Tor 3 n → Option T, (fav (s 0) - (Vo 3 n)⁻¹ * ∑ x, fav (s x)) ^ 2 = fav (s 0) + -2 * (fav (s 0) * share s) + share s ^ 2 := by
      intro s
      have : fav (s 0) ^ 2 = fav (s 0) := by rcases s 0 with _ | a <;> simp [fav]
      show (fav (s 0) - share s) ^ 2 = _
      linear_combination this
    simp only [e3]
    rw [av_add, av_add, av_const_mul, h4]; ring
  rw [h5] at h1
  rw [← Gr_zero]
  refine h1.trans ?_
  nlinarith

end Potts
