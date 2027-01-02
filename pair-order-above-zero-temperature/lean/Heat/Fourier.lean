import Heat.Torus
import Heat.Watson3
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

/-!
# From the infrared bound to a sum over all pairs of vertices

`fourier`: if a real kernel `Q` on the torus satisfies the infrared bound with numbers `K b ≥ 0` on the bonds, then
`V ∑_x Q(x, x) ≤ ∑_{x, y} Q(x, y) + (1/3) (∑_{p ≠ 0} 1/ε_p) ∑_b K_b`. No symmetry between the three directions is assumed: the sums over the momenta have it.
-/

open Finset

namespace Heat

variable {L : ℕ} [NeZero L]

/-- The characters of the torus. -/
noncomputable def chi (p x : Site 3 L) : ℂ := ZMod.stdAddChar (∑ j, p j * x j)
/-- The phase of a step. -/
noncomputable def ze (a : ZMod L) : ℂ := ZMod.stdAddChar a

theorem ze_add (a b : ZMod L) : ze (a + b) = ze a * ze b := AddChar.map_add_eq_mul _ _ _
theorem ze_zero : ze (0 : ZMod L) = 1 := AddChar.map_zero_eq_one _
theorem ze_norm (a : ZMod L) : ‖ze a‖ = 1 := AddChar.norm_apply _ _
theorem ze_conj (a : ZMod L) : starRingEnd ℂ (ze a) = ze (-a) := (AddChar.map_neg_eq_conj _ _).symm
theorem ze_sq (a : ZMod L) : (ze a).re ^ 2 + (ze a).im ^ 2 = 1 := by
  have h := ze_norm a
  have h2 : Complex.normSq (ze a) = 1 := by rw [Complex.normSq_eq_norm_sq, h]; norm_num
  rw [Complex.normSq_apply] at h2; linarith

theorem chi_step (p x : Site 3 L) (j : Fin 3) : chi p (x + ev j) = chi p x * ze (p j) := by
  unfold chi; rw [← ze, ← ze, ← ze_add]; congr 1
  simp only [Pi.add_apply, mul_add, sum_add_distrib]; congr 1
  simp [ev, Pi.single_apply]
theorem chi_back (p x : Site 3 L) (j : Fin 3) : chi p (x - ev j) = chi p x * starRingEnd ℂ (ze (p j)) := by
  have h := chi_step p (x - ev j) j
  rw [sub_add_cancel] at h; rw [h, mul_assoc]
  have : ze (p j) * starRingEnd ℂ (ze (p j)) = 1 := by rw [ze_conj, ← ze_add, add_neg_cancel, ze_zero]
  rw [this, mul_one]

/-- `2 - 2 cos` in one direction. -/
noncomputable def om (p : Site 3 L) (j : Fin 3) : ℝ := 2 - 2 * (ze (p j)).re

theorem om_nonneg (p : Site 3 L) (j : Fin 3) : 0 ≤ om p j := by
  unfold om; have := ze_sq (p j); nlinarith [sq_nonneg (ze (p j)).im]
theorem eps_om (p : Site 3 L) : Potts.LS.eps p = ∑ j, om p j := by
  unfold Potts.LS.eps om; rw [mul_sum]; refine sum_congr rfl fun j _ => ?_
  have h : (p j) = (((p j).val : ℤ) : ZMod L) := by push_cast; exact (ZMod.natCast_zmod_val _).symm
  have e : (ze (p j)).re = Real.cos (2 * Real.pi * (p j).val / L) := by
    unfold ze; conv_lhs => rw [h, ZMod.stdAddChar_coe]
    have : 2 * (Real.pi : ℂ) * Complex.I * (((p j).val : ℤ) : ℂ) / (L : ℂ) = ((2 * Real.pi * (p j).val / L : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [e]; ring

/-- Real or imaginary part. -/
noncomputable def rp (e : Bool) (z : ℂ) : ℝ := if e = true then z.re else z.im

theorem lap (p x : Site 3 L) (e : Bool) : ∑ j, (2 * rp e (chi p x) - rp e (chi p (x + ev j)) - rp e (chi p (x - ev j))) = Potts.LS.eps p * rp e (chi p x) := by
  rw [eps_om, sum_mul]; refine sum_congr rfl fun j _ => ?_
  rw [chi_step, chi_back]; unfold rp om
  cases e <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem grad (p x : Site 3 L) (j : Fin 3) : ∑ e : Bool, (rp e (chi p x) - rp e (chi p (x + ev j))) ^ 2 = om p j := by
  have h1 := ze_sq (p j)
  have h2 : (chi p x).re ^ 2 + (chi p x).im ^ 2 = 1 := ze_sq _
  rw [chi_step, Fintype.sum_bool]; unfold rp om
  simp only [if_true, Bool.false_eq_true, if_false, Complex.mul_re, Complex.mul_im]
  linear_combination ((ze (p j)).re ^ 2 + (ze (p j)).im ^ 2 + 1 - 2 * (ze (p j)).re) * h2 + h1

/-- Summation by parts. -/
theorem parts (h : Bond 3 L → ℝ) (G : Site 3 L → ℝ) : ∑ b : Bond 3 L, h b * (G b.1 - G (head b)) = ∑ x, (∑ j, (h (x, j) - h (x - ev j, j))) * G x := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [sum_mul]; conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e : ∑ x : Site 3 L, h (x - ev j, j) * G x = ∑ x, h (x, j) * G (head (x, j)) := by
    rw [← Equiv.sum_comp (Equiv.addRight (ev j : Site 3 L))]
    refine sum_congr rfl fun x _ => ?_
    change h (x + ev j - ev j, j) * G (x + ev j) = _; rw [add_sub_cancel_right]; rfl
  simp only [sub_mul, mul_sub, sum_sub_distrib]; rw [e]

/-- The two sums over bonds in the infrared bound. -/
theorem parts2 (h : Bond 3 L → ℝ) (Q : Site 3 L → Site 3 L → ℝ) :
    ∑ b : Bond 3 L, ∑ b' : Bond 3 L, h b * h b' * (Q b.1 b'.1 - Q b.1 (head b') - Q (head b) b'.1 + Q (head b) (head b'))
      = ∑ x, ∑ y, (∑ j, (h (x, j) - h (x - ev j, j))) * (∑ j, (h (y, j) - h (y - ev j, j))) * Q x y := by
  have e1 : ∀ b : Bond 3 L, ∑ b' : Bond 3 L, h b * h b' * (Q b.1 b'.1 - Q b.1 (head b') - Q (head b) b'.1 + Q (head b) (head b'))
      = h b * ((fun x => ∑ b' : Bond 3 L, h b' * (Q x b'.1 - Q x (head b'))) b.1 - (fun x => ∑ b' : Bond 3 L, h b' * (Q x b'.1 - Q x (head b'))) (head b)) := by
    intro b; simp only; rw [← sum_sub_distrib, mul_sum]; exact sum_congr rfl fun b' _ => by ring
  rw [sum_congr rfl fun b _ => e1 b]
  refine (parts h fun x => ∑ b' : Bond 3 L, h b' * (Q x b'.1 - Q x (head b'))).trans (sum_congr rfl fun x _ => ?_)
  rw [parts h fun y => Q x y, mul_sum]; exact sum_congr rfl fun y _ => by ring

/-- The infrared bound in momentum space. -/
theorem momentum {Q : Site 3 L → Site 3 L → ℝ} {K : Bond 3 L → ℝ}
    (hQ : ∀ h : Bond 3 L → ℝ, ∑ b : Bond 3 L, ∑ b' : Bond 3 L, h b * h b' * (Q b.1 b'.1 - Q b.1 (head b') - Q (head b) b'.1 + Q (head b) (head b')) ≤ ∑ b, h b ^ 2 * K b)
    (p : Site 3 L) : Potts.LS.eps p ^ 2 * ∑ x, ∑ y, (∑ e : Bool, rp e (chi p x) * rp e (chi p y)) * Q x y ≤ ∑ j, om p j * ∑ x, K (x, j) := by
  have h1 : ∀ e : Bool, Potts.LS.eps p ^ 2 * ∑ x, ∑ y, rp e (chi p x) * rp e (chi p y) * Q x y ≤ ∑ b : Bond 3 L, (rp e (chi p b.1) - rp e (chi p (head b))) ^ 2 * K b := by
    intro e
    refine le_trans (le_of_eq ?_) (hQ fun b => rp e (chi p b.1) - rp e (chi p (head b)))
    rw [parts2]
    have hF : ∀ x, ∑ j, ((fun b : Bond 3 L => rp e (chi p b.1) - rp e (chi p (head b))) (x, j) - (fun b : Bond 3 L => rp e (chi p b.1) - rp e (chi p (head b))) (x - ev j, j))
        = Potts.LS.eps p * rp e (chi p x) := by
      intro x; rw [← lap]; refine sum_congr rfl fun j _ => ?_
      have : head ((x - ev j, j) : Bond 3 L) = x := sub_add_cancel _ _
      simp only [this]; change _ - rp e (chi p (x + ev j)) - _ = _; ring
    simp only [hF]; rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
  have h2 := add_le_add (h1 true) (h1 false)
  refine le_trans (le_of_eq ?_) (h2.trans (le_of_eq ?_))
  · rw [← mul_add, ← sum_add_distrib]; congr 1; refine sum_congr rfl fun x _ => ?_
    rw [← sum_add_distrib]; refine sum_congr rfl fun y _ => ?_
    rw [Fintype.sum_bool]; ring
  · rw [← sum_add_distrib, Fintype.sum_prod_type, sum_comm]; refine sum_congr rfl fun j _ => ?_
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [← grad p x j, Fintype.sum_bool, add_mul]; rfl

theorem chi_orth (x y : Site 3 L) : ∑ p : Site 3 L, ∑ e : Bool, rp e (chi p x) * rp e (chi p y) = if x = y then (L : ℝ) ^ 3 else 0 := by
  have h1 : ∀ p : Site 3 L, ∑ e : Bool, rp e (chi p x) * rp e (chi p y) = (∏ j, ze (p j * (x j - y j))).re := by
    intro p
    have : chi p x * starRingEnd ℂ (chi p y) = ∏ j, ze (p j * (x j - y j)) := by
      have e1 : chi p x = ∏ j, ze (p j * x j) := by change ze _ = _; rw [Fin.sum_univ_three, Fin.prod_univ_three, ze_add, ze_add]
      have e2 : chi p y = ∏ j, ze (p j * y j) := by change ze _ = _; rw [Fin.sum_univ_three, Fin.prod_univ_three, ze_add, ze_add]
      rw [e1, e2, map_prod, ← prod_mul_distrib]; refine prod_congr rfl fun j _ => ?_
      rw [ze_conj, ← ze_add]; congr 1; ring
    rw [← this, Fintype.sum_bool, Complex.mul_re, Complex.conj_re, Complex.conj_im]; simp [rp]
  simp only [h1]; rw [← Complex.re_sum]
  have h2 := Finset.prod_univ_sum (fun _ : Fin 3 => (univ : Finset (ZMod L))) fun j a => ze (a * (x j - y j))
  rw [Fintype.piFinset_univ] at h2; rw [← h2]
  have h3 : ∀ j, ∑ a : ZMod L, ze (a * (x j - y j)) = if x j = y j then (L : ℂ) else 0 := by
    intro j; unfold ze
    rw [AddChar.sum_mulShift (x j - y j) (ZMod.isPrimitive_stdAddChar L)]
    simp only [sub_eq_zero, ZMod.card]; split_ifs <;> simp
  simp only [h3]; rw [Finset.prod_ite_zero]
  by_cases h : x = y
  · rw [if_pos h, if_pos fun j _ => by rw [h], prod_const, card_univ, Fintype.card_fin]
    have : ((L : ℂ) ^ 3) = (((L : ℝ) ^ 3 : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.ofReal_re]
  · rw [if_neg h, if_neg fun h' => h (funext fun j => h' j (mem_univ j))]; rfl

/-- The three directions have the same share in the sums over the momenta. -/
theorem share (j : Fin 3) : ∑ p ∈ univ.erase (0 : Site 3 L), om p j / Potts.LS.eps p ^ 2 = 1 / 3 * ∑ p ∈ univ.erase (0 : Site 3 L), 1 / Potts.LS.eps p := by
  have sw : ∀ i k : Fin 3, ∑ p ∈ univ.erase (0 : Site 3 L), om p i / Potts.LS.eps p ^ 2 = ∑ p ∈ univ.erase (0 : Site 3 L), om p k / Potts.LS.eps p ^ 2 := by
    intro i k
    let σ : Site 3 L ≃ Site 3 L := Equiv.arrowCongr (Equiv.swap i k) (Equiv.refl _)
    have hσ : ∀ p l, σ p l = p (Equiv.swap i k l) := fun p l => rfl
    refine sum_nbij' σ σ ?_ ?_ ?_ ?_ ?_
    · intro p hp; rw [mem_erase] at hp ⊢
      refine ⟨fun h => hp.1 (funext fun l => ?_), mem_univ _⟩
      have := congrFun h (Equiv.swap i k l); rw [hσ, Equiv.swap_apply_self] at this; exact this
    · intro p hp; rw [mem_erase] at hp ⊢
      refine ⟨fun h => hp.1 (funext fun l => ?_), mem_univ _⟩
      have := congrFun h (Equiv.swap i k l); rw [hσ, Equiv.swap_apply_self] at this; exact this
    · intro p _; funext l; rw [hσ, hσ, Equiv.swap_apply_self]
    · intro p _; funext l; rw [hσ, hσ, Equiv.swap_apply_self]
    · intro p _
      have e1 : om (σ p) k = om p i := by unfold om; rw [hσ, Equiv.swap_apply_right]
      have e2 : Potts.LS.eps (σ p) = Potts.LS.eps p := by
        rw [eps_om, eps_om]; exact Equiv.sum_comp (Equiv.swap i k) fun l => om p l
      rw [e1, e2]
  have tot : ∑ i, ∑ p ∈ univ.erase (0 : Site 3 L), om p i / Potts.LS.eps p ^ 2 = ∑ p ∈ univ.erase (0 : Site 3 L), 1 / Potts.LS.eps p := by
    rw [sum_comm]; refine sum_congr rfl fun p hp => ?_
    have h0 : 0 < Potts.LS.eps p := lt_of_lt_of_le (by have := (Nat.cast_pos (α := ℝ)).2 (NeZero.pos L); positivity) (Potts.LS.eps_low (ne_of_mem_erase hp))
    rw [← sum_div, ← eps_om]; field_simp
  have : ∑ i, ∑ p ∈ univ.erase (0 : Site 3 L), om p i / Potts.LS.eps p ^ 2 = 3 * ∑ p ∈ univ.erase (0 : Site 3 L), om p j / Potts.LS.eps p ^ 2 := by
    rw [sum_congr rfl fun i _ => sw i j, sum_const, card_univ, Fintype.card_fin]; simp
  rw [← tot, this]; ring

/-- **From the bonds to all pairs.** -/
theorem fourier {Q : Site 3 L → Site 3 L → ℝ} {K : Bond 3 L → ℝ}
    (hQ : ∀ h : Bond 3 L → ℝ, ∑ b : Bond 3 L, ∑ b' : Bond 3 L, h b * h b' * (Q b.1 b'.1 - Q b.1 (head b') - Q (head b) b'.1 + Q (head b) (head b')) ≤ ∑ b, h b ^ 2 * K b) :
    (L : ℝ) ^ 3 * ∑ x, Q x x ≤ ∑ x, ∑ y, Q x y + 1 / 3 * (∑ p ∈ univ.erase (0 : Site 3 L), 1 / Potts.LS.eps p) * ∑ b, K b := by
  set XX : Site 3 L → ℝ := fun p => ∑ x, ∑ y, (∑ e : Bool, rp e (chi p x) * rp e (chi p y)) * Q x y with hXX
  have tot : ∑ p, XX p = (L : ℝ) ^ 3 * ∑ x, Q x x := by
    rw [hXX]; simp only; rw [sum_comm, mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
    have : ∀ y, ∑ p : Site 3 L, (∑ e : Bool, rp e (chi p x) * rp e (chi p y)) * Q x y = if x = y then (L : ℝ) ^ 3 * Q x y else 0 := by
      intro y; rw [← sum_mul, chi_orth]; split_ifs <;> ring
    simp only [this, sum_ite_eq, mem_univ, if_true]
  have zero : XX 0 = ∑ x, ∑ y, Q x y := by
    rw [hXX]; simp only
    have : ∀ x : Site 3 L, chi 0 x = 1 := fun x => by unfold chi; simp
    simp [this, rp]
  have rest : ∀ p ∈ univ.erase (0 : Site 3 L), XX p ≤ ∑ j, om p j / Potts.LS.eps p ^ 2 * ∑ x, K (x, j) := by
    intro p hp
    have h0 : 0 < Potts.LS.eps p := lt_of_lt_of_le (by have := (Nat.cast_pos (α := ℝ)).2 (NeZero.pos L); positivity) (Potts.LS.eps_low (ne_of_mem_erase hp))
    have h := momentum hQ p
    have e : ∑ j, om p j / Potts.LS.eps p ^ 2 * ∑ x, K (x, j) = (∑ j, om p j * ∑ x, K (x, j)) / Potts.LS.eps p ^ 2 := by
      rw [sum_div]; exact sum_congr rfl fun j _ => by ring
    rw [e, le_div_iff₀ (pow_pos h0 2), mul_comm]; exact h
  rw [← tot, ← add_sum_erase _ _ (mem_univ (0 : Site 3 L)), zero]
  refine add_le_add_right ((sum_le_sum rest).trans (le_of_eq ?_)) _
  rw [sum_comm]; simp only [← sum_mul, share]
  rw [← mul_sum]; congr 1; rw [Fintype.sum_prod_type, sum_comm]

end Heat
