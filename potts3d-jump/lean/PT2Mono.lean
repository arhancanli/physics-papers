/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTPressure

/-!
# The density does not decrease in `β`

Ginibre's inequality for the Potts model, by hand and without random clusters. The colours `ℤ/q` are covered twice by `ℤ/2q`; two colours are equal exactly
if twice the difference of their lifts is `0`. For two copies `s`, `t` of the system put `a = s + t`, `b = s - t`. Every function of `(s, t)` that occurs is
a sum of products `G a * G b` (`PK`), and the sum of `G (s + t) G (s - t)` over all `s`, `t` is a sum of squares (`PK.sum_nonneg`).

* `ginibre`: `(∑ e^{βA + ζB}) (∑ e^{β'A}) ≤ (∑ e^{β'A + ζB}) (∑ e^{βA})` for `0 ≤ β ≤ β'`, `0 ≤ ζ`, where `A`, `B` are sums of such indicators;
* `press_mixed`: `press β ζ - press β 0 ≤ press β' ζ - press β' 0`;
* `theta_mono`: `θ` is nondecreasing on `β > 0`;
* `WeakJumpStatement.jump`: with this, the weak statement implies the full one: `θ` jumps at one `β'`, also from the right.
-/

open Finset Filter Topology

namespace Potts

section kernels
variable {N : Type}

/-- `H a b = ∑ i, G i a * G i b` with finitely many real functions `G i`. -/
def PK (H : N → N → ℝ) : Prop := ∃ (ι : Type) (_ : Fintype ι) (G : ι → N → ℝ), ∀ a b, H a b = ∑ i, G i a * G i b

theorem PK.add {H K : N → N → ℝ} (h : PK H) (k : PK K) : PK fun a b => H a b + K a b := by
  obtain ⟨ι, _, G, hG⟩ := h
  obtain ⟨κ, _, F, hF⟩ := k
  exact ⟨ι ⊕ κ, inferInstance, Sum.elim G F, fun a b => by
    show H a b + K a b = _
    rw [Fintype.sum_sum_type, hG, hF]; rfl⟩

theorem PK.mul {H K : N → N → ℝ} (h : PK H) (k : PK K) : PK fun a b => H a b * K a b := by
  obtain ⟨ι, _, G, hG⟩ := h
  obtain ⟨κ, _, F, hF⟩ := k
  refine ⟨ι × κ, inferInstance, fun p a => G p.1 a * F p.2 a, fun a b => ?_⟩
  show H a b * K a b = _
  rw [hG, hF, Fintype.sum_prod_type, sum_mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem PK.const {c : ℝ} (hc : 0 ≤ c) : PK fun _ _ : N => c :=
  ⟨Unit, inferInstance, fun _ _ => √c, fun _ _ => by simp [Real.mul_self_sqrt hc]⟩

theorem PK.prod {ι : Type*} (I : Finset ι) {H : ι → N → N → ℝ} (h : ∀ i ∈ I, PK (H i)) : PK fun a b => ∏ i ∈ I, H i a b := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using PK.const (N := N) zero_le_one
  | insert i I hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self i I)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

/-- The basic positivity. -/
theorem PK.sum_nonneg [AddCommGroup N] [Fintype N] {H : N → N → ℝ} (h : PK H) : 0 ≤ ∑ s, ∑ t, H (s + t) (s - t) := by
  obtain ⟨ι, _, G, hG⟩ := h
  have key : ∀ g : N → ℝ, 0 ≤ ∑ s, ∑ t, g (s + t) * g (s - t) := fun g => by
    have h1 : ∑ s, ∑ t, g (s + t) * g (s - t) = ∑ t, ∑ u, g (u + (t + t)) * g u := by
      rw [sum_comm]
      refine sum_congr rfl fun t _ => ?_
      refine Fintype.sum_equiv (Equiv.subRight t) _ _ fun s => ?_
      simp only [Equiv.subRight_apply]
      congr 2; abel
    have h2 : ∀ r : N, ∑ t, ∑ u, g (u + (t + t)) * g u = ∑ t, ∑ u, g (u + (t + t)) * g (u + (r + r)) := fun r => by
      refine Fintype.sum_equiv (Equiv.addRight r) _ _ fun t => Fintype.sum_equiv (Equiv.subRight (r + r)) _ _ fun u => ?_
      simp only [Equiv.subRight_apply, Equiv.coe_addRight]
      congr 2 <;> abel
    have h3 : (Fintype.card N : ℝ) * ∑ t, ∑ u, g (u + (t + t)) * g u = ∑ u, (∑ t, g (u + (t + t))) ^ 2 := by
      have : (Fintype.card N : ℝ) * ∑ t, ∑ u, g (u + (t + t)) * g u = ∑ r : N, ∑ t, ∑ u, g (u + (t + t)) * g (u + (r + r)) := by
        rw [← sum_congr rfl fun r _ => h2 r, sum_const, card_univ, nsmul_eq_mul]
      rw [this, sum_congr rfl fun r _ => sum_comm, sum_comm]
      refine sum_congr rfl fun u _ => ?_
      rw [sq, sum_mul_sum, sum_comm]
    have hc : (0 : ℝ) < Fintype.card N := by exact_mod_cast Fintype.card_pos
    rw [h1]
    refine nonneg_of_mul_nonneg_right ?_ hc
    rw [h3]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have : ∑ s, ∑ t, H (s + t) (s - t) = ∑ i, ∑ s, ∑ t, G i (s + t) * G i (s - t) := by
    simp only [hG]
    rw [sum_congr rfl fun s _ => sum_comm, sum_comm]
  rw [this]; exact Finset.sum_nonneg fun i _ => key (G i)

/-- `u s + u t` and `u t - u s` are positive kernels of `(s + t, s - t)`. -/
def Good [AddCommGroup N] (u : N → ℝ) : Prop :=
  ∃ P M : N → N → ℝ, PK P ∧ PK M ∧ ∀ s t, u s + u t = P (s + t) (s - t) ∧ u t - u s = M (s + t) (s - t)

variable [AddCommGroup N]

theorem Good.add {u v : N → ℝ} (hu : Good u) (hv : Good v) : Good fun s => u s + v s := by
  obtain ⟨P, M, hP, hM, h⟩ := hu
  obtain ⟨P', M', hP', hM', h'⟩ := hv
  exact ⟨_, _, hP.add hP', hM.add hM', fun s t => ⟨by rw [← (h s t).1, ← (h' s t).1]; ring, by rw [← (h s t).2, ← (h' s t).2]; ring⟩⟩

theorem Good.const {c : ℝ} (hc : 0 ≤ c) : Good fun _ : N => c :=
  ⟨_, _, PK.const (add_nonneg hc hc), PK.const le_rfl, fun _ _ => ⟨rfl, sub_self c⟩⟩

theorem Good.mul {u v : N → ℝ} (hu : Good u) (hv : Good v) : Good fun s => u s * v s := by
  obtain ⟨P, M, hP, hM, h⟩ := hu
  obtain ⟨P', M', hP', hM', h'⟩ := hv
  have h2 : PK fun _ _ : N => (1 / 2 : ℝ) := PK.const (by norm_num)
  exact ⟨_, _, h2.mul ((hP.mul hP').add (hM.mul hM')), h2.mul ((hP.mul hM').add (hM.mul hP')),
    fun s t => ⟨by rw [← (h s t).1, ← (h' s t).1, ← (h s t).2, ← (h' s t).2]; ring,
      by rw [← (h s t).1, ← (h' s t).1, ← (h s t).2, ← (h' s t).2]; ring⟩⟩

theorem Good.prod {ι : Type*} (I : Finset ι) {u : ι → N → ℝ} (h : ∀ i ∈ I, Good (u i)) : Good fun s => ∏ i ∈ I, u i s := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using Good.const (N := N) zero_le_one
  | insert i I hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self i I)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

variable {S : Type} [AddCommGroup S] [Fintype S] [DecidableEq S]

/-- The indicator of `2 ℓ(s) = 0`. -/
def dl (ℓ : N →+ S) (s : N) : ℝ := if ℓ s + ℓ s = 0 then 1 else 0

theorem dl_left (ℓ : N →+ S) (s t : N) : dl ℓ s = if ℓ (s + t) = -ℓ (s - t) then 1 else 0 := by
  unfold dl; congr 1; rw [eq_iff_iff, eq_neg_iff_add_eq_zero, map_add, map_sub]
  rw [show ℓ s + ℓ t + (ℓ s - ℓ t) = ℓ s + ℓ s by abel]
theorem dl_right (ℓ : N →+ S) (s t : N) : dl ℓ t = if ℓ (s + t) = ℓ (s - t) then 1 else 0 := by
  unfold dl; congr 1; rw [eq_iff_iff, ← sub_eq_zero (b := ℓ (s - t)), map_add, map_sub]
  rw [show ℓ s + ℓ t - (ℓ s - ℓ t) = ℓ t + ℓ t by abel]

theorem pk_pm (ℓ : N →+ S) {e : ℝ} (he : e * e = 1) :
    PK fun a b => (if ℓ a = ℓ b then (1 : ℝ) else 0) + e * if ℓ a = -ℓ b then 1 else 0 := by
  have h2 : PK fun _ _ : N => (1 / 2 : ℝ) := PK.const (by norm_num)
  have h : PK fun a b => ∑ c : S, ((if ℓ a = c then (1 : ℝ) else 0) + e * if -ℓ a = c then 1 else 0)
      * ((if ℓ b = c then (1 : ℝ) else 0) + e * if -ℓ b = c then 1 else 0) := ⟨S, inferInstance, _, fun _ _ => rfl⟩
  convert h2.mul h using 3 with a b
  have h1 : ∀ x y : S, ∑ c : S, (if x = c then (1 : ℝ) else 0) * (if y = c then (1 : ℝ) else 0) = if x = y then 1 else 0 := fun x y => by
    simp only [ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
    exact if_congr eq_comm rfl rfl
  have h4 : ∀ c : S, ((if ℓ a = c then (1 : ℝ) else 0) + e * if -ℓ a = c then 1 else 0) * ((if ℓ b = c then (1 : ℝ) else 0) + e * if -ℓ b = c then 1 else 0)
      = (if ℓ a = c then (1 : ℝ) else 0) * (if ℓ b = c then (1 : ℝ) else 0) + e * ((if ℓ a = c then (1 : ℝ) else 0) * (if -ℓ b = c then (1 : ℝ) else 0))
        + e * ((if -ℓ a = c then (1 : ℝ) else 0) * (if ℓ b = c then (1 : ℝ) else 0))
        + (if -ℓ a = c then (1 : ℝ) else 0) * (if -ℓ b = c then (1 : ℝ) else 0) := fun c => by
    linear_combination ((if -ℓ a = c then (1 : ℝ) else 0) * (if -ℓ b = c then (1 : ℝ) else 0)) * he
  rw [sum_congr rfl fun c _ => h4 c, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h1, h1, h1, h1]
  simp only [neg_eq_iff_eq_neg, neg_neg]
  ring

theorem dl_good (ℓ : N →+ S) : Good (dl ℓ) := by
  refine ⟨_, _, pk_pm ℓ (e := 1) (by norm_num), pk_pm ℓ (e := -1) (by norm_num), fun s t => ⟨?_, ?_⟩⟩
  · rw [dl_left ℓ s t, dl_right ℓ s t]; ring
  · rw [dl_left ℓ s t, dl_right ℓ s t]; ring

/-- The weight of one bond in both copies. -/
theorem dl_two (ℓ : N →+ S) {w : ℝ} (hw : 0 ≤ w) : ∃ Q : N → N → ℝ, PK Q ∧ ∀ s t, (1 + w * dl ℓ s) * (1 + w * dl ℓ t) = Q (s + t) (s - t) := by
  have h1 : PK fun a b => ∑ c : S, (if c + c = 0 ∧ ℓ a = c then (1 : ℝ) else 0) * (if c + c = 0 ∧ ℓ b = c then (1 : ℝ) else 0) :=
    ⟨S, inferInstance, _, fun _ _ => rfl⟩
  refine ⟨_, ((PK.const zero_le_one).add ((PK.const hw).mul (pk_pm ℓ (e := 1) (by norm_num)))).add ((PK.const (mul_nonneg hw hw)).mul h1), fun s t => ?_⟩
  have h2 : dl ℓ s * dl ℓ t = ∑ c : S, (if c + c = 0 ∧ ℓ (s + t) = c then (1 : ℝ) else 0) * (if c + c = 0 ∧ ℓ (s - t) = c then (1 : ℝ) else 0) := by
    rw [sum_eq_single (ℓ (s + t)), dl_left ℓ s t, dl_right ℓ s t]
    · by_cases h3 : ℓ (s + t) = ℓ (s - t)
      · rw [← h3]; simp only [eq_neg_iff_add_eq_zero, and_true, if_true, mul_one]; split_ifs <;> simp
      · rw [if_neg h3, mul_zero, if_neg fun h : _ ∧ ℓ (s - t) = ℓ (s + t) => h3 h.2.symm, mul_zero]
    · intro c _ hc; rw [if_neg fun h => hc h.2.symm, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  rw [← h2, dl_left ℓ s t, dl_right ℓ s t]; ring

theorem exp_dl (β : ℝ) (ℓ : N →+ S) (s : N) : Real.exp (β * dl ℓ s) = 1 + (Real.exp β - 1) * dl ℓ s := by
  unfold dl; split_ifs <;> simp

theorem exp_sum_dl {E : Type*} [Fintype E] (β : ℝ) (ℓ : E → N →+ S) (s : N) :
    Real.exp (β * ∑ e, dl (ℓ e) s) = ∏ e, (1 + (Real.exp β - 1) * dl (ℓ e) s) := by
  rw [mul_sum, Real.exp_sum]; exact prod_congr rfl fun e _ => exp_dl β _ s

theorem good_exp {E : Type*} [Fintype E] {β : ℝ} (hβ : 0 ≤ β) (ℓ : E → N →+ S) : Good fun s => Real.exp (β * ∑ e, dl (ℓ e) s) := by
  have hw : 0 ≤ Real.exp β - 1 := by linarith [Real.one_le_exp hβ]
  simp only [exp_sum_dl]
  exact Good.prod _ fun e _ => (Good.const zero_le_one).add ((Good.const hw).mul (dl_good (ℓ e)))

/-- **Ginibre's inequality** for energy and field. -/
theorem ginibre [Fintype N] {E F : Type*} [Fintype E] [Fintype F] (ℓ : E → N →+ S) (k : F → N →+ S) {β β' ζ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ β')
    (hζ : 0 ≤ ζ) : (∑ s, Real.exp (β * ∑ e, dl (ℓ e) s + ζ * ∑ f, dl (k f) s)) * (∑ s, Real.exp (β' * ∑ e, dl (ℓ e) s))
      ≤ (∑ s, Real.exp (β' * ∑ e, dl (ℓ e) s + ζ * ∑ f, dl (k f) s)) * (∑ s, Real.exp (β * ∑ e, dl (ℓ e) s)) := by
  have hw : 0 ≤ Real.exp β - 1 := by linarith [Real.one_le_exp hβ]
  choose Q hQ hQ' using fun e => dl_two (ℓ e) hw
  obtain ⟨_, M, _, hM, hu⟩ := good_exp (sub_nonneg.2 hβ') ℓ
  obtain ⟨_, M', _, hM', hv⟩ := good_exp hζ k
  have h := (((PK.prod univ fun e _ => hQ e).mul hM).mul hM').sum_nonneg
  set A : N → ℝ := fun s => ∑ e, dl (ℓ e) s with hA
  set B : N → ℝ := fun s => ∑ f, dl (k f) s with hB
  have hW : ∀ s t, ∏ e, Q e (s + t) (s - t) = Real.exp (β * A s) * Real.exp (β * A t) := fun s t => by
    rw [hA]; simp only [exp_sum_dl]; rw [← prod_mul_distrib]; exact prod_congr rfl fun e _ => (hQ' e s t).symm
  have h1 : ∀ s, Real.exp (β' * A s) = Real.exp (β * A s) * Real.exp ((β' - β) * A s) := fun s => by rw [← Real.exp_add]; congr 1; ring
  have h2 : ∑ s, ∑ t, (∏ e, Q e (s + t) (s - t)) * M (s + t) (s - t) * M' (s + t) (s - t)
      = 2 * ((∑ s, Real.exp (β' * A s + ζ * B s)) * (∑ s, Real.exp (β * A s)))
        - 2 * ((∑ s, Real.exp (β * A s + ζ * B s)) * (∑ s, Real.exp (β' * A s))) := by
    have e1 : ∀ s t, (∏ e, Q e (s + t) (s - t)) * M (s + t) (s - t) * M' (s + t) (s - t)
        = Real.exp (β' * A s + ζ * B s) * Real.exp (β * A t) + Real.exp (β * A s) * Real.exp (β' * A t + ζ * B t)
          - (Real.exp (β * A s + ζ * B s) * Real.exp (β' * A t) + Real.exp (β' * A s) * Real.exp (β * A t + ζ * B t)) := fun s t => by
      rw [hW, ← (hu s t).2, ← (hv s t).2]
      simp only [Real.exp_add, h1]
      ring
    rw [sum_congr rfl fun s _ => sum_congr rfl fun t _ => e1 s t]
    simp only [sum_sub_distrib, sum_add_distrib, ← sum_mul_sum]
    ring
  rw [h2] at h
  linarith
end kernels

section torus
variable {L m : ℕ} [NeZero L]

/-- A colour of the covering is one colour of the model and one bit. -/
noncomputable def cov : (Site L → ZMod (2 * (m + 1))) ≃ (Site L → Fin (m + 1)) × (Site L → Bool) :=
  (Equiv.arrowCongr (Equiv.refl _) (halfE (L := m + 1))).trans (Equiv.arrowProdEquivProdArrow (Site L) (fun _ => ZMod (m + 1)) (fun _ => Bool))

theorem cov_one (s : Site L → ZMod (2 * (m + 1))) (x : Site L) : (cov s).1 x = (((s x).val : ZMod (m + 1)) : ZMod (m + 1)) := rfl

theorem dbl_zero (z : ZMod (2 * (m + 1))) : z + z = 0 ↔ ((z.val : ℕ) : ZMod (m + 1)) = 0 := by
  have h : z + z = ((2 * z.val : ℕ) : ZMod (2 * (m + 1))) := by push_cast; rw [ZMod.natCast_zmod_val]; ring
  rw [h, ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff]
  exact Nat.mul_dvd_mul_iff_left two_pos

theorem dbl_sub (z z' : ZMod (2 * (m + 1))) : (z - z') + (z - z') = 0 ↔ ((z.val : ℕ) : ZMod (m + 1)) = ((z'.val : ℕ) : ZMod (m + 1)) := by
  have h : ∀ y : ZMod (2 * (m + 1)), ((y.val : ℕ) : ZMod (m + 1)) = ZMod.castHom (dvd_mul_left (m + 1) 2) (ZMod (m + 1)) y := fun y => by
    rw [ZMod.castHom_apply, ZMod.natCast_val]
  rw [dbl_zero, h, h, h, map_sub, sub_eq_zero]

/-- The difference of the lifts at the two ends of a bond. -/
def lb (e : Site L × Fin 3) : (Site L → ZMod (2 * (m + 1))) →+ ZMod (2 * (m + 1)) :=
  Pi.evalAddMonoidHom (fun _ : Site L => ZMod (2 * (m + 1))) e.1 - Pi.evalAddMonoidHom (fun _ : Site L => ZMod (2 * (m + 1))) (e.1 + Pi.single e.2 1)

theorem sum_lb (s : Site L → ZMod (2 * (m + 1))) : ∑ e : Site L × Fin 3, dl (lb e) s = equalBonds (cov s).1 := by
  rw [Fintype.sum_prod_type, equalBonds]; push_cast
  refine sum_congr rfl fun x _ => sum_congr rfl fun i _ => ?_
  rw [dl]
  exact if_congr (dbl_sub (s x) (s (x + Pi.single i 1))) rfl rfl

theorem sum_ls (s : Site L → ZMod (2 * (m + 1))) :
    ∑ x : Site L, dl (Pi.evalAddMonoidHom (fun _ : Site L => ZMod (2 * (m + 1))) x) s = favoured (cov s).1 := by
  rw [favoured]; push_cast
  refine sum_congr rfl fun x _ => ?_
  rw [dl]
  refine if_congr ((dbl_zero _).trans ?_) rfl rfl
  exact (Fin.val_eq_zero_iff (n := m + 1)).symm

theorem sum_cov (F : (Site L → Fin (m + 1)) → ℝ) :
    ∑ s : Site L → ZMod (2 * (m + 1)), F (cov s).1 = Fintype.card (Site L → Bool) * ∑ s, F s := by
  refine (Equiv.sum_comp cov fun p : (Site L → Fin (m + 1)) × (Site L → Bool) => F p.1).trans ?_
  rw [Fintype.sum_prod_type, mul_sum]
  exact sum_congr rfl fun s _ => by
    show ∑ _y : Site L → Bool, F s = _
    rw [sum_const, card_univ, nsmul_eq_mul]

theorem Z_ginibre {β β' ζ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ β') (hζ : 0 ≤ ζ) :
    Z (m + 1) L β ζ * Z (m + 1) L β' 0 ≤ Z (m + 1) L β' ζ * Z (m + 1) L β 0 := by
  have h := ginibre (lb (L := L) (m := m)) (fun x : Site L => Pi.evalAddMonoidHom (fun _ : Site L => ZMod (2 * (m + 1))) x) hβ hβ' hζ
  simp only [sum_lb, sum_ls] at h
  rw [sum_cov fun s => Real.exp (β * equalBonds s + ζ * favoured s), sum_cov fun s => Real.exp (β' * equalBonds s),
    sum_cov fun s => Real.exp (β' * equalBonds s + ζ * favoured s), sum_cov fun s => Real.exp (β * equalBonds s)] at h
  have hc : (0 : ℝ) < Fintype.card (Site L → Bool) := by exact_mod_cast Fintype.card_pos
  simp only [Z, zero_mul, add_zero]
  refine le_of_mul_le_mul_left ?_ (mul_pos hc hc)
  linarith

/-- The mixed derivative of the pressure is not negative. -/
theorem press_mixed {β β' ζ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ β') (hζ : 0 ≤ ζ) :
    press (m + 1) L β ζ - press (m + 1) L β 0 ≤ press (m + 1) L β' ζ - press (m + 1) L β' 0 := by
  have hm : 1 ≤ m + 1 := by omega
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
                                        positivity
  have h := Real.log_le_log (mul_pos (Z_pos hm β ζ) (Z_pos hm β' 0)) (Z_ginibre (L := L) (m := m) hβ hβ' hζ)
  rw [Real.log_mul (Z_pos hm _ _).ne' (Z_pos hm _ _).ne', Real.log_mul (Z_pos hm _ _).ne' (Z_pos hm _ _).ne'] at h
  simp only [press]
  rw [← sub_div, ← sub_div, div_le_div_iff_of_pos_right hL]
  linarith

theorem equalBonds_le {q : ℕ} (s : Site L → Fin q) : (equalBonds s : ℝ) ≤ 3 * (L : ℝ) ^ 3 := by
  have h : equalBonds s ≤ ∑ _x : Site L, ∑ _i : Fin 3, 1 := sum_le_sum fun x _ => sum_le_sum fun i _ => by split_ifs <;> simp
  have h2 : ∑ _x : Site L, ∑ _i : Fin 3, 1 = 3 * L ^ 3 := by simp [ZMod.card, mul_comm]
  exact_mod_cast h.trans h2.le

/-- The pressure does not decrease in `β` and has slope at most `3`. -/
theorem press_lip {β β' ζ : ℝ} (hβ' : β ≤ β') :
    press (m + 1) L β ζ ≤ press (m + 1) L β' ζ ∧ press (m + 1) L β' ζ ≤ press (m + 1) L β ζ + 3 * (β' - β) := by
  have hm : 1 ≤ m + 1 := by omega
  have hL : (0 : ℝ) < (L : ℝ) ^ 3 := by have : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
                                        positivity
  have h1 : Z (m + 1) L β ζ ≤ Z (m + 1) L β' ζ := sum_le_sum fun s _ => Real.exp_le_exp.2 (by
    have := mul_le_mul_of_nonneg_right hβ' (Nat.cast_nonneg (α := ℝ) (equalBonds s)); linarith)
  have h2 : Z (m + 1) L β' ζ ≤ Real.exp (3 * (β' - β) * (L : ℝ) ^ 3) * Z (m + 1) L β ζ := by
    rw [Z, Z, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_left (equalBonds_le s) (sub_nonneg.2 hβ'); linarith
  constructor
  · exact div_le_div_of_nonneg_right (Real.log_le_log (Z_pos hm _ _) h1) hL.le
  · have h3 := Real.log_le_log (Z_pos hm _ _) h2
    rw [Real.log_mul (Real.exp_pos _).ne' (Z_pos hm _ _).ne', Real.log_exp] at h3
    simp only [press]
    rw [div_le_iff₀ hL, add_mul, div_mul_cancel₀ _ hL.ne']
    linarith
end torus

section limit
variable {m : ℕ} {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ}

theorem slope_mono (hp : IsPressure (m + 1) p) {β β' ζ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ β') (hζ : 0 < ζ) :
    (p β ζ - p β 0) / ζ ≤ (p β' ζ - p β' 0) / ζ :=
  div_le_div_of_nonneg_right (le_of_tendsto_of_tendsto' ((hp β ζ).sub (hp β 0)) ((hp β' ζ).sub (hp β' 0)) fun _ => press_mixed hβ hβ' hζ.le) hζ.le

/-- **The density does not decrease in `β`.** -/
theorem theta_mono (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) : MonotoneOn θ (Set.Ioi 0) := fun β hβ β' hβ' h =>
  le_of_tendsto_of_tendsto (hθ β hβ) (hθ β' hβ') (by filter_upwards [self_mem_nhdsWithin] with ζ hζ using slope_mono hp (le_of_lt hβ) h hζ)

theorem p_lip (hp : IsPressure (m + 1) p) {β β' : ℝ} (ζ : ℝ) (h : β ≤ β') : p β ζ ≤ p β' ζ ∧ p β' ζ ≤ p β ζ + 3 * (β' - β) :=
  ⟨le_of_tendsto_of_tendsto' (hp β ζ) (hp β' ζ) fun _ => (press_lip h).1,
    le_of_tendsto_of_tendsto' (hp β' ζ) ((hp β ζ).add_const _) fun _ => (press_lip h).2⟩

/-- The pressure is convex in the field. -/
theorem p_convex (hp : IsPressure (m + 1) p) {β : ℝ} (hβ : 0 < β) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (p β x - p β 0) / x ≤ (p β y - p β 0) / y := by
  set w := Real.exp β - 1 with hwdef
  have hw : 0 < w := by have := Real.add_one_lt_exp hβ.ne'; linarith
  let f : ℕ → ℝ → ℝ := fun k ζ => (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) w ζ)
  let g : ℕ → ℝ → ℝ := fun k ζ => av w ζ fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s
  have hd : ∀ k ζ, HasDerivAt (f k) (g k ζ) ζ := fun k ζ => deriv_one hw ζ
  have hmono : ∀ k, Monotone (g k) := fun k =>
    monotone_of_hasDerivAt_nonneg (fun ζ => deriv_two hw ζ) fun ζ => mul_nonneg Vo_pos.le (var_nonneg hw ζ)
  have ht : ∀ ζ, Tendsto (fun k => f k ζ) atTop (𝓝 (p β ζ)) := fun ζ => by
    refine ((tendsto_add_atTop_iff_nat 1).2 (hp β ζ)).congr fun k => ?_
    exact press_eq m (2 ^ (k + 1)) (2 ^ k) (pow_succ' 2 k) β ζ
  have mvt : ∀ k {x y : ℝ}, x < y → ∃ c ∈ Set.Ioo x y, g k c = (f k y - f k x) / (y - x) := fun k x y hxy =>
    exists_hasDerivAt_eq_slope (f k) (g k) hxy (fun z _ => (hd k z).continuousAt.continuousWithinAt) fun z _ => hd k z
  have hy : 0 < y := hx.trans hxy
  refine le_of_tendsto_of_tendsto' (((ht x).sub (ht 0)).div_const x) (((ht y).sub (ht 0)).div_const y) fun k => ?_
  obtain ⟨c, hc, hc'⟩ := mvt k hx
  obtain ⟨e, he, he'⟩ := mvt k hxy
  have hce := hmono k (hc.2.le.trans he.1.le)
  rw [sub_zero] at hc'
  rw [← hc', le_div_iff₀ hy]
  have e1 : f k x - f k 0 = g k c * x := by rw [hc', div_mul_cancel₀ _ hx.ne']
  have e2 : f k y - f k x = g k e * (y - x) := by rw [he', div_mul_cancel₀ _ (sub_pos.2 hxy).ne']
  nlinarith [mul_le_mul_of_nonneg_right hce (sub_pos.2 hxy).le]

theorem theta_le_slope (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β ζ : ℝ} (hβ : 0 < β) (hζ : 0 < ζ) : θ β ≤ (p β ζ - p β 0) / ζ :=
  le_of_tendsto (hθ β hβ) (by filter_upwards [Ioo_mem_nhdsGT hζ] with x hx using p_convex hp hβ hx.1 hx.2)

/-- `θ` is continuous from the right, in the form that is needed. -/
theorem theta_right (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ) {β t : ℝ} (hβ : 0 < β) (h : ∀ β', β < β' → t ≤ θ β') : t ≤ θ β := by
  refine ge_of_tendsto (hθ β hβ) ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ
  have hζ' : 0 < ζ := hζ
  rw [le_div_iff₀ hζ']
  refine le_of_forall_pos_le_add fun η hη => ?_
  have h1 := h (β + η / 3) (by linarith)
  have h2 := theta_le_slope hp hθ (β := β + η / 3) (by linarith) hζ'
  have h3 := h1.trans h2
  rw [le_div_iff₀ hζ'] at h3
  have h4 := (p_lip hp ζ (show β ≤ β + η / 3 by linarith)).2
  have h5 := (p_lip hp 0 (show β ≤ β + η / 3 by linarith)).1
  linarith

/-- **From the weak statement to the full one**: the jump is a jump of a nondecreasing function at one `β'`. -/
theorem WeakJumpStatement.jump {δ : ℝ} (hδ : 0 < δ) (h : WeakJumpStatement (m + 1) δ) : JumpStatement (m + 1) δ := by
  obtain ⟨p, θ, hp, hθ, β₀, β₁, h0, h01, ha, hb, hgap⟩ := h
  have hmono := theta_mono hp hθ
  refine ⟨p, θ, hp, hθ, hmono, ?_⟩
  let A : Set ℝ := {β | 0 < β ∧ θ β ≤ 1 / 2 - δ}
  have hA0 : β₀ ∈ A := ⟨h0, ha⟩
  have hbd : BddAbove A := ⟨β₁, fun β hβ => by
    by_contra hc
    push Not at hc
    have := hmono (show (0 : ℝ) < β₁ by linarith) hβ.1 hc.le
    linarith [hβ.2]⟩
  have hs : β₀ ≤ sSup A := le_csSup hbd hA0
  have hup : ∀ β, sSup A < β → 1 / 2 + δ ≤ θ β := fun β hβ => by
    rcases hgap β (hs.trans hβ.le) with h | h
    · exact absurd (le_csSup hbd (show β ∈ A from ⟨h0.trans_le (hs.trans hβ.le), h⟩)) (not_le.2 hβ)
    · exact h
  refine ⟨sSup A, h0.trans_le hs, fun β hβ0 hβ => ?_, fun β hβ => ?_⟩
  · obtain ⟨a, haA, hlt⟩ := exists_lt_of_lt_csSup ⟨β₀, hA0⟩ hβ
    exact (hmono hβ0 haA.1 hlt.le).trans haA.2
  · rcases hβ.eq_or_lt with h | h
    · rw [← h]; exact theta_right hp hθ (h0.trans_le hs) hup
    · exact hup β h
end limit

end Potts
