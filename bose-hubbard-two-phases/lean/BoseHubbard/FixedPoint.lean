/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.WeightedSums
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The insulator, part 3: the fixed point

The equation `q(m) v(m) = (2/U) ∑_{x,y} t_xy (e^{-v} T_xy e^v 1)(m)` for all configurations `m ≠ 1` has a solution `v` of size at most `1/5`, if the hopping
amplitudes at every site add up to at most `κ` and `U ≥ 78 κ` (`exists_v`). The iteration from `v = 0` is dominated, together with its increments, by the same
iteration for a function with values `≥ 0` (`Q_seq`), which stays of size `≤ 1/5` (`as_bd`); so it converges at every configuration, and no contraction estimate is
needed. The solution contains only configurations with as many particles as sites (`Neu`).
-/

namespace BoseHubbard.Mott
open Finset Filter Topology
open scoped ENNReal

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- `a`, `a'` dominate `f`, `f'` and `a - a'` dominates the difference. -/
def Q (f f' : (Λ → ℕ) → ℂ) (a a' : (Λ → ℕ) → ℝ≥0∞) : Prop := ∀ m, ‖f' m‖ₑ ≤ a' m ∧ ‖f m - f' m‖ₑ + a' m ≤ a m

section Q
variable {f f' g g' : (Λ → ℕ) → ℂ} {a a' b b' : (Λ → ℕ) → ℝ≥0∞}

omit [Fintype Λ] [DecidableEq Λ] in
theorem Q.left (h : Q f f' a a') (m) : ‖f m‖ₑ ≤ a m := by
  calc ‖f m‖ₑ = ‖(f m - f' m) + f' m‖ₑ := by rw [sub_add_cancel]
    _ ≤ ‖f m - f' m‖ₑ + ‖f' m‖ₑ := enorm_add_le _ _
    _ ≤ _ := (add_le_add_right (h m).1 _).trans (h m).2
omit [Fintype Λ] [DecidableEq Λ] in
theorem Q.diag (h : ∀ m, ‖f m‖ₑ ≤ a m) : Q f f a a := fun m => ⟨h m, by simp⟩

/-- The scalar rule behind the product. -/
theorem q_mul {u u' v v' : ℂ} {p p' q q' : ℝ≥0∞} (h1 : ‖u'‖ₑ ≤ p') (h2 : ‖u - u'‖ₑ + p' ≤ p) (h3 : ‖v'‖ₑ ≤ q') (h4 : ‖v - v'‖ₑ + q' ≤ q) :
    ‖u' * v'‖ₑ ≤ p' * q' ∧ ‖u * v - u' * v'‖ₑ + p' * q' ≤ p * q := by
  have hv : ‖v‖ₑ ≤ q := by
    calc ‖v‖ₑ = ‖(v - v') + v'‖ₑ := by rw [sub_add_cancel]
      _ ≤ ‖v - v'‖ₑ + ‖v'‖ₑ := enorm_add_le _ _
      _ ≤ _ := (add_le_add_right h3 _).trans h4
  refine ⟨by rw [enorm_mul]; gcongr, ?_⟩
  calc ‖u * v - u' * v'‖ₑ + p' * q' = ‖(u - u') * v + u' * (v - v')‖ₑ + p' * q' := by congr 2; ring
    _ ≤ (‖u - u'‖ₑ * ‖v‖ₑ + ‖u'‖ₑ * ‖v - v'‖ₑ) + p' * q' := by
        gcongr; exact (enorm_add_le _ _).trans (by rw [enorm_mul, enorm_mul])
    _ ≤ (‖u - u'‖ₑ * q + p' * ‖v - v'‖ₑ) + p' * q' := by gcongr
    _ = ‖u - u'‖ₑ * q + p' * (‖v - v'‖ₑ + q') := by ring
    _ ≤ ‖u - u'‖ₑ * q + p' * q := by gcongr
    _ = (‖u - u'‖ₑ + p') * q := by ring
    _ ≤ _ := by gcongr

theorem q_sum {κ : Type*} {s : Finset κ} {u u' : κ → ℂ} {p p' : κ → ℝ≥0∞} (h : ∀ k ∈ s, ‖u' k‖ₑ ≤ p' k ∧ ‖u k - u' k‖ₑ + p' k ≤ p k) :
    ‖∑ k ∈ s, u' k‖ₑ ≤ ∑ k ∈ s, p' k ∧ ‖∑ k ∈ s, u k - ∑ k ∈ s, u' k‖ₑ + ∑ k ∈ s, p' k ≤ ∑ k ∈ s, p k := by
  refine ⟨(enorm_sum_le _ _).trans (sum_le_sum fun k hk => (h k hk).1), ?_⟩
  rw [← sum_sub_distrib]
  calc _ ≤ ∑ k ∈ s, ‖u k - u' k‖ₑ + ∑ k ∈ s, p' k := by gcongr; exact enorm_sum_le _ _
    _ ≤ _ := by rw [← sum_add_distrib]; exact sum_le_sum fun k hk => (h k hk).2

theorem Q.cv (h : Q f f' a a') (h' : Q g g' b b') : Q (Mott.cv f g) (Mott.cv f' g') (Mott.cv a b) (Mott.cv a' b') := fun m =>
  q_sum fun B _ => q_mul (h _).1 (h _).2 (h' _).1 (h' _).2

/-- Multiplication by a constant `c` with `‖c‖ ≤ r`. -/
theorem q_const {u u' c : ℂ} {p p' r : ℝ≥0∞} (hc : ‖c‖ₑ = r) (h1 : ‖u'‖ₑ ≤ p') (h2 : ‖u - u'‖ₑ + p' ≤ p) :
    ‖c * u'‖ₑ ≤ r * p' ∧ ‖c * u - c * u'‖ₑ + r * p' ≤ r * p := by
  rw [← mul_sub, enorm_mul, enorm_mul, hc, ← mul_add]
  exact ⟨by gcongr, by gcongr⟩

theorem enorm_nat (n : ℕ) : ‖(n : ℂ)‖ₑ = n := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_natCast, ENNReal.ofReal_natCast]

theorem Q.hp (x y : Λ) (h : Q f f' a a') : Q (Mott.hp x y f) (Mott.hp x y f') (Mott.hp x y a) (Mott.hp x y a') := fun m => by
  simp only [Mott.hp]
  split_ifs
  · simp
  · refine q_const ?_ (h _).1 (h _).2
    have := enorm_nat (m y + 1); push_cast at this; exact this

theorem Q.add (h : Q f f' a a') (h' : Q g g' b b') : Q (fun m => f m + g m) (fun m => f' m + g' m) (fun m => a m + b m) (fun m => a' m + b' m) :=
  fun m => ⟨(enorm_add_le _ _).trans (add_le_add (h m).1 (h' m).1), by
    calc _ ≤ (‖f m - f' m‖ₑ + ‖g m - g' m‖ₑ) + (a' m + b' m) := by
          gcongr; rw [show f m + g m - (f' m + g' m) = (f m - f' m) + (g m - g' m) by ring]; exact enorm_add_le _ _
      _ = (‖f m - f' m‖ₑ + a' m) + (‖g m - g' m‖ₑ + b' m) := by ring
      _ ≤ _ := add_le_add (h m).2 (h' m).2⟩
theorem Q.sub (h : Q f f' a a') (h' : Q g g' b b') : Q (fun m => f m - g m) (fun m => f' m - g' m) (fun m => a m + b m) (fun m => a' m + b' m) := by
  have : Q (fun m => -g m) (fun m => -g' m) b b' := fun m => ⟨by rw [enorm_neg]; exact (h' m).1, by
    rw [show -g m - -g' m = -(g m - g' m) by ring, enorm_neg]; exact (h' m).2⟩
  simpa only [sub_eq_add_neg] using h.add this

theorem Q.dl : Q (dl (Λ := Λ)) dl dl dl := Q.diag fun m => by rw [Mott.dl, Mott.dl]; split_ifs <;> simp
theorem Q.tx (x : Λ) (h : Q f f' a a') : Q (Alg.tx x f) (Alg.tx x f') (ax x a) (ax x a') := fun m => by
  simp only [Alg.tx, ax]; split_ifs
  · simp
  · exact h m
theorem Q.ty (x y : Λ) (h : Q f f' a a') : Q (Alg.ty x y f) (Alg.ty x y f') (ay x y a) (ay x y a') := fun m => by
  simp only [Alg.ty, ay]; split_ifs
  · simp
  · exact h m
  · simp

/-- The conjugated hop is dominated by its majorant. -/
theorem Q.cj (x y : Λ) (h : Q f f' a a') (h' : Q g g' b b') : Q (Alg.cj x y f g) (Alg.cj x y f' g') (cM x y a b) (cM x y a' b') :=
  ((Q.dl.sub (h.tx x)).cv (Q.dl.sub (h.ty x y))).cv ((((Q.dl.add (h.tx x)).cv (Q.dl.add (h.ty x y))).cv h').hp x y)
end Q

/-! ### The iteration -/
section
variable (t : Λ → Λ → NNReal) (g : NNReal)

/-- `F v = ∑_{x,y} t_xy e^{-v} T_xy e^v 1`. -/
noncomputable def F (v : Alg Λ) : Alg Λ := ∑ x, ∑ y, ((t x y : ℝ) : ℂ) • Alg.cj x y v 1
/-- `G v = g F v / ∑ (m_z - 1)²`, zero at the vacuum. -/
noncomputable def G (v : Alg Λ) : Alg Λ := fun m => (((g * (lsq m : NNReal)⁻¹ : NNReal) : ℝ) : ℂ) * F t v m
noncomputable def GM (a : (Λ → ℕ) → ℝ≥0∞) : (Λ → ℕ) → ℝ≥0∞ :=
  fun m => ((g * (lsq m : NNReal)⁻¹ : NNReal) : ℝ≥0∞) * ∑ x, ∑ y, (t x y : ℝ≥0∞) * cM x y a dl m

theorem enorm_nn (r : NNReal) : ‖((r : ℝ) : ℂ)‖ₑ = r := by
  rw [← ofReal_norm_eq_enorm, Complex.norm_real, NNReal.norm_eq, ENNReal.ofReal_coe_nnreal]

theorem F_ap (v : Alg Λ) (m : Λ → ℕ) : F t v m = ∑ x, ∑ y, ((t x y : ℝ) : ℂ) * Alg.cj x y v 1 m := by
  have : ∀ (s : Finset Λ) (w : Λ → Alg Λ), (∑ x ∈ s, w x) m = ∑ x ∈ s, w x m := fun s w => Finset.sum_apply m s w
  rw [F, this]
  exact sum_congr rfl fun x _ => this _ _

variable {t g}
theorem Q.G {f f' : Alg Λ} {a a' : (Λ → ℕ) → ℝ≥0∞} (h : Q f f' a a') : Q (Mott.G t g f) (Mott.G t g f') (GM t g a) (GM t g a') := fun m => by
  simp only [Mott.G, GM, F_ap]
  have h1 := q_sum (s := univ) fun x (_ : x ∈ univ) => q_sum (s := univ) fun y (_ : y ∈ univ) =>
    q_const (enorm_nn (t x y)) (h.cj x y Q.dl m).1 (h.cj x y Q.dl m).2
  exact q_const (enorm_nn _) h1.1 h1.2

variable (t g) in
noncomputable def vs : ℕ → Alg Λ
  | 0 => 0
  | n + 1 => G t g (vs n)
variable (t g) in
noncomputable def as : ℕ → (Λ → ℕ) → ℝ≥0∞
  | 0 => 0
  | n + 1 => GM t g (as n)

theorem Q_seq (n : ℕ) : Q (vs t g (n + 1)) (vs t g n) (as t g (n + 1)) (as t g n) := by
  induction n with
  | zero =>
    intro m
    have h0 : Q (0 : Alg Λ) 0 0 0 := Q.diag fun m => by show ‖(0 : ℂ)‖ₑ ≤ _; simp
    refine ⟨by show ‖(0 : ℂ)‖ₑ ≤ _; simp, ?_⟩
    have := (h0.G (t := t) (g := g) m).1
    show ‖G t g 0 m - 0‖ₑ + 0 ≤ GM t g 0 m
    rwa [sub_zero, add_zero]
  | succ n ih => exact ih.G

/-- The condition on the coupling: hopping sum `κ`, `g = 2/U`. -/
structure Small (t : Λ → Λ → NNReal) (g κ : NNReal) : Prop where
  diag : ∀ x, t x x = 0
  out : ∀ x, ∑ y, t x y ≤ κ
  inn : ∀ y, ∑ x, t x y ≤ κ
  small : 39 * (g * κ) ≤ 1

variable {κ : NNReal} (H : Small t g κ)
include H

theorem as_bd (n : ℕ) : Bd (1 / 5 : NNReal) (as t g n) := by
  have h1 : ∀ x, ∑ y, (t x y : ℝ≥0∞) ≤ κ := fun x => by exact_mod_cast H.out x
  have h2 : ∀ y, ∑ x, (t x y : ℝ≥0∞) ≤ κ := fun y => by exact_mod_cast H.inn y
  have h3 : ∀ x, (t x x : ℝ≥0∞) = 0 := fun x => by rw [H.diag]; rfl
  induction n with
  | zero => intro z; simp [as, S]
  | succ n ih =>
    intro z
    calc S (fun m => ex z m * ((lsq m : ℝ≥0∞) * as t g (n + 1) m))
        ≤ S (fun m => (g : ℝ≥0∞) * (ex z m * ∑ x, ∑ y, (t x y : ℝ≥0∞) * cM x y (as t g n) dl m)) := by
          refine S_mono fun m => ?_
          show ex z m * ((lsq m : ℝ≥0∞) * (((g * (lsq m : NNReal)⁻¹ : NNReal) : ℝ≥0∞) * _)) ≤ _
          have h4 : (lsq m : ℝ≥0∞) * ((g * (lsq m : NNReal)⁻¹ : NNReal) : ℝ≥0∞) ≤ g := by
            rw [show (lsq m : ℝ≥0∞) = ((lsq m : NNReal) : ℝ≥0∞) by simp, ← ENNReal.coe_mul]
            refine ENNReal.coe_le_coe.mpr ?_
            by_cases h0 : (lsq m : NNReal) = 0
            · rw [h0, zero_mul]; exact bot_le
            · rw [mul_left_comm, mul_inv_cancel₀ h0, mul_one]
          calc _ = (lsq m : ℝ≥0∞) * ((g * (lsq m : NNReal)⁻¹ : NNReal) : ℝ≥0∞) * (ex z m * ∑ x, ∑ y, (t x y : ℝ≥0∞) * cM x y (as t g n) dl m) := by ring
            _ ≤ _ := by gcongr
      _ = (g : ℝ≥0∞) * S (fun m => ex z m * ∑ x, ∑ y, (t x y : ℝ≥0∞) * cM x y (as t g n) dl m) := S_mul _ _
      _ ≤ _ := mul_le_mul_right (F_bd h1 h2 h3 ih z) _
      _ ≤ _ := by
          obtain ⟨ν, hν⟩ : ∃ ν : NNReal, ν = 1 / 5 := ⟨_, rfl⟩
          rw [← hν]
          have h5 : g * (κ * (2 * ν * (1 + ν) * (1 + 2 * ν) ^ 2 + 3 * ν * (1 + ν) ^ 2 * (1 + 2 * ν) + 2 * (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2)) ≤ ν := by
            rw [hν]
            have h6 := H.small
            rw [← NNReal.coe_le_coe] at h6 ⊢
            push_cast at h6 ⊢
            have : (0 : ℝ) ≤ g * κ := by positivity
            nlinarith
          exact_mod_cast h5

theorem as_vac (n : ℕ) : as t g n 1 = 0 := by
  cases n with
  | zero => rfl
  | succ n => show ((g * (lsq (1 : Λ → ℕ) : NNReal)⁻¹ : NNReal) : ℝ≥0∞) * _ = 0; simp [lsq, sq]

theorem as_le (n : ℕ) (m : Λ → ℕ) : as t g n m ≤ (1 / 5 : NNReal) := by
  by_cases hm : m = 1
  · subst hm; rw [as_vac H]; exact bot_le
  · obtain ⟨z, hz⟩ := Function.ne_iff.mp hm
    refine le_trans ?_ (as_bd H n z)
    refine le_trans ?_ (ENNReal.le_tsum m)
    have h1 : (1 : ℝ≥0∞) ≤ lsq m := by exact_mod_cast one_le_lsq hz
    rw [ex, if_neg (show ¬ m z = 1 from hz), one_mul]
    calc as t g n m = 1 * as t g n m := (one_mul _).symm
      _ ≤ _ := by gcongr

theorem vs_cauchy (m : Λ → ℕ) : ∃ l : ℂ, Tendsto (fun n => vs t g n m) atTop (𝓝 l) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_edist_le_of_tsum_ne_top (fun n => ‖vs t g (n + 1) m - vs t g n m‖ₑ) (fun n => ?_) ?_)
  · rw [edist_comm, edist_eq_enorm_sub]
  · have h1 : ∀ n, ∑ k ∈ range n, ‖vs t g (k + 1) m - vs t g k m‖ₑ + as t g 0 m ≤ as t g n m := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [sum_range_succ, add_right_comm]
        refine le_trans ?_ (Q_seq n m).2
        rw [add_comm]; gcongr
    refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := 1 / 5)) (ENNReal.tsum_le_of_sum_range_le fun n => ?_)
    exact (le_self_add.trans (h1 n)).trans (as_le H n m)
end

/-! ### Continuity in each coordinate -/
/-- Coordinatewise convergence. -/
def Cg (f : ℕ → (Λ → ℕ) → ℂ) (l : (Λ → ℕ) → ℂ) : Prop := ∀ m, Tendsto (fun n => f n m) atTop (𝓝 (l m))
section Cg
variable {f g : ℕ → (Λ → ℕ) → ℂ} {l k : (Λ → ℕ) → ℂ}
theorem Cg.cv (h : Cg f l) (h' : Cg g k) : Cg (fun n => Mott.cv (f n) (g n)) (Mott.cv l k) := fun m =>
  tendsto_finset_sum _ fun B _ => (h _).mul (h' _)
omit [Fintype Λ] in
theorem Cg.hp (x y : Λ) (h : Cg f l) : Cg (fun n => Mott.hp x y (f n)) (Mott.hp x y l) := fun m => by
  simp only [Mott.hp]; split_ifs
  · exact tendsto_const_nhds
  · exact (h _).const_mul _
theorem Cg.cj (x y : Λ) (h : Cg f l) : Cg (fun n => Alg.cj x y (f n) 1) (Alg.cj x y l 1) := by
  have c1 : Cg (fun _ => dl (Λ := Λ)) dl := fun m => tendsto_const_nhds
  have hx : Cg (fun n => Alg.tx x (f n)) (Alg.tx x l) := fun m => by
    simp only [Alg.tx]; split_ifs; exacts [tendsto_const_nhds, h m]
  have hy : Cg (fun n => Alg.ty x y (f n)) (Alg.ty x y l) := fun m => by
    simp only [Alg.ty]; split_ifs; exacts [tendsto_const_nhds, h m, tendsto_const_nhds]
  have a1 : ∀ {u : ℕ → (Λ → ℕ) → ℂ} {w}, Cg u w → Cg (fun n m => dl m + u n m) (fun m => dl m + w m) := fun hu m => tendsto_const_nhds.add (hu m)
  have a2 : ∀ {u : ℕ → (Λ → ℕ) → ℂ} {w}, Cg u w → Cg (fun n m => dl m - u n m) (fun m => dl m - w m) := fun hu m => tendsto_const_nhds.sub (hu m)
  exact ((a2 hx).cv (a2 hy)).cv ((((a1 hx).cv (a1 hy)).cv c1).hp x y)
end Cg

/-! ### Neutral functions -/
/-- Only configurations with `N` particles occur. -/
def Neu (N : ℕ) (f : Alg Λ) : Prop := ∀ m, f m ≠ 0 → ∑ z, m z = N

section Neu
variable {f g : Alg Λ} {N : ℕ}
theorem sum_split (B : Finset Λ) (m : Λ → ℕ) : ∑ z, er B m z + ∑ z, rs B m z = ∑ z, m z + Fintype.card Λ := by
  rw [Fintype.card, card_eq_sum_ones, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : z ∈ B <;> simp [er, rs, h, add_comm]
/-- Factors with as many particles as sites do not change the number of particles. -/
theorem Neu.mul (h : Neu (Fintype.card Λ) f) (h' : Neu N g) : Neu N (f * g) := fun m hm => by
  obtain ⟨B, _, h0⟩ := exists_ne_zero_of_sum_ne_zero hm
  have h1 := h _ (left_ne_zero_of_mul h0); have h2 := h' _ (right_ne_zero_of_mul h0); have h3 := sum_split B m
  omega
theorem Neu.add (h : Neu N f) (h' : Neu N g) : Neu N (f + g) := fun m hm => by
  by_contra h0
  exact hm (by show f m + g m = 0; rw [not_not.mp (mt (h m) h0), not_not.mp (mt (h' m) h0), add_zero])
theorem Neu.smul (c : ℂ) (h : Neu N f) : Neu N (c • f) := fun m hm => h m (right_ne_zero_of_mul (a := c) hm)
theorem Neu.sub (h : Neu N f) (h' : Neu N g) : Neu N (f - g) := by
  have := h.add (h'.smul (-1)); rwa [neg_one_smul, ← sub_eq_add_neg] at this
theorem Neu.sum {ι : Type*} {s : Finset ι} {w : ι → Alg Λ} (h : ∀ k ∈ s, Neu N (w k)) : Neu N (∑ k ∈ s, w k) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; exact absurd rfl hm
  | insert a s ha ih =>
    rw [sum_insert ha]; exact (h a (mem_insert_self a s)).add (ih fun k hk => h k (mem_insert_of_mem hk))
theorem Neu.one : Neu (Fintype.card Λ) (1 : Alg Λ) := fun m hm => by
  have : m = 1 := by by_contra h; exact hm (if_neg h)
  subst this; simp
theorem mv_sum {x y : Λ} (hxy : x ≠ y) {m : Λ → ℕ} (hx : m x ≠ 0) : ∑ z, mv x y m z = ∑ z, m z := by
  have e : ∀ w : Λ → ℕ, ∑ z, w z = w x + (w y + ∑ z ∈ (univ.erase x).erase y, w z) := fun w => by
    rw [← add_sum_erase _ w (mem_univ x), ← add_sum_erase (univ.erase x) w (mem_erase.mpr ⟨hxy.symm, mem_univ y⟩)]
  rw [e, e m]
  have : ∑ z ∈ (univ.erase x).erase y, mv x y m z = ∑ z ∈ (univ.erase x).erase y, m z := sum_congr rfl fun z hz => by
    rw [mv, if_neg (ne_of_mem_erase (mem_of_mem_erase hz)), if_neg (ne_of_mem_erase hz)]
  rw [this, mv, mv, if_pos rfl, if_neg hxy.symm, if_pos rfl]; omega
theorem Neu.T {x y : Λ} (hxy : x ≠ y) (h : Neu N f) : Neu N (Alg.T x y f) := fun m hm => by
  have hm' : (if m x = 0 then (0 : ℂ) else ((m y : ℂ) + 1) * f (mv x y m)) ≠ 0 := hm
  split_ifs at hm' with hx
  · exact absurd rfl hm'
  · rw [← mv_sum hxy hx]; exact h _ (right_ne_zero_of_mul hm')
theorem Neu.cj {x y : Λ} (hxy : x ≠ y) (h : Neu (Fintype.card Λ) f) (h' : Neu N g) : Neu N (Alg.cj x y f g) := by
  have hx : Neu (Fintype.card Λ) (Alg.tx x f) := fun m hm => h m fun h0 => hm (by simp [Alg.tx, h0])
  have hy : Neu (Fintype.card Λ) (Alg.ty x y f) := fun m hm => h m fun h0 => hm (by simp [Alg.ty, h0])
  exact ((Neu.one.sub hx).mul (Neu.one.sub hy)).mul ((((Neu.one.add hx).mul (Neu.one.add hy)).mul h').T hxy)
theorem Neu.pow (h : Neu (Fintype.card Λ) f) (k : ℕ) : Neu (Fintype.card Λ) (f ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact Neu.one
  | succ k ih => rw [pow_succ]; exact ih.mul h
open IsNilpotent in
theorem Neu.exp (h : Neu (Fintype.card Λ) f) (h1 : f 1 = 0) : Neu (Fintype.card Λ) (exp f) := by
  rw [exp_eq_sum (Alg.nil h1)]
  exact Neu.sum fun k _ => by rw [Alg.qsmul_ap]; exact (h.pow k).smul _
end Neu

/-- **The solution.** -/
theorem exists_v {t : Λ → Λ → NNReal} {g κ : NNReal} (H : Small t g κ) : ∃ v : Alg Λ, v 1 = 0 ∧ G t g v = v ∧ Neu (Fintype.card Λ) v
    ∧ Bd (1 / 5 : NNReal) (fun m => ‖v m‖ₑ) := by
  obtain ⟨v, hv⟩ : ∃ v : Alg Λ, ∀ m, Tendsto (fun n => vs t g n m) atTop (𝓝 (v m)) := by
    choose v hv using vs_cauchy H; exact ⟨v, hv⟩
  have hG : Cg (fun n => G t g (vs t g n)) (G t g v) := fun m => by
    simp only [G, F_ap]
    refine Tendsto.const_mul _ (tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ => Tendsto.const_mul _ ?_)
    exact Cg.cj x y (fun m => hv m) m
  have hfix : G t g v = v := funext fun m => tendsto_nhds_unique (hG m) ((tendsto_add_atTop_iff_nat 1).mpr (hv m))
  refine ⟨v, ?_, hfix, fun m hm => ?_, fun z => ?_⟩
  · rw [← hfix]; simp [G, lsq, sq]
  · have h1 : ∀ n, Neu (Fintype.card Λ) (vs t g n) := fun n => by
      induction n with
      | zero => intro m hm; exact absurd rfl hm
      | succ n ih =>
        have h2 : Neu (Fintype.card Λ) (F t (vs t g n)) := Neu.sum fun x _ => Neu.sum fun y _ => by
          by_cases hxy : x = y
          · subst hxy; rw [H.diag]; intro m hm; exact absurd (by simp [Alg.smul_ap]) hm
          · exact (ih.cj hxy Neu.one).smul _
        exact fun m hm => h2 m (right_ne_zero_of_mul hm)
    by_contra h0
    have h3 : ∀ n, vs t g n m = 0 := fun n => not_not.mp (mt (h1 n m) h0)
    exact hm (tendsto_nhds_unique (hv m) (by simp only [h3]; exact tendsto_const_nhds))
  · rw [S, ENNReal.tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    refine le_of_tendsto' (x := atTop) (f := fun n : ℕ => ∑ m ∈ s, ex z m * ((lsq m : ℝ≥0∞) * ‖vs t g n m‖ₑ))
      (tendsto_finset_sum s fun m _ => ?_) fun n => ?_
    · have h1 : Tendsto (fun n => ‖vs t g n m‖ₑ) atTop (𝓝 ‖v m‖ₑ) := (continuous_enorm.tendsto _).comp (hv m)
      refine ENNReal.Tendsto.const_mul (ENNReal.Tendsto.const_mul h1 (Or.inr (ENNReal.natCast_ne_top _))) (Or.inr ?_)
      rw [ex]; split_ifs <;> simp
    · refine le_trans ?_ (as_bd H n z)
      refine le_trans (sum_le_sum fun m _ => ?_) (ENNReal.sum_le_tsum s)
      gcongr
      exact (Q_seq n m).1
end BoseHubbard.Mott
