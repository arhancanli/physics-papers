/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BoseHubbard.Excitations
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The insulator, part 2: sums over all configurations

Weighted sums `S f = ∑_m f(m)` of functions with values in `[0, ∞]`. The weights `1` and `m_y` are multiplicative over disjoint excitations, and the indicator
of "the site `z` is excited" (`ex z`) is subadditive; hence the sums of a product are bounded by products of sums (`S_cv`, `S_cv2`). With
`q(m) = ∑_z (m_z - 1)²` (`lsq`) the size of a function `a` is the least `ν` with `∑_{m : m_z ≠ 1} q(m) a(m) ≤ ν` for every site `z` (`Bd ν a`).
Proved here: a bound for the sum over all bonds of the conjugated hops in terms of `ν` only, uniformly in the number of sites (`F_bd`).
-/

namespace BoseHubbard.Mott
open Finset
open scoped ENNReal

variable {Λ : Type*} [Fintype Λ] [DecidableEq Λ]

/-- The sum over all configurations. -/
noncomputable def S (f : (Λ → ℕ) → ℝ≥0∞) : ℝ≥0∞ := ∑' m, f m

theorem S_mono {f g : (Λ → ℕ) → ℝ≥0∞} (h : ∀ m, f m ≤ g m) : S f ≤ S g := ENNReal.tsum_le_tsum h
theorem S_add (f g : (Λ → ℕ) → ℝ≥0∞) : S (fun m => f m + g m) = S f + S g := ENNReal.tsum_add
theorem S_mul (c : ℝ≥0∞) (f : (Λ → ℕ) → ℝ≥0∞) : S (fun m => c * f m) = c * S f := ENNReal.tsum_mul_left
theorem S_sum {κ : Type*} (s : Finset κ) (f : κ → (Λ → ℕ) → ℝ≥0∞) : S (fun m => ∑ k ∈ s, f k m) = ∑ k ∈ s, S (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [S]
  | insert a s ha ih => simp only [sum_insert ha]; rw [S_add, ih]

/-- Splittings `m ↦ (m off B, m on B)` are pairs of configurations, each pair at most once. -/
theorem S_split (G : (Λ → ℕ) → (Λ → ℕ) → ℝ≥0∞) :
    S (fun m => ∑ B ∈ (sp m).powerset, G (er B m) (rs B m)) ≤ ∑' a, ∑' b, G a b := by
  have h1 : ∀ m : Λ → ℕ, ∑ B ∈ (sp m).powerset, G (er B m) (rs B m) = ∑' B : {B // B ∈ (sp m).powerset}, G (er B.1 m) (rs B.1 m) :=
    fun m => (Finset.tsum_subtype _ (fun B => G (er B m) (rs B m))).symm
  simp only [S, h1]
  rw [← ENNReal.tsum_sigma' (fun p : (Σ m : Λ → ℕ, {B // B ∈ (sp m).powerset}) => G (er p.2.1 p.1) (rs p.2.1 p.1)),
    ← ENNReal.tsum_prod]
  refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun p : (Σ m : Λ → ℕ, {B // B ∈ (sp m).powerset}) => (er p.2.1 p.1, rs p.2.1 p.1))
    ?_ (fun q => G q.1 q.2)
  rintro ⟨m, B, hB⟩ ⟨m', B', hB'⟩ h
  simp only [Prod.mk.injEq] at h
  have hBB : B = B' := by
    have h1 := congrArg sp h.2
    rwa [sp_rs, sp_rs, inter_eq_right.mpr (mem_powerset.mp hB), inter_eq_right.mpr (mem_powerset.mp hB')] at h1
  subst hBB
  have : m = m' := by
    funext z
    by_cases hz : z ∈ B
    · have := congrFun h.2 z; simpa [rs, hz] using this
    · have := congrFun h.1 z; simpa [er, hz] using this
  subst this; rfl

/-- A weight that is multiplicative over disjoint excitations. -/
def Mw (w : (Λ → ℕ) → ℝ≥0∞) : Prop := ∀ B m, w m = w (er B m) * w (rs B m)
/-- A second weight, subadditive over disjoint excitations. -/
def Sw (c : (Λ → ℕ) → ℝ≥0∞) : Prop := ∀ B m, c m ≤ c (er B m) + c (rs B m)

theorem S_cv {w : (Λ → ℕ) → ℝ≥0∞} (hw : Mw w) (f g : (Λ → ℕ) → ℝ≥0∞) :
    S (fun m => w m * cv f g m) ≤ S (fun m => w m * f m) * S (fun m => w m * g m) := by
  calc S (fun m => w m * cv f g m) = S (fun m => ∑ B ∈ (sp m).powerset, (w (er B m) * f (er B m)) * (w (rs B m) * g (rs B m))) := by
        congr 1; funext m; rw [cv, mul_sum]; exact sum_congr rfl fun B _ => by rw [hw B m]; ring
    _ ≤ ∑' a, ∑' b, (w a * f a) * (w b * g b) := S_split fun a b => (w a * f a) * (w b * g b)
    _ = _ := by simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, S]

theorem S_cv2 {w c : (Λ → ℕ) → ℝ≥0∞} (hw : Mw w) (hc : Sw c) (f g : (Λ → ℕ) → ℝ≥0∞) :
    S (fun m => c m * (w m * cv f g m)) ≤ S (fun m => c m * (w m * f m)) * S (fun m => w m * g m)
      + S (fun m => w m * f m) * S (fun m => c m * (w m * g m)) := by
  calc S (fun m => c m * (w m * cv f g m))
      ≤ S (fun m => ∑ B ∈ (sp m).powerset, ((c (er B m) * (w (er B m) * f (er B m))) * (w (rs B m) * g (rs B m))
          + (w (er B m) * f (er B m)) * (c (rs B m) * (w (rs B m) * g (rs B m))))) := by
        refine S_mono fun m => ?_
        rw [cv, mul_sum, mul_sum]
        refine sum_le_sum fun B _ => ?_
        rw [hw B m]
        calc _ ≤ (c (er B m) + c (rs B m)) * (w (er B m) * w (rs B m) * (f (er B m) * g (rs B m))) := by gcongr; exact hc B m
          _ = _ := by ring
    _ ≤ ∑' a, ∑' b, ((c a * (w a * f a)) * (w b * g b) + (w a * f a) * (c b * (w b * g b))) :=
        S_split fun a b => (c a * (w a * f a)) * (w b * g b) + (w a * f a) * (c b * (w b * g b))
    _ = _ := by simp only [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, S]

/-! ### The weights -/
/-- `1` if `z` is excited. -/
def ex (z : Λ) (m : Λ → ℕ) : ℝ≥0∞ := if m z = 1 then 0 else 1
/-- `1` if `x` or `y` is excited. -/
def tch (x y : Λ) (m : Λ → ℕ) : ℝ≥0∞ := if m x = 1 ∧ m y = 1 then 0 else 1
/-- `(n - 1)²`. -/
def sq (k : ℕ) : ℕ := ((k : ℤ) - 1).natAbs ^ 2
/-- `∑_z (m_z - 1)²`. -/
def lsq (m : Λ → ℕ) : ℕ := ∑ z, sq (m z)

theorem one_le_sq {k : ℕ} (h : k ≠ 1) : 1 ≤ sq k := Nat.one_le_pow _ _ (by omega)
theorem le_two_sq {k : ℕ} (h : k ≠ 1) : k ≤ 2 * sq k := by
  obtain rfl | ⟨j, rfl⟩ : k = 0 ∨ ∃ j, k = j + 2 := by
    rcases k with _ | _ | j
    · exact Or.inl rfl
    · exact absurd rfl h
    · exact Or.inr ⟨j, rfl⟩
  · exact Nat.zero_le _
  · have : sq (j + 2) = (j + 1) ^ 2 := by rw [sq]; congr 1; omega
    rw [this]; nlinarith
theorem sq_le (z : Λ) (m : Λ → ℕ) : sq (m z) ≤ lsq m := single_le_sum (f := fun z => sq (m z)) (fun _ _ => Nat.zero_le _) (mem_univ z)
theorem one_le_lsq {m : Λ → ℕ} {z : Λ} (h : m z ≠ 1) : 1 ≤ lsq m := (one_le_sq h).trans (sq_le z m)
theorem le_two_lsq {m : Λ → ℕ} {z : Λ} (h : m z ≠ 1) (y : Λ) : m y ≤ 2 * lsq m := by
  by_cases hy : m y = 1
  · have := one_le_lsq h; omega
  · exact (le_two_sq hy).trans (Nat.mul_le_mul_left 2 (sq_le y m))

theorem mw_one : Mw (fun _ : Λ → ℕ => (1 : ℝ≥0∞)) := fun _ _ => (mul_one 1).symm
theorem mw_occ (y : Λ) : Mw (fun m : Λ → ℕ => (m y : ℝ≥0∞)) := fun B m => by
  show (m y : ℝ≥0∞) = ((er B m y : ℕ) : ℝ≥0∞) * ((rs B m y : ℕ) : ℝ≥0∞)
  by_cases h : y ∈ B <;> simp [er, rs, h]
theorem sw_ex (z : Λ) : Sw (ex z : (Λ → ℕ) → ℝ≥0∞) := fun B m => by
  by_cases h : z ∈ B <;> simp [ex, er, rs, h]

/-- The sum of `hop f` is bounded by the sum of `n_y f`. -/
theorem S_hp {x y : Λ} (hxy : x ≠ y) {w w' : (Λ → ℕ) → ℝ≥0∞} (hw : ∀ m, m x ≠ 0 → w m ≤ w' (mv x y m)) (f : (Λ → ℕ) → ℝ≥0∞) :
    S (fun m => w m * hp x y f m) ≤ S (fun m => w' m * ((m y : ℝ≥0∞) * f m)) := by
  have h1 : S (fun m => w m * hp x y f m) = ∑' m : {m : Λ → ℕ | m x ≠ 0}, w m.1 * hp x y f m.1 := by
    rw [S, tsum_subtype {m : Λ → ℕ | m x ≠ 0} (fun m => w m * hp x y f m)]
    refine tsum_congr fun m => ?_
    by_cases h : m x = 0
    · rw [Set.indicator_of_notMem (by simpa using h), hp, if_pos h, mul_zero]
    · rw [Set.indicator_of_mem (by simpa using h)]
  rw [h1]
  calc _ ≤ ∑' m : {m : Λ → ℕ | m x ≠ 0}, (fun n : Λ → ℕ => w' n * ((n y : ℝ≥0∞) * f n)) (mv x y m.1) := by
        refine ENNReal.tsum_le_tsum fun m => ?_
        have hy : mv x y m.1 y = m.1 y + 1 := by rw [mv, if_neg hxy.symm, if_pos rfl]
        rw [hp, if_neg m.2]
        show _ ≤ w' (mv x y m.1) * (((mv x y m.1 y : ℕ) : ℝ≥0∞) * f (mv x y m.1))
        rw [hy, Nat.cast_add, Nat.cast_one]
        gcongr
        exact hw m.1 m.2
    _ ≤ _ := by
        refine ENNReal.tsum_comp_le_tsum_of_injective (f := fun m : {m : Λ → ℕ | m x ≠ 0} => mv x y m.1) ?_
          (fun n : Λ → ℕ => w' n * ((n y : ℝ≥0∞) * f n))
        rintro ⟨m, hm⟩ ⟨m', hm'⟩ h
        refine Subtype.ext (funext fun z => ?_)
        have h2 := congrFun h z
        simp only [Set.mem_setOf_eq] at hm hm'
        simp only [mv] at h2
        by_cases h3 : z = x
        · subst h3; simp only [if_true] at h2; show m z = m' z; omega
        · by_cases h4 : z = y
          · subst h4; simp only [if_neg h3, if_true] at h2; show m z = m' z; omega
          · simpa only [if_neg h3, if_neg h4] using h2

/-- The mark of the two ends of a bond. -/
def dd (z x y : Λ) : ℝ≥0∞ := if z = x ∨ z = y then 1 else 0

theorem S_hp0 {x y : Λ} (hxy : x ≠ y) (f : (Λ → ℕ) → ℝ≥0∞) : S (hp x y f) ≤ S (fun m => (m y : ℝ≥0∞) * f m) := by
  have := S_hp hxy (w := fun _ => 1) (w' := fun _ => 1) (fun _ _ => le_rfl) f
  simpa only [one_mul] using this

theorem S_hpz {x y : Λ} (hxy : x ≠ y) (z : Λ) (f : (Λ → ℕ) → ℝ≥0∞) : S (fun m => ex z m * hp x y f m)
    ≤ S (fun m => ex z m * ((m y : ℝ≥0∞) * f m)) + dd z x y * S (fun m => (m y : ℝ≥0∞) * f m) := by
  refine (S_hp hxy (w' := fun m => ex z m + dd z x y) (fun m _ => ?_) f).trans (le_of_eq ?_)
  · by_cases h : z = x ∨ z = y
    · refine le_trans ?_ (le_add_left (le_refl (dd z x y)))
      rw [dd, if_pos h, ex]; split_ifs <;> simp
    · push Not at h
      refine le_trans (le_of_eq ?_) (le_add_right (le_refl _))
      rw [ex, ex, mv, if_neg h.1, if_neg h.2]
  · rw [← S_mul, ← S_add]; congr 1; funext m; ring

/-! ### The majorant of the conjugated hop -/
/-- `ax`, `ay`: the parts of `a` that touch `x`, and `y` but not `x`. -/
def ax (x : Λ) (a : (Λ → ℕ) → ℝ≥0∞) : (Λ → ℕ) → ℝ≥0∞ := fun m => if m x = 1 then 0 else a m
def ay (x y : Λ) (a : (Λ → ℕ) → ℝ≥0∞) : (Λ → ℕ) → ℝ≥0∞ := fun m => if m x = 1 then (if m y = 1 then 0 else a m) else 0
noncomputable def P (x y : Λ) (a : (Λ → ℕ) → ℝ≥0∞) : (Λ → ℕ) → ℝ≥0∞ := cv (fun m => dl m + ax x a m) (fun m => dl m + ay x y a m)
/-- The majorant of `cj x y v φ` if `|v| ≤ a`, `|φ| ≤ f`. -/
noncomputable def cM (x y : Λ) (a f : (Λ → ℕ) → ℝ≥0∞) : (Λ → ℕ) → ℝ≥0∞ := cv (P x y a) (hp x y (cv (P x y a) f))

/-- The size condition `∑_{m excited at z} (∑ l²) a(m) ≤ ν` for every site `z`. -/
def Bd (ν : ℝ≥0∞) (a : (Λ → ℕ) → ℝ≥0∞) : Prop := ∀ z, S (fun m => ex z m * ((lsq m : ℝ≥0∞) * a m)) ≤ ν

theorem S_dl {w : (Λ → ℕ) → ℝ≥0∞} : S (fun m => w m * dl m) = w 1 := by
  rw [S, tsum_eq_single 1 fun m hm => by rw [dl, if_neg hm, mul_zero]]; rw [dl, if_pos rfl, mul_one]

section
variable {x y : Λ} {a : (Λ → ℕ) → ℝ≥0∞} {ν : ℝ≥0∞}

theorem S_dl_add (w f : (Λ → ℕ) → ℝ≥0∞) : S (fun m => w m * (dl m + f m)) = w 1 + S (fun m => w m * f m) := by
  rw [← S_dl (w := w), ← S_add]; congr 1; funext m; rw [mul_add]

theorem ex_occ (z y : Λ) (m : Λ → ℕ) : ex z m * (m y : ℝ≥0∞) ≤ 2 * (ex z m * (lsq m : ℝ≥0∞)) := by
  by_cases h : m z = 1
  · simp [ex, h]
  · rw [ex, if_neg h, one_mul, one_mul]; exact_mod_cast le_two_lsq h y
theorem ex_one (z : Λ) (m : Λ → ℕ) : ex z m ≤ ex z m * (lsq m : ℝ≥0∞) := by
  by_cases h : m z = 1
  · simp [ex, h]
  · rw [ex, if_neg h, one_mul]; exact_mod_cast one_le_lsq h

theorem ax_le (m : Λ → ℕ) : ax x a m ≤ ex x m * a m := by rw [ax, ex]; split_ifs <;> simp
theorem ay_le (m : Λ → ℕ) : ay x y a m ≤ ex y m * a m := by rw [ay, ex]; split_ifs <;> simp
theorem axy (m : Λ → ℕ) : ax x a m + ay x y a m = tch x y m * a m := by
  by_cases h1 : m x = 1 <;> by_cases h2 : m y = 1 <;> simp [ax, ay, tch, h1, h2]

theorem bd0 (h : Bd ν a) {f : (Λ → ℕ) → ℝ≥0∞} {z : Λ} (hf : ∀ m, f m ≤ ex z m * a m) : S f ≤ ν := by
  refine (S_mono fun m => ?_).trans (h z)
  calc f m ≤ ex z m * a m := hf m
    _ ≤ (ex z m * lsq m) * a m := by gcongr; exact ex_one z m
    _ = _ := by ring
theorem bd1 (h : Bd ν a) {f : (Λ → ℕ) → ℝ≥0∞} {z : Λ} (hf : ∀ m, f m ≤ ex z m * a m) (y : Λ) : S (fun m => (m y : ℝ≥0∞) * f m) ≤ 2 * ν := by
  refine le_trans ?_ (mul_le_mul_right (h z) 2)
  rw [← S_mul]
  refine S_mono fun m => ?_
  calc (m y : ℝ≥0∞) * f m ≤ (m y : ℝ≥0∞) * (ex z m * a m) := by gcongr; exact hf m
    _ = (ex z m * m y) * a m := by ring
    _ ≤ (2 * (ex z m * lsq m)) * a m := mul_le_mul_left (ex_occ z y m) _
    _ = _ := by ring

theorem P0 (h : Bd ν a) : S (P x y a) ≤ (1 + ν) * (1 + ν) := by
  have := S_cv mw_one (fun m => dl m + ax x a m) (fun m => dl m + ay x y a m)
  rw [S_dl_add, S_dl_add] at this
  simp only [one_mul] at this
  exact this.trans (by gcongr; exacts [bd0 h ax_le, bd0 h ay_le])
theorem P1 (h : Bd ν a) : S (fun m => (m y : ℝ≥0∞) * P x y a m) ≤ (1 + 2 * ν) * (1 + 2 * ν) := by
  have := S_cv (mw_occ y) (fun m => dl m + ax x a m) (fun m => dl m + ay x y a m)
  rw [S_dl_add, S_dl_add] at this
  simp only [Pi.one_apply, Nat.cast_one] at this
  exact this.trans (by gcongr; exacts [bd1 h ax_le y, bd1 h ay_le y])
theorem ex_vac (z : Λ) : ex z (1 : Λ → ℕ) = 0 := by simp [ex]
theorem P0z (h : Bd ν a) (z : Λ) : S (fun m => ex z m * P x y a m) ≤ (1 + ν) * S (fun m => ex z m * (tch x y m * a m)) := by
  have := S_cv2 mw_one (sw_ex z) (fun m => dl m + ax x a m) (fun m => dl m + ay x y a m)
  simp only [one_mul] at this
  rw [S_dl_add, S_dl_add, ex_vac, zero_add, zero_add] at this
  have e1 := S_dl_add (Λ := Λ) (fun _ => 1) (ax x a); have e2 := S_dl_add (Λ := Λ) (fun _ => 1) (ay x y a)
  simp only [one_mul] at e1 e2
  rw [e1, e2] at this
  calc _ ≤ _ := this
    _ ≤ S (fun m => ex z m * ax x a m) * (1 + ν) + (1 + ν) * S (fun m => ex z m * ay x y a m) := by
        gcongr; exacts [bd0 h ay_le, bd0 h ax_le]
    _ = (1 + ν) * (S (fun m => ex z m * ax x a m) + S (fun m => ex z m * ay x y a m)) := by ring
    _ = _ := by rw [← S_add]; congr 2; funext m; rw [← mul_add, axy]
theorem P1z (h : Bd ν a) (z : Λ) : S (fun m => ex z m * ((m y : ℝ≥0∞) * P x y a m))
    ≤ (1 + 2 * ν) * S (fun m => ex z m * ((m y : ℝ≥0∞) * (tch x y m * a m))) := by
  have := S_cv2 (mw_occ y) (sw_ex z) (fun m => dl m + ax x a m) (fun m => dl m + ay x y a m)
  have e3 : ∀ f : (Λ → ℕ) → ℝ≥0∞, S (fun m => ex z m * ((m y : ℝ≥0∞) * (dl m + f m))) = S (fun m => ex z m * ((m y : ℝ≥0∞) * f m)) := fun f => by
    have := S_dl_add (Λ := Λ) (fun m => ex z m * (m y : ℝ≥0∞)) f
    simp only [ex_vac, zero_mul, zero_add, mul_assoc] at this
    exact this
  rw [e3, e3, S_dl_add, S_dl_add] at this
  simp only [Pi.one_apply, Nat.cast_one] at this
  calc _ ≤ _ := this
    _ ≤ S (fun m => ex z m * ((m y : ℝ≥0∞) * ax x a m)) * (1 + 2 * ν) + (1 + 2 * ν) * S (fun m => ex z m * ((m y : ℝ≥0∞) * ay x y a m)) := by
        gcongr; exacts [bd1 h ay_le y, bd1 h ax_le y]
    _ = (1 + 2 * ν) * (S (fun m => ex z m * ((m y : ℝ≥0∞) * ax x a m)) + S (fun m => ex z m * ((m y : ℝ≥0∞) * ay x y a m))) := by ring
    _ = _ := by rw [← S_add]; congr 2; funext m; rw [← axy]; ring

/-- **One bond**: the part of the majorant that touches `z`. -/
theorem cM_z (hxy : x ≠ y) (h : Bd ν a) (z : Λ) : S (fun m => ex z m * cM x y a dl m)
    ≤ (1 + ν) * (1 + 2 * ν) ^ 2 * S (fun m => ex z m * (tch x y m * a m))
      + (1 + ν) ^ 2 * (1 + 2 * ν) * S (fun m => ex z m * ((m y : ℝ≥0∞) * (tch x y m * a m)))
      + (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * dd z x y := by
  have h1 := S_cv2 mw_one (sw_ex z) (P x y a) (hp x y (P x y a))
  simp only [one_mul] at h1
  rw [cM, cv_dl]
  calc _ ≤ _ := h1
    _ ≤ ((1 + ν) * S (fun m => ex z m * (tch x y m * a m))) * ((1 + 2 * ν) * (1 + 2 * ν))
        + ((1 + ν) * (1 + ν)) * ((1 + 2 * ν) * S (fun m => ex z m * ((m y : ℝ≥0∞) * (tch x y m * a m)))
          + dd z x y * ((1 + 2 * ν) * (1 + 2 * ν))) := by
        gcongr
        · exact P0z h z
        · exact (S_hp0 hxy _).trans (P1 h)
        · exact P0 h
        · exact (S_hpz hxy z _).trans (add_le_add (P1z h z) (mul_le_mul_right (P1 h) _))
    _ = _ := by ring

/-- **One bond**: the full sum, with a further factor `f`. -/
theorem cM_f (hxy : x ≠ y) (h : Bd ν a) (f : (Λ → ℕ) → ℝ≥0∞) :
    S (cM x y a f) ≤ (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * S (fun m => (m y : ℝ≥0∞) * f m) := by
  have h1 := S_cv mw_one (P x y a) (hp x y (cv (P x y a) f))
  simp only [one_mul] at h1
  calc _ ≤ _ := h1
    _ ≤ ((1 + ν) * (1 + ν)) * (((1 + 2 * ν) * (1 + 2 * ν)) * S (fun m => (m y : ℝ≥0∞) * f m)) := by
        gcongr
        · exact P0 h
        · exact (S_hp0 hxy _).trans ((S_cv (mw_occ y) _ _).trans (by gcongr; exact P1 h))
    _ = _ := by ring
end

/-! ### Sums over the bonds -/
section
variable {t : Λ → Λ → ℝ≥0∞} {κ : ℝ≥0∞} (h1 : ∀ x, ∑ y, t x y ≤ κ) (h2 : ∀ y, ∑ x, t x y ≤ κ)
include h1 h2

theorem bonds (α β : ℕ) (m : Λ → ℕ) : ∑ x, ∑ y, t x y * (α * (sq (m x) : ℝ≥0∞) + β * (sq (m y) : ℝ≥0∞)) ≤ (α + β) * κ * lsq m := by
  have e : ((lsq m : ℕ) : ℝ≥0∞) = ∑ x, (sq (m x) : ℝ≥0∞) := by rw [lsq, Nat.cast_sum]
  calc _ = α * ∑ x, (sq (m x) : ℝ≥0∞) * ∑ y, t x y + β * ∑ y, (sq (m y) : ℝ≥0∞) * ∑ x, t x y := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
        · rw [sum_comm]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
    _ ≤ α * ∑ x, (sq (m x) : ℝ≥0∞) * κ + β * ∑ y, (sq (m y) : ℝ≥0∞) * κ := by
        gcongr with x _ y _
        · exact h1 x
        · exact h2 y
    _ = _ := by rw [e, ← sum_mul]; ring

theorem bonds_z (z : Λ) : ∑ x, ∑ y, t x y * dd z x y ≤ 2 * κ := by
  calc _ ≤ ∑ x, ∑ y, ((if z = x then t x y else 0) + if z = y then t x y else 0) := by
        gcongr with x _ y _
        rw [dd]; by_cases a1 : z = x <;> by_cases a2 : z = y <;> simp [a1, a2]
    _ = ∑ y, t z y + ∑ x, t x z := by
        simp only [sum_add_distrib]
        congr 1
        · rw [sum_eq_single z (fun x _ hx => by simp [Ne.symm hx]) (by simp)]; simp
        · exact sum_congr rfl fun x _ => by simp
    _ ≤ κ + κ := add_le_add (h1 z) (h2 z)
    _ = _ := by ring

theorem tch_le (x y : Λ) (m : Λ → ℕ) : tch x y m ≤ (1 : ℕ) * (sq (m x) : ℝ≥0∞) + (1 : ℕ) * (sq (m y) : ℝ≥0∞) := by
  by_cases hx : m x = 1
  · by_cases hy : m y = 1
    · simp [tch, hx, hy]
    · rw [tch, if_neg fun h => hy h.2]; have := one_le_sq hy; exact_mod_cast (by omega : 1 ≤ 1 * sq (m x) + 1 * sq (m y))
  · rw [tch, if_neg fun h => hx h.1]; have := one_le_sq hx; exact_mod_cast (by omega : 1 ≤ 1 * sq (m x) + 1 * sq (m y))
theorem tch_occ (x y : Λ) (m : Λ → ℕ) : (m y : ℝ≥0∞) * tch x y m ≤ (1 : ℕ) * (sq (m x) : ℝ≥0∞) + (2 : ℕ) * (sq (m y) : ℝ≥0∞) := by
  by_cases hy : m y = 1
  · by_cases hx : m x = 1
    · simp [tch, hx, hy]
    · rw [tch, if_neg fun h => hx h.1, hy]; have := one_le_sq hx; exact_mod_cast (by omega : 1 * 1 ≤ 1 * sq (m x) + 2 * sq 1)
  · rw [tch, if_neg fun h => hy h.2]; have := le_two_sq hy; exact_mod_cast (by omega : m y * 1 ≤ 1 * sq (m x) + 2 * sq (m y))

/-- **All bonds**: the sum over the bonds of the parts of the majorant that touch `z`. -/
theorem F_bd {ν : ℝ≥0∞} (hd : ∀ x, t x x = 0) {a : (Λ → ℕ) → ℝ≥0∞} (h : Bd ν a) (z : Λ) :
    S (fun m => ex z m * ∑ x, ∑ y, t x y * cM x y a dl m)
      ≤ κ * (2 * ν * (1 + ν) * (1 + 2 * ν) ^ 2 + 3 * ν * (1 + ν) ^ 2 * (1 + 2 * ν) + 2 * (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2) := by
  have e1 : S (fun m => ex z m * ∑ x, ∑ y, t x y * cM x y a dl m) = ∑ x, ∑ y, t x y * S (fun m => ex z m * cM x y a dl m) := by
    simp only [← S_mul, ← S_sum]; congr 1; funext m; simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have e2 : ∀ w : Λ → Λ → (Λ → ℕ) → ℝ≥0∞, ∑ x, ∑ y, t x y * S (fun m => ex z m * (w x y m * a m))
      = S (fun m => ex z m * ((∑ x, ∑ y, t x y * w x y m) * a m)) := fun w => by
    simp only [← S_mul, ← S_sum]; congr 1; funext m; simp only [mul_sum, sum_mul]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have b1 : ∑ x, ∑ y, t x y * S (fun m => ex z m * (tch x y m * a m)) ≤ 2 * κ * ν := by
    rw [e2]
    calc _ ≤ S (fun m => (2 * κ) * (ex z m * ((lsq m : ℝ≥0∞) * a m))) := by
          refine S_mono fun m => ?_
          have h3 : ∑ x, ∑ y, t x y * tch x y m ≤ 2 * κ * lsq m := by
            refine (sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_right (tch_le h1 h2 x y m) _).trans ((bonds h1 h2 1 1 m).trans (le_of_eq ?_))
            norm_num
          calc _ ≤ ex z m * ((2 * κ * lsq m) * a m) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by rw [S_mul]; gcongr; exact h z
  have b2 : ∑ x, ∑ y, t x y * S (fun m => ex z m * ((m y : ℝ≥0∞) * (tch x y m * a m))) ≤ 3 * κ * ν := by
    have := e2 fun x y m => (m y : ℝ≥0∞) * tch x y m
    simp only [mul_assoc] at this
    rw [this]
    calc _ ≤ S (fun m => (3 * κ) * (ex z m * ((lsq m : ℝ≥0∞) * a m))) := by
          refine S_mono fun m => ?_
          have h3 : ∑ x, ∑ y, t x y * ((m y : ℝ≥0∞) * tch x y m) ≤ 3 * κ * lsq m := by
            refine (sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_right (tch_occ h1 h2 x y m) _).trans ((bonds h1 h2 1 2 m).trans (le_of_eq ?_))
            norm_num
          calc _ ≤ ex z m * ((3 * κ * lsq m) * a m) := by gcongr
            _ = _ := by ring
      _ ≤ _ := by rw [S_mul]; gcongr; exact h z
  rw [e1]
  calc _ ≤ ∑ x, ∑ y, ((1 + ν) * (1 + 2 * ν) ^ 2 * (t x y * S (fun m => ex z m * (tch x y m * a m)))
          + (1 + ν) ^ 2 * (1 + 2 * ν) * (t x y * S (fun m => ex z m * ((m y : ℝ≥0∞) * (tch x y m * a m))))
          + (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * (t x y * dd z x y)) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        by_cases hxy : x = y
        · subst hxy; simp [hd]
        · calc _ ≤ _ := mul_le_mul_right (cM_z hxy h z) (t x y)
            _ = _ := by ring
    _ = (1 + ν) * (1 + 2 * ν) ^ 2 * (∑ x, ∑ y, t x y * S (fun m => ex z m * (tch x y m * a m)))
          + (1 + ν) ^ 2 * (1 + 2 * ν) * (∑ x, ∑ y, t x y * S (fun m => ex z m * ((m y : ℝ≥0∞) * (tch x y m * a m))))
          + (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * (∑ x, ∑ y, t x y * dd z x y) := by
        simp only [sum_add_distrib, mul_sum]
    _ ≤ (1 + ν) * (1 + 2 * ν) ^ 2 * (2 * κ * ν) + (1 + ν) ^ 2 * (1 + 2 * ν) * (3 * κ * ν) + (1 + ν) ^ 2 * (1 + 2 * ν) ^ 2 * (2 * κ) := by
        gcongr; exact bonds_z h1 h2 z
    _ = _ := by ring
end
end BoseHubbard.Mott
