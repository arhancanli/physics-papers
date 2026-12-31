/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ZeroConductivity.Bounds

/-!
# The bound for the correlation of two pairs in discrete time

`corr_discrete`: the sum over the pairs `(x₁, y₁) ∈ 𝔅` of `|Tr (M^a (E P₁* E) M^b (E P₀ E))|`, `a + b + 2 = 2^(m+2)`, in terms of the explicit
function `hh`; `φ`, `ψ` measure the distance from `x₀` and `y₀`.
-/

open Matrix Finset
open scoped Kronecker ComplexOrder

namespace ZeroConductivity

theorem trace_cast {n : Type} [Fintype n] [DecidableEq n] {N : ℕ} [NeZero N] (Z : ZMod N → Matrix n n ℂ) :
    trace (PN (fun i => Z (i : ℕ)) N) = ∑ p : ZMod N → n, ∏ i, Z i (p i) (p (i + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero (NeZero.ne N))).symm⟩
  rw [trace_paths]
  refine sum_congr rfl fun p _ => prod_congr rfl fun i _ => ?_
  rw [ZMod.natCast_zmod_val]

theorem PN_add {n : Type} [Fintype n] [DecidableEq n] (Y : ℕ → Matrix n n ℂ) (a b : ℕ) :
    PN Y (a + b) = PN Y a * PN (fun i => Y (a + i)) b := by
  induction b with
  | zero => rw [add_zero, PN, mul_one]
  | succ b ih => rw [← add_assoc, PN, ih, PN, mul_assoc]

theorem PN_congr {n : Type} [Fintype n] [DecidableEq n] {Y : ℕ → Matrix n n ℂ} {X : Matrix n n ℂ} (a : ℕ) (h : ∀ i < a, Y i = X) :
    PN Y a = X ^ a := by
  induction a with
  | zero => rfl
  | succ a ih => rw [PN, ih (fun i hi => h i (by omega)), h a (by omega), pow_succ]

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The pair operators sit at the times `N - 1` and `a`. -/
def geo {N a b : ℕ} (hN : N = a + b + 2) {x0 y0 x1 y1 : Λ} (h0 : x0 ≠ y0) (h1 : x1 ≠ y1) : Geo N Λ where
  k0 := -1
  k1 := (a : ZMod N)
  x0 := x0
  y0 := y0
  x1 := x1
  y1 := y1
  hk := by
    intro h
    have h2 : ((a + 1 : ℕ) : ZMod N) = 0 := by push_cast; rw [← h]; ring
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by omega) h2
    omega
  h0 := h0
  h1 := h1

theorem trace_geo {N a b : ℕ} [NeZero N] (hN : N = a + b + 2) {x0 y0 x1 y1 : Λ} (h0 : x0 ≠ y0) (h1 : x1 ≠ y1) (α ε : ℝ) (K : Λ → Λ → ℝ) :
    ∑ n, Wh (geo hN h0 h1) α ε K n
      = trace (Mst α ε K ^ a * (Edg α * prs cE x1 y1 * Edg α) * Mst α ε K ^ b * (Edg α * pr dE x0 y0 * Edg α)) := by
  have h := trace_cast (YY (geo hN h0 h1) α ε K)
  unfold Wh
  rw [← h]
  have cast0 : ∀ i < N, ((i : ℕ) : ZMod N) = -1 ↔ i = N - 1 := fun i hi => by
    constructor
    · intro e
      have h2 : ((i + 1 : ℕ) : ZMod N) = 0 := by push_cast; rw [e]; ring
      rw [ZMod.natCast_eq_zero_iff] at h2
      have := Nat.le_of_dvd (by omega) h2
      omega
    · rintro rfl
      rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have cast1 : ∀ i < N, ((i : ℕ) : ZMod N) = (a : ZMod N) ↔ i = a := fun i hi => by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
  have y : ∀ i < N, YY (geo hN h0 h1) α ε K (i : ZMod N) = if i = N - 1 then Edg α * pr dE x0 y0 * Edg α else
      if i = a then Edg α * prs cE x1 y1 * Edg α else Mst α ε K := fun i hi => by
    unfold YY
    rw [show (geo hN h0 h1).k0 = -1 from rfl, show (geo hN h0 h1).k1 = (a : ZMod N) from rfl]
    simp only [cast0 i hi, cast1 i hi]
    rfl
  have e : PN (fun i => YY (geo hN h0 h1) α ε K (i : ZMod N)) N
      = Mst α ε K ^ a * (Edg α * prs cE x1 y1 * Edg α) * Mst α ε K ^ b * (Edg α * pr dE x0 y0 * Edg α) := by
    conv_lhs => rw [show PN (fun i => YY (geo hN h0 h1) α ε K (i : ZMod N)) N
      = PN (fun i => YY (geo hN h0 h1) α ε K (i : ZMod N)) ((a + 1) + b + 1) by congr 1; omega]
    rw [PN, PN_add, PN, PN_congr a (X := Mst α ε K) fun i hi => ?_, PN_congr b (X := Mst α ε K) fun i hi => ?_, y a (by omega),
      y (a + 1 + b) (by omega), if_neg (by omega), if_pos rfl, if_pos (by omega)]
    · rw [y _ (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [y _ (by omega), if_neg (by omega), if_neg (by omega)]
  rw [e]

/-- **The bound in discrete time.** -/
theorem corr_discrete (m : ℕ) {a b : ℕ} (hN : 2 ^ (m + 1 + 1) = a + b + 2) {α ε rh κ T A r q D : ℝ} {K : Λ → Λ → ℝ} {φ ψ : Λ → ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hε : 0 ≤ ε) (hK : ∀ x, K x x = 0) (hK0 : ∀ x y, 0 ≤ K x y) (hKs : ∀ x y, K x y = K y x) (hrh : 0 ≤ rh)
    (hcd : (Fintype.card (Conf Λ) : ℝ) ≤ rh ^ 2 ^ (m + 1 + 1) * Sm (m + 1) (Mst α ε K)) (hT : ∀ x, ∑ y, K x y ≤ T)
    (hφ : ∀ x y, K x y ≠ 0 → φ y - φ x ≤ 1) (hψ : ∀ x y, K x y ≠ 0 → ψ y - ψ x ≤ 1) (hκ : 0 ≤ κ) (hq : 0 < q) (hA : 0 ≤ A) (hr : 0 ≤ r)
    (e1 : α ^ 2 * (1 + ε * rh * T * Real.exp κ) / q + α ^ 2 * Real.sqrt 2 * (ε * rh * T * Real.exp κ) * r * q ≤ 1)
    (e2 : α ^ 2 * (1 + ε * rh * T * Real.exp κ) * r * q + α ^ 2 * Real.sqrt 2 * (ε * rh * T * Real.exp κ) / q ≤ r)
    (hA1 : 1 ≤ A * (1 - α ^ 2 * r * q * (1 + ε * rh * T * Real.exp κ + Real.sqrt 2 * (ε * rh * T * Real.exp κ))) * (1 - q ^ 2 ^ (m + 1 + 1)))
    {x0 y0 : Λ} (hb : x0 ≠ y0) (B : Finset (Λ × Λ)) (hB : ∀ p ∈ B, p.1 ≠ p.2)
    (hD1 : ∀ p ∈ B, D ≤ (φ p.1 - φ x0) + (ψ p.2 - ψ y0)) (hD2 : ∀ p ∈ B, D ≤ (φ p.2 - φ x0) + (ψ p.1 - ψ y0)) :
    ∑ p ∈ B, ‖trace (Mst α ε K ^ a * (Edg α * prs cE p.1 p.2 * Edg α) * Mst α ε K ^ b * (Edg α * pr dE x0 y0 * Edg α))‖
      ≤ 4 * rh ^ 2 * Sm (m + 1) (Mst α ε K) * (Real.exp (-(κ * D))
        * (hh (2 ^ (m + 1 + 1)) A r q b + hh (2 ^ (m + 1 + 1)) A r q a) ^ 2) := by
  classical
  set N := 2 ^ (m + 1 + 1) with hNdef
  haveI : NeZero N := ⟨by positivity⟩
  set Z := Sm (m + 1) (Mst α ε K) with hZ
  have hZ0 : 0 ≤ Z := Sm_nonneg _ _
  have h2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  set w : Stp N Λ → ℝ := wt (α ^ 2) (ε * rh) (Real.sqrt 2) K with hw
  have hwn : ∀ st, 0 ≤ w st := fun st => wt_nonneg (by positivity) (by positivity) h2 hK0 st
  set I := Fintype.card (Head N Λ) + 1 with hI
  -- the walks from `x` to `z`, both signs at the start
  set F : Λ → Λ → ℝ := fun x z => ∑ s : Bool, G w (a : ZMod N) z I (nxt (-1) (x, s)) with hF
  have hF0 : ∀ x z, 0 ≤ F x z := fun x z => sum_nonneg fun s _ => G_nonneg hwn _ _ _ _
  set H := hh N A r q b + hh N A r q a with hH
  have d1 : dst (a : ZMod N) (nxt (-1 : ZMod N) ((), true)).1 true = b := by
    unfold dst nxt
    simp only [if_true]
    have : (-1 - 1 - (a : ZMod N)) = ((b : ℕ) : ZMod N) := by
      have h3 : ((a + b + 2 : ℕ) : ZMod N) = 0 := by rw [← hN]; exact ZMod.natCast_self N
      push_cast at h3
      linear_combination -h3
    rw [this, ZMod.val_natCast_of_lt (by omega)]
  have d2 : dst (a : ZMod N) (nxt (-1 : ZMod N) ((), false)).1 false = a := by
    unfold dst nxt
    simp only [Bool.false_eq_true, if_false, neg_add_cancel, sub_zero]
    rw [ZMod.val_natCast_of_lt (by omega)]
  have hsum : ∀ (θ : Λ → ℝ), (∀ x y, K x y ≠ 0 → θ y - θ x ≤ 1) → ∀ x, ∑ z, Real.exp (κ * (θ z - θ x)) * F x z ≤ H := by
    intro θ hθ x
    have key := fun h => sum_G_le (N := N) (a := α ^ 2) (e := ε * rh) (c := Real.sqrt 2) (φ := θ) (by positivity) (by positivity) h2 hK0 hT
      hθ hκ hq hA hr e1 e2 hA1 (a : ZMod N) I h
    have k1 := key (nxt (-1) (x, true))
    have k2 := key (nxt (-1) (x, false))
    have e3 : ∑ z, Real.exp (κ * (θ z - θ x)) * F x z = ∑ z, Real.exp (κ * (θ z - θ x)) * G w (a : ZMod N) z I (nxt (-1) (x, true))
        + ∑ z, Real.exp (κ * (θ z - θ x)) * G w (a : ZMod N) z I (nxt (-1) (x, false)) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun z _ => ?_
      rw [hF]; simp only [Fintype.sum_bool]; ring
    have d1' : dst (a : ZMod N) (nxt (-1 : ZMod N) (x, true)).1 (nxt (-1 : ZMod N) (x, true)).2.2 = b := d1
    have d2' : dst (a : ZMod N) (nxt (-1 : ZMod N) (x, false)).1 (nxt (-1 : ZMod N) (x, false)).2.2 = a := d2
    rw [d1'] at k1
    rw [d2'] at k2
    rw [e3, hH]
    exact add_le_add k1 k2
  have hH0 : 0 ≤ H := (sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hF0 x0 z)).trans (hsum φ hφ x0)
  have one : ∀ p ∈ B, ‖trace (Mst α ε K ^ a * (Edg α * prs cE p.1 p.2 * Edg α) * Mst α ε K ^ b * (Edg α * pr dE x0 y0 * Edg α))‖
      ≤ 2 * rh ^ 2 * Z * (F x0 p.1 * F y0 p.2 + F x0 p.2 * F y0 p.1) := fun p hp => by
    have h := discrete_bound m (geo hN hb (hB p hp)) h0 h1 hε hK hK0 hKs hrh rfl hcd
    rw [trace_geo] at h
    refine h.trans (le_of_eq ?_)
    congr 1
    simp only [hF, Fintype.sum_bool]
    change _ = _
    simp only [geo]
    ring
  -- distribute the exponential weight
  have two : ∀ z z' : Λ, D ≤ (φ z - φ x0) + (ψ z' - ψ y0) → F x0 z * F y0 z'
      ≤ Real.exp (-(κ * D)) * ((Real.exp (κ * (φ z - φ x0)) * F x0 z) * (Real.exp (κ * (ψ z' - ψ y0)) * F y0 z')) := fun z z' hd => by
    have h3 : 1 ≤ Real.exp (-(κ * D)) * (Real.exp (κ * (φ z - φ x0)) * Real.exp (κ * (ψ z' - ψ y0))) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.one_le_exp ?_
      nlinarith
    calc F x0 z * F y0 z' = 1 * (F x0 z * F y0 z') := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right h3 (mul_nonneg (hF0 _ _) (hF0 _ _))
      _ = _ := by ring
  have prodle : ∀ (f : Λ × Λ → Λ × Λ), Set.InjOn f B → ∑ p ∈ B, (Real.exp (κ * (φ (f p).1 - φ x0)) * F x0 (f p).1)
      * (Real.exp (κ * (ψ (f p).2 - ψ y0)) * F y0 (f p).2) ≤ H ^ 2 := fun f hf => by
    rw [← sum_image (f := fun u : Λ × Λ => (Real.exp (κ * (φ u.1 - φ x0)) * F x0 u.1) * (Real.exp (κ * (ψ u.2 - ψ y0)) * F y0 u.2)) hf]
    refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun u _ _ =>
      mul_nonneg (mul_nonneg (Real.exp_pos _).le (hF0 _ _)) (mul_nonneg (Real.exp_pos _).le (hF0 _ _))).trans ?_
    rw [Fintype.sum_prod_type]
    simp only []
    rw [← Fintype.sum_mul_sum, pow_two]
    exact mul_le_mul (hsum φ hφ x0) (hsum ψ hψ y0) (sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (hF0 _ _)) hH0
  have t1 : ∑ p ∈ B, F x0 p.1 * F y0 p.2 ≤ Real.exp (-(κ * D)) * H ^ 2 :=
    (sum_le_sum fun p hp => two p.1 p.2 (hD1 p hp)).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (prodle id Function.injective_id.injOn) (Real.exp_pos _).le)
  have t2 : ∑ p ∈ B, F x0 p.2 * F y0 p.1 ≤ Real.exp (-(κ * D)) * H ^ 2 :=
    (sum_le_sum fun p hp => two p.2 p.1 (hD2 p hp)).trans (by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (prodle Prod.swap Prod.swap_injective.injOn) (Real.exp_pos _).le)
  calc _ ≤ ∑ p ∈ B, 2 * rh ^ 2 * Z * (F x0 p.1 * F y0 p.2 + F x0 p.2 * F y0 p.1) := sum_le_sum one
    _ = 2 * rh ^ 2 * Z * (∑ p ∈ B, F x0 p.1 * F y0 p.2 + ∑ p ∈ B, F x0 p.2 * F y0 p.1) := by rw [← mul_sum, sum_add_distrib]
    _ ≤ 2 * rh ^ 2 * Z * (Real.exp (-(κ * D)) * H ^ 2 + Real.exp (-(κ * D)) * H ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add t1 t2) (by positivity)
    _ = _ := by ring

end ZeroConductivity
