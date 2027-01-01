import PairOrder.Core
import Mathlib.Algebra.Order.Chebyshev

/-!
# One spin cannot be in a singlet with every site of a large grid

The grid lemma, with an explicit constant and without compactness. A family `η i j` of vectors on a grid with `n ≥ 1000`
rows and columns; `s i j` maps the singlet of the extra spin and the spin at the place `(i, j)` to the empty place,
`ν i j` tests whether there is a spin at `(i, j)`. All that is used (`h1`, `h2`):

* `η i j` is a singlet at its own place: `⟨v, η i j⟩ ≤ ‖s i j v‖ ‖η i j‖` for every `v`;
* at every other place the extra spin knows nothing about the spin there: the singlet has weight one quarter,
  `‖s i j (η i' j')‖² = ‖ν i j (η i' j')‖² / 4`.

Then `η` is not near any family of the form `x i + y j`: the squared distance is at least `10⁻⁴` of the squared norm.
Idea: the form `Q = ‖s v‖² - ‖ν v‖² / 4` of the place `z` vanishes on `η x` for every `x ≠ z`, so its sum over a row, a column,
the grid is of order one; for `η = r + d` with `∑ d = 0` this gives `Q (r i) + Q (d j) ≈ 0`, so the singlet weight of `r i` and
`d j` at `(i, j)` is a quarter of their norms, and `‖η‖² = ‖s r + s d‖² ≤ 2 (1/4) (‖r‖² + ‖d‖²) ≈ ‖η‖² / 2`: contradiction.
-/

open Finset

namespace PairOrder.Nodal

variable {K K₁ K₂ : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K] [NormedAddCommGroup K₁]
  [InnerProductSpace ℝ K₁] [NormedAddCommGroup K₂] [InnerProductSpace ℝ K₂]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The form `‖s v‖² - ‖ν v‖² / 4`. -/
noncomputable def form (s : K →ₗ[ℝ] K₁) (ν : K →ₗ[ℝ] K₂) (u v : K) : ℝ := ⟪s u, s v⟫ - 1 / 4 * ⟪ν u, ν v⟫

section Form

variable (s : K →ₗ[ℝ] K₁) (ν : K →ₗ[ℝ] K₂)

theorem form_add_left (u u' v : K) : form s ν (u + u') v = form s ν u v + form s ν u' v := by
  simp only [form, map_add, inner_add_left]; ring

theorem form_comm (u v : K) : form s ν u v = form s ν v u := by
  simp only [form, real_inner_comm]

theorem form_add_right (u v v' : K) : form s ν u (v + v') = form s ν u v + form s ν u v' := by
  rw [form_comm, form_add_left, form_comm s ν v, form_comm s ν v']

theorem form_smul_left (a : ℝ) (u v : K) : form s ν (a • u) v = a * form s ν u v := by
  simp only [form, map_smul, real_inner_smul_left]; ring

theorem form_sum_right {ι : Type*} (T : Finset ι) (u : K) (f : ι → K) :
    form s ν u (∑ i ∈ T, f i) = ∑ i ∈ T, form s ν u (f i) := by
  simp only [form, map_sum, inner_sum, mul_sum, sum_sub_distrib]

theorem form_sum_left {ι : Type*} (T : Finset ι) (u : K) (f : ι → K) :
    form s ν (∑ i ∈ T, f i) u = ∑ i ∈ T, form s ν (f i) u := by
  rw [form_comm, form_sum_right]; simp only [form_comm]

theorem form_self (v : K) : form s ν v v = ‖s v‖ ^ 2 - 1 / 4 * ‖ν v‖ ^ 2 := by
  simp only [form, real_inner_self_eq_norm_sq]

variable {s ν}

theorem abs_form_le (hs : ∀ v, ‖s v‖ ≤ ‖v‖) (hν : ∀ v, ‖ν v‖ ≤ ‖v‖) (u v : K) :
    |form s ν u v| ≤ 5 / 4 * (‖u‖ * ‖v‖) := by
  have h1 : |⟪s u, s v⟫| ≤ ‖u‖ * ‖v‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hs u) (hs v) (norm_nonneg _) (norm_nonneg _))
  have h2 : |⟪ν u, ν v⟫| ≤ ‖u‖ * ‖v‖ := (abs_real_inner_le_norm _ _).trans
    (mul_le_mul (hν u) (hν v) (norm_nonneg _) (norm_nonneg _))
  rw [abs_le] at h1 h2 ⊢
  simp only [form]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- Changing the vector a little changes the form a little. -/
theorem form_near (hs : ∀ v, ‖s v‖ ≤ ‖v‖) (hν : ∀ v, ‖ν v‖ ≤ ‖v‖) {w x e : K} (h : x = w + e) :
    |form s ν w w - form s ν x x| ≤ 1 / 100 * ‖x‖ ^ 2 + 158 * ‖e‖ ^ 2 := by
  have e1 : form s ν x x = form s ν w w + 2 * form s ν x e - form s ν e e := by
    have : form s ν w w = form s ν (x + (-1 : ℝ) • e) (x + (-1 : ℝ) • e) := by rw [h]; congr 1 <;> module
    rw [this, form_add_left, form_add_right, form_add_right, form_smul_left, form_smul_left,
      form_comm s ν x ((-1 : ℝ) • e), form_comm s ν e ((-1 : ℝ) • e), form_smul_left, form_smul_left,
      form_comm s ν e x]; ring
  have h1 := abs_form_le hs hν x e
  have h2 := abs_form_le hs hν e e
  rw [abs_le] at h1 h2
  rw [e1, abs_le]
  constructor <;> nlinarith [sq_nonneg (‖x‖ - 125 * ‖e‖), sq_nonneg ‖e‖, h1.1, h1.2, h2.1, h2.2]

end Form

/-- Vectors whose mutual overlaps are at most one half of the maximum: the sum is at most half coherent. -/
theorem normSq_sum_le_half {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → K)
    (h : ∀ i j, i ≠ j → ⟪v i, v j⟫ ≤ 1 / 2 * (‖v i‖ * ‖v j‖)) :
    ‖∑ i, v i‖ ^ 2 ≤ (Fintype.card ι + 1) / 2 * ∑ i, ‖v i‖ ^ 2 := by
  have h1 : ∀ i j, ⟪v i, v j⟫ ≤ 1 / 2 * (‖v i‖ * ‖v j‖) + if i = j then 1 / 2 * ‖v i‖ ^ 2 else 0 := by
    intro i j
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, real_inner_self_eq_norm_sq]; exact le_of_eq (by ring)
    · rw [if_neg hij, add_zero]; exact h i j hij
  have h2 : ‖∑ i, v i‖ ^ 2 ≤ ∑ i, ∑ j, (1 / 2 * (‖v i‖ * ‖v j‖) + if i = j then 1 / 2 * ‖v i‖ ^ 2 else 0) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact sum_le_sum fun i _ => by rw [inner_sum]; exact sum_le_sum fun j _ => h1 i j
  have h3 : ∑ i, ∑ j, (1 / 2 * (‖v i‖ * ‖v j‖) + if i = j then 1 / 2 * ‖v i‖ ^ 2 else 0)
      = 1 / 2 * (∑ i, ‖v i‖) ^ 2 + 1 / 2 * ∑ i, ‖v i‖ ^ 2 := by
    simp only [sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    rw [sq, sum_mul_sum, mul_sum, mul_sum]; simp only [mul_sum]
  have h4 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun i => ‖v i‖)
  rw [card_univ] at h4
  rw [h3] at h2
  linarith

section Main

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option maxHeartbeats 3200000 in
/-- **Grid lemma**, with an explicit constant. -/
theorem grid {n : ℝ} (hn : n = Fintype.card ι) (hn' : 1000 ≤ n) (s : ι → ι → K →ₗ[ℝ] K₁) (ν : ι → ι → K →ₗ[ℝ] K₂)
    (hs : ∀ i j v, ‖s i j v‖ ≤ ‖v‖) (hν : ∀ i j v, ‖ν i j v‖ ≤ ‖v‖) (η : ι → ι → K)
    (h1 : ∀ i j v, ⟪v, η i j⟫ ≤ ‖s i j v‖ * ‖η i j‖)
    (h2 : ∀ i j i' j', (i', j') ≠ (i, j) → ‖s i j (η i' j')‖ ^ 2 = 1 / 4 * ‖ν i j (η i' j')‖ ^ 2)
    {r g d : ι → K} {m : K} {e : ι → ι → K} (hr : ∀ i, r i = n⁻¹ • ∑ j, η i j) (hg : ∀ j, g j = n⁻¹ • ∑ i, η i j)
    (hm : m = n⁻¹ • ∑ i, r i) (hd : ∀ j, d j = g j - m) (he : ∀ i j, e i j = η i j - r i - d j) :
    ∑ i, ∑ j, ‖η i j‖ ^ 2 ≤ 10 ^ 4 * ∑ i, ∑ j, ‖e i j‖ ^ 2 := by
  have n0 : 0 < n := by linarith
  have cs : ∀ a : ℝ, ∑ _i : ι, a = n * a := fun a => by rw [sum_const, card_univ, nsmul_eq_mul, hn]
  have csK : ∀ a : K, ∑ _i : ι, a = n • a := fun a => by rw [sum_const, card_univ, hn, Nat.cast_smul_eq_nsmul]
  have hr' : ∀ i, ∑ j, η i j = n • r i := fun i => by rw [hr, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have hg' : ∀ j, ∑ i, η i j = n • g j := fun j => by rw [hg, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have hm' : ∑ i, r i = n • m := by rw [hm, smul_smul, mul_inv_cancel₀ n0.ne', one_smul]
  have hgm : ∑ j, g j = n • m := by
    have : ∑ j, n • g j = ∑ i, n • r i := by simp only [← hr', ← hg']; exact sum_comm
    rw [← smul_sum, ← smul_sum, hm'] at this
    exact smul_right_injective K n0.ne' this
  have hd0 : ∑ j, d j = 0 := by simp only [hd]; rw [sum_sub_distrib, hgm, csK, sub_self]
  have hw : ∀ i j, η i j = (r i + d j) + e i j := fun i j => by rw [he]; abel
  have he1 : ∀ i, ∑ j, e i j = 0 := fun i => by
    simp only [he]; rw [sum_sub_distrib, sum_sub_distrib, hr', csK, hd0]; simp
  have he2 : ∀ j, ∑ i, e i j = 0 := fun j => by
    simp only [he]; rw [sum_sub_distrib, sum_sub_distrib, hg', csK, hm', hd]; module
  -- overlaps of two singlets at different places
  have ov : ∀ i j i' j', (i', j') ≠ (i, j) → ⟪η i' j', η i j⟫ ≤ 1 / 2 * (‖η i' j'‖ * ‖η i j‖) := by
    intro i j i' j' hne
    have a : ‖s i j (η i' j')‖ ≤ 1 / 2 * ‖η i' j'‖ := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [h2 i j i' j' hne]; nlinarith [hν i j (η i' j'), norm_nonneg (ν i j (η i' j'))]
    refine (h1 i j (η i' j')).trans ?_
    calc _ ≤ 1 / 2 * ‖η i' j'‖ * ‖η i j‖ := by gcongr
      _ = _ := by ring
  set S := ∑ i, ∑ j, ‖η i j‖ ^ 2 with hS
  set E := ∑ i, ∑ j, ‖e i j‖ ^ 2 with hE
  have S0 : 0 ≤ S := by positivity
  have E0 : 0 ≤ E := by positivity
  have hS' : S = ∑ j, ∑ i, ‖η i j‖ ^ 2 := sum_comm
  have nsq : ∀ v : K, ‖n • v‖ ^ 2 = n ^ 2 * ‖v‖ ^ 2 := fun v => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  have R : n * ∑ i, ‖r i‖ ^ 2 ≤ (1 / 2 + 1 / (2 * n)) * S := by
    have a : ∀ i, n ^ 2 * ‖r i‖ ^ 2 ≤ (n + 1) / 2 * ∑ j, ‖η i j‖ ^ 2 := fun i => by
      have := normSq_sum_le_half (fun j => η i j) fun j j' hj => ov i j' i j (by simpa using hj)
      rwa [hr', nsq, ← hn] at this
    have b := sum_le_sum fun i (_ : i ∈ univ) => a i
    rw [← mul_sum, ← mul_sum, ← hS] at b
    have c : n * (n * ∑ i, ‖r i‖ ^ 2) ≤ n * ((1 / 2 + 1 / (2 * n)) * S) := by
      refine le_trans (le_of_eq (by ring)) (b.trans (le_of_eq ?_)); field_simp
    exact le_of_mul_le_mul_left c n0
  have G : n * ∑ j, ‖g j‖ ^ 2 ≤ (1 / 2 + 1 / (2 * n)) * S := by
    have a : ∀ j, n ^ 2 * ‖g j‖ ^ 2 ≤ (n + 1) / 2 * ∑ i, ‖η i j‖ ^ 2 := fun j => by
      have := normSq_sum_le_half (fun i => η i j) fun i i' hi => ov i' j i j (by simpa using hi)
      rwa [hg', nsq, ← hn] at this
    have b := sum_le_sum fun j (_ : j ∈ univ) => a j
    rw [← mul_sum, ← mul_sum, ← hS'] at b
    have c : n * (n * ∑ j, ‖g j‖ ^ 2) ≤ n * ((1 / 2 + 1 / (2 * n)) * S) := by
      refine le_trans (le_of_eq (by ring)) (b.trans (le_of_eq ?_)); field_simp
    exact le_of_mul_le_mul_left c n0
  -- orthogonal decomposition
  have D1 : ∑ j, ‖d j‖ ^ 2 = ∑ j, ‖g j‖ ^ 2 - n * ‖m‖ ^ 2 := by
    have : ∀ j, ‖d j‖ ^ 2 = ‖g j‖ ^ 2 - 2 * ⟪g j, m⟫ + ‖m‖ ^ 2 := fun j => by rw [hd, norm_sub_sq_real]
    simp only [this]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_inner, hgm, cs, real_inner_smul_left,
      real_inner_self_eq_norm_sq]; ring
  have P : S = n * ∑ i, ‖r i‖ ^ 2 + n * ∑ j, ‖d j‖ ^ 2 + E := by
    have a : ∀ i j, ‖η i j‖ ^ 2 = ‖r i‖ ^ 2 + ‖d j‖ ^ 2 + ‖e i j‖ ^ 2 + 2 * ⟪r i, d j⟫ + 2 * ⟪r i, e i j⟫
        + 2 * ⟪d j, e i j⟫ := fun i j => by
      rw [hw, norm_add_sq_real, norm_add_sq_real, inner_add_left]; ring
    have b1 : ∑ i, ∑ j, 2 * ⟪r i, d j⟫ = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [← mul_sum, ← inner_sum, hd0, inner_zero_right, mul_zero]
    have b2 : ∑ i, ∑ j, 2 * ⟪r i, e i j⟫ = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rw [← mul_sum, ← inner_sum, he1, inner_zero_right, mul_zero]
    have b3 : ∑ i, ∑ j, 2 * ⟪d j, e i j⟫ = 0 := by
      rw [sum_comm]; refine sum_eq_zero fun j _ => ?_
      rw [← mul_sum, ← inner_sum, he2, inner_zero_right, mul_zero]
    rw [hS]; simp only [a, sum_add_distrib]
    rw [b1, b2, b3, cs]; simp only [cs, ← mul_sum]; rw [hE]; ring
  have Mb : n ^ 2 * ‖m‖ ^ 2 ≤ 1 / n * S + E := by
    have : n * ∑ j, ‖d j‖ ^ 2 = n * ∑ j, ‖g j‖ ^ 2 - n ^ 2 * ‖m‖ ^ 2 := by rw [D1]; ring
    have h : (1 / 2 + 1 / (2 * n)) * S + (1 / 2 + 1 / (2 * n)) * S = S + 1 / n * S := by field_simp; ring
    have R' := R
    have G' := G
    rw [this] at P
    linarith [P, R', G', h]
  -- the forms at one place
  let Q : ι → ι → K → ℝ := fun i j v => form (s i j) (ν i j) v v
  let err : ι → ι → ℝ := fun i j => 1 / 100 * ‖η i j‖ ^ 2 + 158 * ‖e i j‖ ^ 2
  have q1 : ∀ i j i' j', |Q i j (r i' + d j')| ≤ err i' j' + if (i', j') = (i, j) then 5 / 4 * ‖η i j‖ ^ 2 else 0 := by
    intro i j i' j'
    have a := form_near (hs i j) (hν i j) (hw i' j')
    have b : |form (s i j) (ν i j) (η i' j') (η i' j')| ≤ if (i', j') = (i, j) then 5 / 4 * ‖η i j‖ ^ 2 else 0 := by
      split_ifs with h
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        refine (abs_form_le (hs _ _) (hν _ _) _ _).trans (le_of_eq (by ring))
      · rw [form_self, h2 i j i' j' h, sub_self, abs_zero]
    have c := abs_sub_abs_le_abs_sub (form (s i j) (ν i j) (r i' + d j') (r i' + d j'))
      (form (s i j) (ν i j) (η i' j') (η i' j'))
    change |form (s i j) (ν i j) (r i' + d j') (r i' + d j')| ≤ (1 / 100 * ‖η i' j'‖ ^ 2 + 158 * ‖e i' j'‖ ^ 2) + _
    linarith
  have A1 : ∀ i j, ∑ j', Q i j (r i + d j') = n * Q i j (r i) + ∑ j', Q i j (d j') := by
    intro i j
    have : ∀ j', Q i j (r i + d j') = Q i j (r i) + 2 * form (s i j) (ν i j) (r i) (d j') + Q i j (d j') := by
      intro j'; simp only [Q]; rw [form_add_left, form_add_right, form_add_right, form_comm _ _ (d j') (r i)]; ring
    simp only [this, sum_add_distrib, cs]
    rw [← mul_sum, ← form_sum_right, hd0]; simp [form]
  have A2 : ∀ i j, ∑ i', Q i j (r i' + d j)
      = ∑ i', Q i j (r i') + 2 * (n * form (s i j) (ν i j) m (d j)) + n * Q i j (d j) := by
    intro i j
    have : ∀ i', Q i j (r i' + d j) = Q i j (r i') + 2 * form (s i j) (ν i j) (r i') (d j) + Q i j (d j) := by
      intro i'; simp only [Q]; rw [form_add_left, form_add_right, form_add_right, form_comm _ _ (d j) (r i')]; ring
    simp only [this, sum_add_distrib, cs]
    rw [← mul_sum, ← form_sum_left, hm', form_smul_left]
  have A3 : ∀ i j, ∑ i', ∑ j', Q i j (r i' + d j') = n * ∑ i', Q i j (r i') + n * ∑ j', Q i j (d j') := by
    intro i j
    have : ∀ i', ∑ j', Q i j (r i' + d j') = n * Q i j (r i') + ∑ j', Q i j (d j') := by
      intro i'
      have t : ∀ j', Q i j (r i' + d j') = Q i j (r i') + 2 * form (s i j) (ν i j) (r i') (d j') + Q i j (d j') := by
        intro j'; simp only [Q]; rw [form_add_left, form_add_right, form_add_right, form_comm _ _ (d j') (r i')]; ring
      simp only [t, sum_add_distrib, cs]
      rw [← mul_sum, ← form_sum_right, hd0]; simp [form]
    simp only [this, sum_add_distrib, cs, ← mul_sum]
  have q2 : ∀ i j, n * (Q i j (r i) + Q i j (d j)) ≤ (∑ j', err i j' + ∑ i', err i' j + n⁻¹ * ∑ i', ∑ j', err i' j')
      + 5 / 2 * (n * (‖m‖ * ‖d j‖)) + 15 / 4 * ‖η i j‖ ^ 2 := by
    intro i j
    have b1 : ∑ j', Q i j (r i + d j') ≤ ∑ j', err i j' + 5 / 4 * ‖η i j‖ ^ 2 := by
      refine (sum_le_sum fun j' _ => (le_abs_self _).trans (q1 i j i j')).trans (le_of_eq ?_)
      rw [sum_add_distrib]; congr 1
      rw [sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have b2 : ∑ i', Q i j (r i' + d j) ≤ ∑ i', err i' j + 5 / 4 * ‖η i j‖ ^ 2 := by
      refine (sum_le_sum fun i' _ => (le_abs_self _).trans (q1 i j i' j)).trans (le_of_eq ?_)
      rw [sum_add_distrib]; congr 1
      rw [sum_eq_single i]
      · simp
      · intro b _ hb; simp [hb]
      · simp
    have b3 : -(∑ i', ∑ j', Q i j (r i' + d j')) ≤ ∑ i', ∑ j', err i' j' + 5 / 4 * ‖η i j‖ ^ 2 := by
      rw [← sum_neg_distrib]; simp only [← sum_neg_distrib]
      refine (sum_le_sum fun i' _ => sum_le_sum fun j' _ => (neg_le_abs _).trans (q1 i j i' j')).trans (le_of_eq ?_)
      simp only [sum_add_distrib]; congr 1
      rw [sum_eq_single i, sum_eq_single j]
      · simp
      · intro b _ hb; simp [hb]
      · simp
      · intro b _ hb; exact sum_eq_zero fun j' _ => by simp [hb]
      · simp
    have b4 := (abs_le.mp (abs_form_le (hs i j) (hν i j) m (d j))).1
    have b5 : n * (Q i j (r i) + Q i j (d j)) = ∑ j', Q i j (r i + d j') + ∑ i', Q i j (r i' + d j)
        + n⁻¹ * -(∑ i', ∑ j', Q i j (r i' + d j')) - 2 * (n * form (s i j) (ν i j) m (d j)) := by
      rw [A1, A2, A3]; field_simp; ring
    have b6 : n⁻¹ * -(∑ i', ∑ j', Q i j (r i' + d j')) ≤ n⁻¹ * ∑ i', ∑ j', err i' j' + 5 / 4 * ‖η i j‖ ^ 2 := by
      have i1 : n⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have := mul_le_mul_of_nonneg_left b3 (inv_nonneg.mpr n0.le)
      nlinarith [sq_nonneg ‖η i j‖]
    have b7 : -(2 * (n * form (s i j) (ν i j) m (d j))) ≤ 5 / 2 * (n * (‖m‖ * ‖d j‖)) := by nlinarith
    linarith
  -- the norm at one place
  have q3 : ∀ i j, ‖η i j‖ ^ 2 ≤ 12 / 5 * (1 / 4 * ‖r i‖ ^ 2 + 1 / 4 * ‖d j‖ ^ 2 + (Q i j (r i) + Q i j (d j)))
      + 6 * ‖e i j‖ ^ 2 := by
    intro i j
    have a : ‖η i j‖ ≤ ‖s i j (r i)‖ + ‖s i j (d j)‖ + ‖e i j‖ := by
      have b := h1 i j (η i j)
      rw [real_inner_self_eq_norm_sq] at b
      have c : ‖s i j (η i j)‖ ≤ ‖s i j (r i)‖ + ‖s i j (d j)‖ + ‖e i j‖ := by
        conv_lhs => rw [hw i j, map_add, map_add]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (hs _ _ _))
      rcases (norm_nonneg (η i j)).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      · refine le_trans ?_ c
        exact le_of_mul_le_mul_right (by rw [← sq]; exact b) h0
    have q : ∀ v, ‖s i j v‖ ^ 2 ≤ Q i j v + 1 / 4 * ‖v‖ ^ 2 := by
      intro v; simp only [Q]; rw [form_self]
      nlinarith [hν i j v, norm_nonneg (ν i j v)]
    have q5 := q (r i); have q6 := q (d j)
    have a2 : ‖η i j‖ ^ 2 ≤ (‖s i j (r i)‖ + ‖s i j (d j)‖ + ‖e i j‖) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖s i j (r i)‖ - ‖s i j (d j)‖), sq_nonneg (‖s i j (r i)‖ + ‖s i j (d j)‖ - 5 * ‖e i j‖)]
  -- sums over all places
  have z1 : ∑ i, ∑ j, err i j = 1 / 100 * S + 158 * E := by
    simp only [err, sum_add_distrib, ← mul_sum]; rfl
  have z2 : ∑ i, ∑ j, (∑ j', err i j' + ∑ i', err i' j + n⁻¹ * ∑ i', ∑ j', err i' j') = 3 * n * (1 / 100 * S + 158 * E) := by
    have c : ∑ j, ∑ i', err i' j = ∑ i, ∑ j, err i j := sum_comm
    simp only [sum_add_distrib, cs, c, ← mul_sum, z1]; field_simp; ring
  have z3 : ∑ i : ι, ∑ j, 5 / 2 * (n * (‖m‖ * ‖d j‖)) ≤ n * (125 / 4 * (1 / n * S + E) + 1 / 20 * S) := by
    have a : ∀ j, 5 / 2 * (n * (‖m‖ * ‖d j‖)) ≤ n * (125 / 4 * ‖m‖ ^ 2 + 1 / 20 * ‖d j‖ ^ 2) := fun j => by
      have : 5 / 2 * (‖m‖ * ‖d j‖) ≤ 125 / 4 * ‖m‖ ^ 2 + 1 / 20 * ‖d j‖ ^ 2 := by
        nlinarith [sq_nonneg (25 * ‖m‖ - ‖d j‖)]
      nlinarith
    have b : n * ∑ j, ‖d j‖ ^ 2 ≤ S := by
      have : 0 ≤ n * ∑ i, ‖r i‖ ^ 2 := by positivity
      linarith
    calc ∑ i : ι, ∑ j, 5 / 2 * (n * (‖m‖ * ‖d j‖)) ≤ ∑ _i : ι, ∑ j, n * (125 / 4 * ‖m‖ ^ 2 + 1 / 20 * ‖d j‖ ^ 2) :=
          sum_le_sum (fun (_ : ι) _ => sum_le_sum (fun j _ => a j))
      _ = n * (125 / 4 * (n ^ 2 * ‖m‖ ^ 2) + 1 / 20 * (n * ∑ j, ‖d j‖ ^ 2)) := by
          simp only [cs, ← mul_sum, sum_add_distrib]; ring
      _ ≤ _ := by gcongr
  have z4 : n * ∑ i, ∑ j, (Q i j (r i) + Q i j (d j))
      ≤ n * (3 * (1 / 100 * S + 158 * E) + (125 / 4 * (1 / n * S + E) + 1 / 20 * S)) + 15 / 4 * S := by
    have b : ∑ i, ∑ j, ((∑ j', err i j' + ∑ i', err i' j + n⁻¹ * ∑ i', ∑ j', err i' j')
        + 5 / 2 * (n * (‖m‖ * ‖d j‖)) + 15 / 4 * ‖η i j‖ ^ 2)
        = 3 * n * (1 / 100 * S + 158 * E) + ∑ i : ι, ∑ j, 5 / 2 * (n * (‖m‖ * ‖d j‖)) + 15 / 4 * S := by
      rw [← z2, hS]; simp only [sum_add_distrib, ← mul_sum]
    have a' := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => q2 i j
    rw [b] at a'
    have c : ∑ i, ∑ j, n * (Q i j (r i) + Q i j (d j)) = n * ∑ i, ∑ j, (Q i j (r i) + Q i j (d j)) := by
      simp only [← mul_sum]
    rw [c] at a'
    linarith
  have z5 : ∑ i, ∑ j, (Q i j (r i) + Q i j (d j)) ≤ 3 * (1 / 100 * S + 158 * E) + (125 / 4 * (1 / 1000 * S + E) + 1 / 20 * S)
      + 15 / 4000 * S := by
    have i1 : 1 / n ≤ 1 / 1000 := one_div_le_one_div_of_le (by norm_num) hn'
    have a : n * ∑ i, ∑ j, (Q i j (r i) + Q i j (d j))
        ≤ n * (3 * (1 / 100 * S + 158 * E) + (125 / 4 * (1 / n * S + E) + 1 / 20 * S) + 15 / 4 * (1 / n * S)) := by
      refine z4.trans (le_of_eq ?_); field_simp
    have b := le_of_mul_le_mul_left a n0
    have c : 1 / n * S ≤ 1 / 1000 * S := by gcongr
    linarith
  have z6 : S ≤ 12 / 5 * (1 / 4 * S + ∑ i, ∑ j, (Q i j (r i) + Q i j (d j))) + 6 * E := by
    have a := sum_le_sum fun i (_ : i ∈ univ) => sum_le_sum fun j (_ : j ∈ univ) => q3 i j
    have b : ∑ i, ∑ j, (12 / 5 * (1 / 4 * ‖r i‖ ^ 2 + 1 / 4 * ‖d j‖ ^ 2 + (Q i j (r i) + Q i j (d j))) + 6 * ‖e i j‖ ^ 2)
        = 12 / 5 * (1 / 4 * (n * ∑ i, ‖r i‖ ^ 2 + n * ∑ j, ‖d j‖ ^ 2) + ∑ i, ∑ j, (Q i j (r i) + Q i j (d j))) + 6 * E := by
      simp only [sum_add_distrib, ← mul_sum, cs]; rw [hE]; ring
    rw [b] at a
    linarith
  linarith
end Main

end PairOrder.Nodal
