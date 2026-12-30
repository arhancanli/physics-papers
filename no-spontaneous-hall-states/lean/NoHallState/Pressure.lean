/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Glue
import NoHallState.PartHole
import Mathlib.Data.Real.StarOrdered

/-!
# A source for a current is weaker than a source for a spin (finite systems)

`HRf T W = ∑ T_xy c*_x c_y + ½ ∑ W_xy (n_x - 1)(n_y - 1)`, `HAf T W = ∑ T_xy c*_x c_y + ½ ∑ W_xy n_x n_y` (site energies are in the diagonal of `T`).
* `glueR` (repulsion, `W ≥ 0`): `Z(H + l (J - Tr m))² ≤ Z(H + l S) Z(H - l S)`, `J = ∑ m_xy c*_x c_y`, `S = ∑ m_xy c*_x σ³ c_y`, `m` within the sublattices;
* `glueA` (attraction, `-W ≥ 0`): the same for a current, `mᵀ = -m`, between any sites;
* `turnR`: with an interaction on the sites only, the exchange of particles and holes of the down electrons turns a current between the
  sublattices into a spin current, and the interaction still commutes with the rotations.
-/

open Matrix Finset
open NormedSpace (exp)
open scoped ComplexConjugate Kronecker

namespace NoHallState

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The number operator of one species. -/
def nn (x : Λ) : Matrix (Finset Λ) (Finset Λ) ℂ := fc x * fa x

/-- The number of electrons at `x`. -/
def num (x : Λ) : Matrix (Conf Λ) (Conf Λ) ℂ := bil x x 1

/-- `½ ∑ W_xy A_x A_y`. -/
noncomputable def quad {κ : Type} [Fintype κ] (W : Λ → Λ → ℝ) (A : Λ → Matrix κ κ ℂ) : Matrix κ κ ℂ :=
  (1 / 2 : ℂ) • ∑ x, ∑ y, (W x y : ℂ) • (A x * A y)

/-- Repulsion at half filling in a finite set of sites. -/
noncomputable def HRf (T : Matrix Λ Λ ℂ) (W : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := Q (T ⊗ₖ (1 : Matrix Spin Spin ℂ)) + quad W fun x => num x - 1

/-- Attraction in a finite set of sites. -/
noncomputable def HAf (T : Matrix Λ Λ ℂ) (W : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := Q (T ⊗ₖ (1 : Matrix Spin Spin ℂ)) + quad W num

theorem num_eq (x : Λ) : num x = nn x ⊗ₖ 1 + 1 ⊗ₖ nn x := by rw [num, one_spin, bil_up_dn, one_smul, one_smul]; rfl

theorem nn_real (x : Λ) : (nn x).map conj = nn x := by rw [nn, Matrix.map_mul, fc_real, fa_real]

theorem nn_sq (x : Λ) : nn x * nn x = nn x := by
  have h := fa_fc x x; rw [if_pos rfl] at h
  have h1 : fa x * fc x = 1 - fc x * fa x := eq_sub_of_add_eq h
  have h2 : fc x * fc x = 0 := sq_zero_of_anti (fc_fc x x)
  rw [nn, show fc x * fa x * (fc x * fa x) = fc x * (fa x * fc x) * fa x by simp only [Matrix.mul_assoc], h1, Matrix.mul_sub,
    Matrix.sub_mul, Matrix.mul_one, ← Matrix.mul_assoc (fc x) (fc x), h2]
  simp

theorem num_herm (x : Λ) : (num x).IsHermitian := by
  rw [num, ← Q_single]
  refine Q_herm (kron_herm ?_ conjTranspose_one)
  rw [IsHermitian, conjTranspose_single]; simp

/-- **The numbers of electrons commute with the rotations.** -/
theorem num_rot (x : Λ) (ψ : Λ → ℝ) : Commute (num x) (rot ψ) := by
  have h : num x * rot ψ - rot ψ * num x = 0 := by
    rw [num, ← Q_single, rot, Q_comm, kron_diag, diag_kron, Matrix.mul_one, Matrix.one_mul]
    have : (of fun u v : Λ => single x x (1 : ℂ) u v * (ψ v : ℂ)) ⊗ₖ σ2 - (of fun u v : Λ => (ψ u : ℂ) * single x x (1 : ℂ) u v) ⊗ₖ σ2 = 0 := by
      ext ⟨u, a⟩ ⟨v, b⟩
      simp only [Matrix.sub_apply, kroneckerMap_apply, of_apply, Matrix.zero_apply]
      by_cases h : x = u ∧ x = v
      · obtain ⟨rfl, rfl⟩ := h; ring
      · rw [single_apply_of_ne _ _ _ _ _ h]; ring
    rw [this]; simp [Q, dG]
  exact sub_eq_zero.1 h

theorem quad_comm {κ : Type} [Fintype κ] [DecidableEq κ] (W : Λ → Λ → ℝ) (A : Λ → Matrix κ κ ℂ) (R : Matrix κ κ ℂ) (h : ∀ x, Commute (A x) R) :
    Commute (quad W A) R := by
  refine Commute.smul_left (Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => Commute.smul_left ?_ _) _
  exact (h x).mul_left (h y)

theorem quad_herm {κ : Type} [Fintype κ] {W : Λ → Λ → ℝ} (hW : ∀ x y, W x y = W y x) {A : Λ → Matrix κ κ ℂ} (h : ∀ x, (A x).IsHermitian) :
    (quad W A).IsHermitian := by
  rw [IsHermitian, quad, conjTranspose_smul]
  congr 1
  · simp
  · simp only [conjTranspose_sum, conjTranspose_smul, conjTranspose_mul, (h _).eq, Complex.star_def, Complex.conj_ofReal]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hW]

theorem quad_real {W : Λ → Λ → ℝ} : (quad W nn : Matrix (Finset Λ) (Finset Λ) ℂ).map conj = quad W nn := by
  have h : ∀ x y : Λ, (nn x * nn y).map conj = nn x * nn y := fun x y => by rw [Matrix.map_mul, nn_real, nn_real]
  ext i j
  simp only [quad, map_apply, Matrix.smul_apply, Matrix.sum_apply, map_sum, smul_eq_mul, map_mul, Complex.conj_ofReal]
  congr 1
  · rw [map_div₀, map_one, map_ofNat]
  · exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by
      rw [show conj ((nn x * nn y) i j) = (nn x * nn y) i j from congrFun (congrFun (h x y) i) j]

/-- The coupling of the two kinds of electrons. -/
def cpl (W : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ := ∑ x, ∑ y, (W x y : ℂ) • (nn x ⊗ₖ nn y)

/-- `½ ∑ W (a_x ± b_x)(a_y ± b_y) = P ⊗ 1 + 1 ⊗ P ± ∑ W a_x b_y`. -/
theorem quad_split {W : Λ → Λ → ℝ} (hW : ∀ x y, W x y = W y x) (s : ℂ) (hs : s * s = 1) :
    quad W (fun x : Λ => nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + s • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x))
      = quad W nn ⊗ₖ 1 + 1 ⊗ₖ quad W nn + s • cpl W := by
  have e : ∀ x y : Λ, (nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + s • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x))
      * (nn y ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + s • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn y))
      = (nn x * nn y) ⊗ₖ 1 + 1 ⊗ₖ (nn x * nn y) + s • (nn x ⊗ₖ nn y) + s • (nn y ⊗ₖ nn x) := by
    intro x y
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs, one_smul]
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]; abel
  have e1 : quad W nn ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) = (1 / 2 : ℂ) • ∑ x, ∑ y, (W x y : ℂ) • ((nn x * nn y) ⊗ₖ 1) := by
    change kl (quad W nn) = _
    rw [quad, map_smul]; simp only [map_sum, map_smul]; rfl
  have e2 : (1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ quad W nn = (1 / 2 : ℂ) • ∑ x, ∑ y, (W x y : ℂ) • (1 ⊗ₖ (nn x * nn y)) := by
    change kr (quad W nn) = _
    rw [quad, map_smul]; simp only [map_sum, map_smul]; rfl
  have e3 : ∑ x, ∑ y, (W x y : ℂ) • (nn y ⊗ₖ nn x) = cpl W := by
    rw [sum_comm, cpl]; exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [hW]
  rw [e1, e2, quad]
  simp only [e, smul_add, sum_add_distrib]
  simp only [smul_comm _ s, ← smul_sum]
  rw [e3, ← cpl, add_assoc]
  congr 1
  rw [← smul_add, ← add_smul]; norm_num

/-- `X ↦ U X U*`. -/
def cj {κ : Type} [Fintype κ] (U X : Matrix κ κ ℂ) : Matrix κ κ ℂ := U * X * Uᴴ

section Cj
variable {κ : Type} [Fintype κ] [DecidableEq κ] {U : Matrix κ κ ℂ}

omit [DecidableEq κ] in
theorem cj_add (X Y : Matrix κ κ ℂ) : cj U (X + Y) = cj U X + cj U Y := by simp [cj, Matrix.mul_add, Matrix.add_mul]
omit [DecidableEq κ] in
theorem cj_sub (X Y : Matrix κ κ ℂ) : cj U (X - Y) = cj U X - cj U Y := by simp [cj, Matrix.mul_sub, Matrix.sub_mul]
omit [DecidableEq κ] in
theorem cj_smul (r : ℂ) (X : Matrix κ κ ℂ) : cj U (r • X) = r • cj U X := by simp [cj]
omit [DecidableEq κ] in
theorem cj_neg (X : Matrix κ κ ℂ) : cj U (-X) = -cj U X := by simp [cj]
omit [DecidableEq κ] in
theorem cj_sum {ι : Type} (s : Finset ι) (f : ι → Matrix κ κ ℂ) : cj U (∑ i ∈ s, f i) = ∑ i ∈ s, cj U (f i) := by
  simp [cj, Matrix.mul_sum, Matrix.sum_mul]
theorem cj_one (r : U * Uᴴ = 1) : cj U 1 = 1 := by rw [cj, Matrix.mul_one, r]
theorem cj_mul (l : Uᴴ * U = 1) (X Y : Matrix κ κ ℂ) : cj U (X * Y) = cj U X * cj U Y := by
  rw [cj, cj, cj, show U * X * Uᴴ * (U * Y * Uᴴ) = U * X * (Uᴴ * U) * Y * Uᴴ by simp only [Matrix.mul_assoc], l, Matrix.mul_one]
  simp only [Matrix.mul_assoc]
theorem cj_quad (l : Uᴴ * U = 1) (W : Λ → Λ → ℝ) (A : Λ → Matrix κ κ ℂ) : cj U (quad W A) = quad W fun x => cj U (A x) := by
  rw [quad, cj_smul, cj_sum, quad]; simp only [cj_sum, cj_smul, cj_mul l]
end Cj

/-! ### The two exponents for two copies -/

/-- `p ⊗ 1 + 1 ⊗ conj q + β ∑ G_xy n_x ⊗ n_y`. -/
def EE (β : ℝ) (G : Λ → Λ → ℝ) (p q : Matrix (Finset Λ) (Finset Λ) ℂ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  p ⊗ₖ 1 + 1 ⊗ₖ q.map conj + (β : ℂ) • cpl G

theorem EE_schwarz {β : ℝ} (hβ : 0 ≤ β) {G : Λ → Λ → ℝ} (hG : (of G : Matrix Λ Λ ℝ).PosSemidef) (p q : Matrix (Finset Λ) (Finset Λ) ℂ) :
    Zp (EE β G p q) ^ 2 ≤ Zp (EE β G p p) * Zp (EE β G q q) := by
  refine glue_psd (hG.smul hβ) nn nn_real p q (EE β G) fun a b => ?_
  rw [EE, cpl]; congr 1
  simp only [smul_sum, smul_smul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, of_apply, smul_eq_mul, Complex.ofReal_mul]

/-- The exponent of one species. -/
noncomputable def pp (β l : ℝ) (T m : Matrix Λ Λ ℂ) (W : Λ → Λ → ℝ) : Matrix (Finset Λ) (Finset Λ) ℂ := -((β : ℂ) • (D1 T + quad W nn + (l : ℂ) • D1 m))

theorem pp_conj (β l : ℝ) {T m : Matrix Λ Λ ℂ} (hT : T.map conj = T) (W : Λ → Λ → ℝ) :
    (pp β l T m W).map conj = -((β : ℂ) • (D1 T + quad W nn + (l : ℂ) • D1 (m.map conj))) := by
  have h1 := D1_conj T; rw [hT] at h1
  have h2 := D1_conj m
  have h3 := quad_real (Λ := Λ) (W := W)
  ext i j
  have e1 := congrFun (congrFun h1 i) j
  have e2 := congrFun (congrFun h2 i) j
  have e3 := congrFun (congrFun h3 i) j
  simp only [map_apply] at e1 e2 e3
  simp only [pp, map_apply, Matrix.neg_apply, Matrix.smul_apply, Matrix.add_apply, map_neg, map_mul, map_add, smul_eq_mul, Complex.conj_ofReal, e1, e2, e3]

/-! ### Repulsion -/

section Repulsion
variable {η : Λ → ℂ} {V : Matrix (Finset Λ) (Finset Λ) ℂ} (hη : ∀ x, η x * η x = 1) (l : Vᴴ * V = 1) (r : V * Vᴴ = 1)
  (hV : ∀ x y, V * (fc x * fa y) * Vᴴ = (η x * η y) • (fa x * fc y))

/-- The unitary for the down electrons. -/
def ups (V : Matrix (Finset Λ) (Finset Λ) ℂ) : Matrix (Conf Λ) (Conf Λ) ℂ := (1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ V

theorem ups_unitary {V : Matrix (Finset Λ) (Finset Λ) ℂ} (l : Vᴴ * V = 1) (r : V * Vᴴ = 1) : (ups V)ᴴ * ups V = 1 ∧ ups V * (ups V)ᴴ = 1 :=
  lift_unitary l r

theorem cj_ups (A B : Matrix (Finset Λ) (Finset Λ) ℂ) : cj (ups V) (A ⊗ₖ B) = A ⊗ₖ (V * B * Vᴴ) := by
  rw [cj, ups, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

include hη hV l r in
theorem cj_num (x : Λ) : cj (ups V) (num x - 1) = nn x ⊗ₖ 1 + (-1 : ℂ) • (1 ⊗ₖ nn x) := by
  have h1 : V * nn x * Vᴴ = 1 - nn x := by
    have := fa_fc x x; rw [if_pos rfl] at this
    rw [nn, hV, hη, one_smul, eq_sub_of_add_eq this]
  rw [cj_sub, cj_one (ups_unitary l r).2, num_eq, cj_add, cj_ups, cj_ups, Matrix.mul_one, r, h1]
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, ← one_kronecker_one (α := ℂ)]; ring

variable {T : Matrix Λ Λ ℂ} (hTs : Tᵀ = T) (hTo : ∀ x y, T x y ≠ 0 → η x * η y = -1) {W : Λ → Λ → ℝ} (hW : ∀ x y, W x y = W y x)

include hη l r hV hTs hTo in
/-- The repulsive model in the new variables. -/
theorem cj_HRf : cj (ups V) (HRf T W) = Q (T ⊗ₖ (1 : Matrix Spin Spin ℂ))
    + quad W (fun x : Λ => nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + (-1 : ℂ) • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x)) := by
  have e1 : cj (ups V) (Q (T ⊗ₖ (1 : Matrix Spin Spin ℂ))) = Q (T ⊗ₖ (1 : Matrix Spin Spin ℂ)) := by
    rw [Q_one, cj_add, cj_ups, cj_ups, Matrix.mul_one, r, ph_odd hη hV T hTo, hTs]
  have e2 := congrArg (quad W) (funext fun x => cj_num hη l r hV x)
  rw [HRf, cj_add, cj_quad (ups_unitary l r).1, e1]
  exact congrArg (fun X => Q (T ⊗ₖ (1 : Matrix Spin Spin ℂ)) + X) e2

variable {m : Matrix Λ Λ ℂ} (hm : m.IsHermitian) (hme : ∀ x y, m x y ≠ 0 → η x * η y = 1) (hT : T.map conj = T)
  (hG : (of W : Matrix Λ Λ ℝ).PosSemidef)

theorem herm_conj {m : Matrix Λ Λ ℂ} (hm : m.IsHermitian) : m.map conj = mᵀ := by
  ext i j; have := congrFun (congrFun hm.eq j) i
  rw [conjTranspose_apply] at this; rw [map_apply, transpose_apply, ← this]; simp

set_option maxHeartbeats 2000000 in
include hη l r hV hTs hTo hW hm hme hT hG in
/-- **Repulsion: a source for the charge within a sublattice is weaker than a source for the spin.** -/
theorem glueR {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    Zp (-((β : ℂ) • (HRf T W + (a : ℂ) • (Q (m ⊗ₖ 1) - trace m • 1)))) ^ 2
      ≤ Zp (-((β : ℂ) • (HRf T W + (a : ℂ) • Q (m ⊗ₖ σ3)))) * Zp (-((β : ℂ) • (HRf T W + ((-a : ℝ) : ℂ) • Q (m ⊗ₖ σ3)))) := by
  have hU := ups_unitary l r
  have hTh : T.IsHermitian := by
    ext i j
    have h1 : T j i = T i j := congrFun (congrFun hTs i) j
    have h2 : conj (T i j) = T i j := congrFun (congrFun hT i) j
    rw [conjTranspose_apply, h1]; exact h2
  set τ : ℝ := (trace m).re with hτ
  have htr : trace m = (τ : ℂ) := by
    rw [hτ]; refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [← Complex.star_def, ← trace_conjTranspose, hm.eq]
  -- the three exponentials
  have s1 : cj (ups V) (HRf T W) = D1 T ⊗ₖ 1 + 1 ⊗ₖ D1 T + quad W nn ⊗ₖ 1 + 1 ⊗ₖ quad W nn - cpl W := by
    rw [cj_HRf hη l r hV hTs hTo, quad_split hW _ (by norm_num), Q_one, neg_one_smul]; abel
  have s2 : cj (ups V) (Q (m ⊗ₖ 1)) = D1 m ⊗ₖ 1 + 1 ⊗ₖ ((τ : ℂ) • 1 - D1 mᵀ) := by
    rw [Q_one, cj_add, cj_ups, cj_ups, Matrix.mul_one, r, ph_even hη hV m hme, htr]
  have s3 : cj (ups V) (Q (m ⊗ₖ σ3)) = D1 m ⊗ₖ 1 - 1 ⊗ₖ ((τ : ℂ) • 1 - D1 mᵀ) := by
    rw [Q_σ3, cj_sub, cj_ups, cj_ups, Matrix.mul_one, r, ph_even hη hV m hme, htr]
  have c1 : EE β W (pp β a T m W) (pp β (-a) T m W)
      = cj (ups V) (-((β : ℂ) • (HRf T W + (a : ℂ) • (Q (m ⊗ₖ 1) - trace m • 1)))) := by
    rw [cj_neg, cj_smul, cj_add, cj_smul, cj_sub, cj_smul, cj_one hU.2, s1, s2, htr, EE, pp_conj β _ hT, herm_conj hm, pp]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, ← one_kronecker_one (α := ℂ)]
    push_cast; ring
  have c2 : ∀ b : ℝ, EE β W (pp β b T m W) (pp β b T m W)
      = cj (ups V) (-((β : ℂ) • (HRf T W + (b : ℂ) • Q (m ⊗ₖ σ3))) + ((-(β * b * τ) : ℝ) : ℂ) • 1) := by
    intro b
    rw [cj_add, cj_smul _ (1 : Matrix (Conf Λ) (Conf Λ) ℂ), cj_one hU.2, cj_neg, cj_smul, cj_add, cj_smul, s1, s3, EE, pp_conj β _ hT, herm_conj hm, pp]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul, ← one_kronecker_one (α := ℂ)]
    push_cast; ring
  have hs := EE_schwarz hβ hG (pp β a T m W) (pp β (-a) T m W)
  have hh : ∀ b : ℝ, (-((β : ℂ) • (HRf T W + (b : ℂ) • Q (m ⊗ₖ σ3)))).IsHermitian := by
    intro b
    refine IsHermitian.neg (IsHermitian.smul (IsHermitian.add (IsHermitian.add (Q_herm (kron_herm hTh conjTranspose_one)) ?_)
      (IsHermitian.smul (Q_herm (kron_herm hm σ3h)) (Complex.conj_ofReal b))) (Complex.conj_ofReal β))
    exact quad_herm hW fun x => (num_herm x).sub isHermitian_one
  rw [c1, c2, c2, cj, cj, cj, Zp_conj hU.1 hU.2, Zp_conj hU.1 hU.2, Zp_conj hU.1 hU.2, Zp_add_const (hh _), Zp_add_const (hh _)] at hs
  refine hs.trans (le_of_eq ?_)
  have e : Real.exp (-(β * a * τ)) * Real.exp (-(β * -a * τ)) = 1 := by rw [← Real.exp_add]; simp
  calc _ = (Real.exp (-(β * a * τ)) * Real.exp (-(β * -a * τ))) * (Zp (-((β : ℂ) • (HRf T W + (a : ℂ) • Q (m ⊗ₖ σ3))))
        * Zp (-((β : ℂ) • (HRf T W + ((-a : ℝ) : ℂ) • Q (m ⊗ₖ σ3))))) := by ring
    _ = _ := by rw [e, one_mul]

include hη l r hV hTs hTo in
/-- **With an interaction on the sites only, a current between the sublattices becomes a spin current**; the interaction becomes `quad W Δ`. -/
theorem turnR {β : ℝ} (a : ℝ) {m : Matrix Λ Λ ℂ} (hmo : ∀ x y, m x y ≠ 0 → η x * η y = -1) (hmt : mᵀ = -m) :
    Zp (-((β : ℂ) • (HRf T W + (a : ℂ) • Q (m ⊗ₖ 1)))) = Zp (-((β : ℂ) • (Q (T ⊗ₖ 1)
      + quad W (fun x : Λ => nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + (-1 : ℂ) • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x))
      + (a : ℂ) • Q (m ⊗ₖ σ3)))) := by
  have hU := ups_unitary l r
  rw [← Zp_conj hU.1 hU.2 (-((β : ℂ) • (HRf T W + (a : ℂ) • Q (m ⊗ₖ 1))))]
  change Zp (cj (ups V) _) = _
  rw [cj_neg, cj_smul, cj_add, cj_HRf hη l r hV hTs hTo, cj_smul, Q_one m, cj_add, cj_ups, cj_ups, Matrix.mul_one, r, ph_odd hη hV m hmo, hmt, Q_σ3,
    show D1 (-m) = -D1 m by rw [← neg_one_smul ℂ m, D1_smul, neg_one_smul]]
  congr 5
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, kroneckerMap_apply]; ring

end Repulsion

/-- The square of `n↑ - n↓` is a function of `n↑ + n↓`. -/
theorem diff_sq (x : Λ) : (nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + (-1 : ℂ) • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x))
    * (nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + (-1 : ℂ) • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x)) = 2 * num x - num x * num x := by
  have h1 : (nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ)) * (nn x ⊗ₖ 1) = nn x ⊗ₖ 1 := by rw [← mul_kronecker_mul, nn_sq, Matrix.mul_one]
  have h2 : ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x) * (1 ⊗ₖ nn x) = 1 ⊗ₖ nn x := by rw [← mul_kronecker_mul, nn_sq, Matrix.mul_one]
  have h3 : ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x) * (nn x ⊗ₖ 1) = (nn x ⊗ₖ 1) * (1 ⊗ₖ nn x) := by
    simp only [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [num_eq]
  generalize nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) = A at *
  generalize (1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x = B at *
  rw [neg_one_smul]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.mul_neg, Matrix.neg_mul, h1, h2, h3, two_mul, neg_neg]
  abel

/-- The interaction on the sites still commutes with the rotations after the exchange of particles and holes. -/
theorem diff_rot {W : Λ → Λ → ℝ} (hW : ∀ x y, x ≠ y → W x y = 0) (ψ : Λ → ℝ) :
    Commute (quad W fun x : Λ => nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + (-1 : ℂ) • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x)) (rot ψ) := by
  refine Commute.smul_left (Commute.sum_left _ _ _ fun x _ => Commute.sum_left _ _ _ fun y _ => ?_) _
  by_cases h : x = y
  · subst h
    rw [diff_sq]
    refine Commute.smul_left (((Commute.ofNat_left 2 _).mul_left (num_rot x ψ)).sub_left ((num_rot x ψ).mul_left (num_rot x ψ))) _
  · rw [hW x y h, Complex.ofReal_zero, zero_smul]; exact Commute.zero_left _

/-! ### Attraction -/

set_option maxHeartbeats 2000000 in
/-- **Attraction: a source for a current is weaker than a source for a spin current.** -/
theorem glueA {T m : Matrix Λ Λ ℂ} {W : Λ → Λ → ℝ} (hT : T.map conj = T) (hW : ∀ x y, W x y = W y x)
    (hG : (of fun x y => -W x y : Matrix Λ Λ ℝ).PosSemidef) (hm : m.map conj = -m) {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) :
    Zp (-((β : ℂ) • (HAf T W + (a : ℂ) • Q (m ⊗ₖ 1)))) ^ 2
      ≤ Zp (-((β : ℂ) • (HAf T W + (a : ℂ) • Q (m ⊗ₖ σ3)))) * Zp (-((β : ℂ) • (HAf T W + ((-a : ℝ) : ℂ) • Q (m ⊗ₖ σ3)))) := by
  have hn : (num : Λ → _) = fun x : Λ => nn x ⊗ₖ (1 : Matrix (Finset Λ) (Finset Λ) ℂ) + (1 : ℂ) • ((1 : Matrix (Finset Λ) (Finset Λ) ℂ) ⊗ₖ nn x) := by
    funext x; rw [num_eq, one_smul]
  have s1 : HAf T W = D1 T ⊗ₖ 1 + 1 ⊗ₖ D1 T + quad W nn ⊗ₖ 1 + 1 ⊗ₖ quad W nn + cpl W := by
    rw [HAf, hn, quad_split hW _ (by norm_num), Q_one, one_smul]; abel
  have hc : (cpl fun x y : Λ => -W x y) = -cpl W := by simp [cpl]
  have hd : D1 (-m) = -D1 m := by rw [← neg_one_smul ℂ m, D1_smul, neg_one_smul]
  have c1 : EE β (fun x y => -W x y) (pp β a T m W) (pp β (-a) T m W) = -((β : ℂ) • (HAf T W + (a : ℂ) • Q (m ⊗ₖ 1))) := by
    rw [s1, Q_one m, EE, pp_conj β _ hT, hm, pp, hc, hd]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    push_cast; ring
  have c2 : ∀ b : ℝ, EE β (fun x y => -W x y) (pp β b T m W) (pp β b T m W) = -((β : ℂ) • (HAf T W + (b : ℂ) • Q (m ⊗ₖ σ3))) := by
    intro b
    rw [s1, Q_σ3 m, EE, pp_conj β _ hT, hm, pp, hc, hd]
    ext ⟨i, j⟩ ⟨i', j'⟩
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, kroneckerMap_apply, smul_eq_mul]
    push_cast; ring
  have hs := EE_schwarz hβ hG (pp β a T m W) (pp β (-a) T m W)
  rwa [c1, c2, c2] at hs

end NoHallState
