import GDMax
import GDSquare
import GDFock

/-!
# Gaussian domination from mirror forms

`G b b' = ⟨T K_b K_b'⟩`, `c b = (1/2)|w_b|²`, `d b = ⟨D_b⟩`.  A mirror form for a pair of planes is a real space with a
positive semidefinite inner product and vectors `a`, `α b` (`K_b` inserted in the left half), `α2 b b'` (`K_b K_b'`
inserted in the left half), `δ b` (`D_b` inserted in the left half) and antisymmetric operators `K b` for the crossing
bonds, such that `G` and `d` have the form of Section 4.5 of the paper.  If every bond crosses a pair of planes which has a
mirror form, then `∑ h_b h_b' G b b' ≤ ∑ h_b² (c b - d b) ≤ ∑ h_b² c b`.
-/

open Finset

noncomputable section

namespace GD

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The bilinear form of the two-point function. -/
def gf (G : B → B → ℝ) (x y : B → ℝ) : ℝ := ∑ b, ∑ b', x b * y b' * G b b'

/-- `q(h) = ⟨T K_h²⟩ - ∑ h_b² (c_b - d_b)`. -/
def qf (G : B → B → ℝ) (c d : B → ℝ) (h : B → ℝ) : ℝ := gf G h h - ∑ b, h b ^ 2 * (c b - d b)

/-- The form of the two-point function relative to one pair of planes (Section 4.5 of the paper). -/
structure MirrorForm (B : Type*) [Fintype B] [DecidableEq B] (Z : ℝ) (G : B → B → ℝ) (c d : B → ℝ) where
  R : Reflection B
  E : Type
  [grp : AddCommGroup E]
  [mod : Module ℝ E]
  ip : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  symm : ∀ x y, ip x y = ip y x
  nonneg : ∀ x, 0 ≤ ip x x
  K : B → E →ₗ[ℝ] E
  antisymm : ∀ b, R.side b = 0 → ∀ x y, ip (K b x) y = - ip x (K b y)
  a : E
  α : B → E
  α2 : B → B → E
  δ : B → E
  /-- the constant `c` before division by the norm of `a` (so that `Z` may be a free normalisation) -/
  c' : B → ℝ
  Zc : ∀ b, Z * c b = c' b * ip a a
  c_θ : ∀ b, c (R.θ b) = c b
  G_ll : ∀ b b', R.side b = -1 → R.side b' = -1 → Z * G b b' = ip (α2 b b') a
  G_rr : ∀ b b', R.side b = -1 → R.side b' = -1 →
    Z * G (R.θ b) (R.θ b') = R.s b * R.s b' * ip a (α2 b b')
  G_lr : ∀ b b', R.side b = -1 → R.side b' = -1 → Z * G b (R.θ b') = R.s b' * ip (α b) (α b')
  G_l0 : ∀ b b', R.side b = -1 → R.side b' = 0 → Z * G b b' = ip (α b) (K b' a)
  G_r0 : ∀ b b', R.side b = -1 → R.side b' = 0 → Z * G (R.θ b) b' = R.s b * ip a (K b' (α b))
  G_00 : ∀ b b', R.side b = 0 → R.side b' = 0 →
    Z * (G b b' - if b = b' then c b - d b else 0) = ip a (K b (K b' a))
  d_l : ∀ b, R.side b = -1 → Z * d b = ip (δ b) a
  d_r : ∀ b, R.side b = -1 → Z * d (R.θ b) = ip a (δ b)
  d_nonneg : ∀ b, R.side b = 0 → 0 ≤ d b

attribute [instance] MirrorForm.grp MirrorForm.mod

omit [DecidableEq B] in
theorem gf_split (G : B → B → ℝ) (hG : ∀ b b', G b b' = G b' b) (x y z : B → ℝ) :
    gf G (x + y + z) (x + y + z)
      = gf G x x + gf G y y + gf G z z + 2 * gf G x y + 2 * gf G x z + 2 * gf G y z := by
  have hc : ∀ x y : B → ℝ, gf G x y = gf G y x := by
    intro x y
    unfold gf
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by rw [hG b' b]; ring
  have hal : ∀ x y z : B → ℝ, gf G (x + y) z = gf G x z + gf G y z := by
    intro x y z; simp [gf, add_mul, sum_add_distrib]
  have har : ∀ x y z : B → ℝ, gf G x (y + z) = gf G x y + gf G x z := by
    intro x y z; rw [hc, hal, hc y, hc z]
  simp only [hal, har]
  rw [hc y x, hc z x, hc z y]; ring

namespace MirrorForm
variable {Z : ℝ} {G : B → B → ℝ} {c d : B → ℝ} (M : MirrorForm B Z G c d)

/-- The left part of `h`. -/
def L (h : B → ℝ) (b : B) : ℝ := if M.R.side b = -1 then h b else 0
/-- The mirror image of the right part of `h`. -/
def Rr (h : B → ℝ) (b : B) : ℝ := if M.R.side b = -1 then M.R.s b * h (M.R.θ b) else 0
/-- The crossing part of `h`. -/
def N (h : B → ℝ) (b : B) : ℝ := if M.R.side b = 0 then h b else 0

/-- Half amplitude with one insertion. -/
def lin (l : B → ℝ) : M.E := ∑ b, l b • M.α b
/-- Half amplitude with two insertions, `D` and the constant included. -/
def quad (l : B → ℝ) : M.E :=
  ∑ b, ∑ b', (l b * l b') • M.α2 b b' - ∑ b, l b ^ 2 • (M.c' b • M.a - M.δ b)
/-- The crossing operator `K_p`. -/
def Kp (h : B → ℝ) : M.E →ₗ[ℝ] M.E := ∑ b, M.N h b • M.K b

/-- The formula for `Z q(h)`, see (4.21) to (4.24). -/
theorem Z_mul_qf (hG : ∀ b b', G b b' = G b' b) (h : B → ℝ) :
    Z * qf G c d h = M.ip (M.quad (M.L h)) M.a + M.ip M.a (M.quad (M.Rr h))
      - M.ip (M.Kp h M.a) (M.Kp h M.a) + 2 * M.ip (M.lin (M.L h)) (M.lin (M.Rr h))
      + 2 * M.ip M.a (M.Kp h (M.lin (M.Rr h))) + 2 * M.ip (M.lin (M.L h)) (M.Kp h M.a) := by
  have reidx : ∀ F : B → ℝ, ∑ b, F (M.R.θ b) = ∑ b, F b := fun F =>
    Equiv.sum_comp (⟨M.R.θ, M.R.θ, M.R.invol, M.R.invol⟩ : B ≃ B) F
  have tri : ∀ x : SignType, x = -1 ∨ x = 0 ∨ x = 1 := by decide
  have n1 : (1 : SignType) ≠ -1 := by decide
  have n2 : (-1 : SignType) ≠ 1 := by decide
  have n3 : (0 : SignType) ≠ -1 := by decide
  have n4 : (0 : SignType) ≠ 1 := by decide
  have n5 : (-1 : SignType) ≠ 0 := by decide
  have n6 : (1 : SignType) ≠ 0 := by decide
  -- right part of `h`
  let r : B → ℝ := fun b => if M.R.side b = 1 then h b else 0
  have rθ : ∀ b, r (M.R.θ b) = M.R.s b * M.Rr h b := by
    intro b
    simp only [r, Rr, M.R.side_θ]
    rcases tri (M.R.side b) with hb | hb | hb
    · simp [hb, ← mul_assoc, M.R.s_sq]
    · simp [hb, n3, n4]
    · simp [hb, n1, n2]
  have hsplit : h = M.L h + r + M.N h := by
    funext b
    simp only [L, N, r, Pi.add_apply]
    rcases tri (M.R.side b) with hb | hb | hb <;> simp [hb, n1, n2, n3, n4, n5, n6]
  have hL : ∀ b, M.L h b ≠ 0 → M.R.side b = -1 := by
    intro b hb; by_contra hc; exact hb (by simp [L, hc])
  have hR : ∀ b, M.Rr h b ≠ 0 → M.R.side b = -1 := by
    intro b hb; by_contra hc; exact hb (by simp [Rr, hc])
  have hN : ∀ b, M.N h b ≠ 0 → M.R.side b = 0 := by
    intro b hb; by_contra hc; exact hb (by simp [N, hc])
  have hsq : h = M.L h + r + M.N h → ∑ b, h b ^ 2 * (c b - d b)
      = ∑ b, M.L h b ^ 2 * (c b - d b) + ∑ b, M.Rr h b ^ 2 * (c b - d (M.R.θ b))
        + ∑ b, M.N h b ^ 2 * (c b - d b) := by
    intro _
    have e1 : ∑ b, M.Rr h b ^ 2 * (c b - d (M.R.θ b)) = ∑ b, r b ^ 2 * (c b - d b) := by
      rw [← reidx fun b => r b ^ 2 * (c b - d b)]
      refine sum_congr rfl fun b _ => ?_
      rw [rθ, M.c_θ, mul_pow, sq (M.R.s b), M.R.s_sq, one_mul]
    rw [e1, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun b _ => ?_
    simp only [L, N, r]
    rcases tri (M.R.side b) with hb | hb | hb <;> simp [hb, n1, n2, n3, n4, n5, n6]
  -- the six blocks
  have LL : Z * gf G (M.L h) (M.L h) - Z * ∑ b, M.L h b ^ 2 * (c b - d b)
      = M.ip (M.quad (M.L h)) M.a := by
    unfold gf quad
    simp only [map_sub, map_sum, map_smul, LinearMap.sub_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul, mul_sum]
    congr 1
    · refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
      by_cases h1 : M.L h b = 0
      · simp [h1]
      by_cases h2 : M.L h b' = 0
      · simp [h2]
      rw [← M.G_ll b b' (hL b h1) (hL b' h2)]; ring
    · refine sum_congr rfl fun b _ => ?_
      by_cases h1 : M.L h b = 0
      · simp [h1]
      rw [← M.d_l b (hL b h1), ← M.Zc]; ring
  have RR : Z * gf G r r - Z * ∑ b, M.Rr h b ^ 2 * (c b - d (M.R.θ b))
      = M.ip M.a (M.quad (M.Rr h)) := by
    have e1 : gf G r r = ∑ b, ∑ b', r (M.R.θ b) * r (M.R.θ b') * G (M.R.θ b) (M.R.θ b') := by
      unfold gf
      rw [← reidx]
      refine sum_congr rfl fun b _ => ?_
      rw [← reidx]
    rw [e1]
    unfold quad
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, mul_sum]
    congr 1
    · refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
      rw [rθ, rθ]
      by_cases h1 : M.Rr h b = 0
      · simp [h1]
      by_cases h2 : M.Rr h b' = 0
      · simp [h2]
      have e2 := M.G_rr b b' (hR b h1) (hR b' h2)
      have e3 := M.R.s_sq b
      have e4 := M.R.s_sq b'
      calc Z * (M.R.s b * M.Rr h b * (M.R.s b' * M.Rr h b') * G (M.R.θ b) (M.R.θ b'))
          = M.R.s b * M.Rr h b * (M.R.s b' * M.Rr h b') * (Z * G (M.R.θ b) (M.R.θ b')) := by ring
        _ = (M.R.s b * M.R.s b) * (M.R.s b' * M.R.s b') * (M.Rr h b * M.Rr h b' * M.ip M.a (M.α2 b b')) := by
            rw [e2]; ring
        _ = _ := by rw [e3, e4]; ring
    · refine sum_congr rfl fun b _ => ?_
      by_cases h1 : M.Rr h b = 0
      · simp [h1]
      rw [← M.d_r b (hR b h1), ← M.Zc]; ring
  have LR : Z * gf G (M.L h) r = M.ip (M.lin (M.L h)) (M.lin (M.Rr h)) := by
    have e1 : gf G (M.L h) r = ∑ b, ∑ b', M.L h b * r (M.R.θ b') * G b (M.R.θ b') := by
      unfold gf
      refine sum_congr rfl fun b _ => ?_
      rw [← reidx]
    rw [e1]
    unfold lin
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b' _ => sum_congr rfl fun b _ => ?_
    rw [rθ]
    by_cases h1 : M.L h b = 0
    · simp [h1]
    by_cases h2 : M.Rr h b' = 0
    · simp [h2]
    have e2 := M.G_lr b b' (hL b h1) (hR b' h2)
    have e3 := M.R.s_sq b'
    calc Z * (M.L h b * (M.R.s b' * M.Rr h b') * G b (M.R.θ b'))
        = M.L h b * (M.R.s b' * M.Rr h b') * (Z * G b (M.R.θ b')) := by ring
      _ = (M.R.s b' * M.R.s b') * (M.L h b * M.Rr h b' * M.ip (M.α b) (M.α b')) := by rw [e2]; ring
      _ = _ := by rw [e3]; ring
  have LN : Z * gf G (M.L h) (M.N h) = M.ip (M.lin (M.L h)) (M.Kp h M.a) := by
    unfold gf lin Kp
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun b' _ => sum_congr rfl fun b _ => ?_
    by_cases h1 : M.L h b = 0
    · simp [h1]
    by_cases h2 : M.N h b' = 0
    · simp [h2]
    rw [← M.G_l0 b b' (hL b h1) (hN b' h2)]; ring
  have RN : Z * gf G r (M.N h) = M.ip M.a (M.Kp h (M.lin (M.Rr h))) := by
    have e1 : gf G r (M.N h) = ∑ b, ∑ b', r (M.R.θ b) * M.N h b' * G (M.R.θ b) b' := by
      unfold gf
      rw [← reidx]
    rw [e1]
    unfold lin Kp
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    rw [rθ]
    by_cases h1 : M.Rr h b = 0
    · simp [h1]
    by_cases h2 : M.N h b' = 0
    · simp [h2]
    have e2 := M.G_r0 b b' (hR b h1) (hN b' h2)
    have e3 := M.R.s_sq b
    calc Z * (M.R.s b * M.Rr h b * M.N h b' * G (M.R.θ b) b')
        = M.R.s b * M.Rr h b * M.N h b' * (Z * G (M.R.θ b) b') := by ring
      _ = (M.R.s b * M.R.s b) * (M.Rr h b * M.N h b' * M.ip M.a (M.K b' (M.α b))) := by rw [e2]; ring
      _ = _ := by rw [e3]; ring
  have Kanti : ∀ x y, M.ip (M.Kp h x) y = - M.ip x (M.Kp h y) := by
    intro x y
    unfold Kp
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases h1 : M.N h b = 0
    · simp [h1]
    rw [M.antisymm b (hN b h1)]; ring
  have NN : Z * gf G (M.N h) (M.N h) - Z * ∑ b, M.N h b ^ 2 * (c b - d b)
      = - M.ip (M.Kp h M.a) (M.Kp h M.a) := by
    rw [Kanti, neg_neg]
    have e1 : gf G (M.N h) (M.N h) - ∑ b, M.N h b ^ 2 * (c b - d b)
        = ∑ b, ∑ b', M.N h b * M.N h b' * (G b b' - if b = b' then c b - d b else 0) := by
      simp only [mul_sub, sum_sub_distrib, gf, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, sq]
    rw [← mul_sub, e1]
    unfold Kp
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    by_cases h1 : M.N h b = 0
    · simp [h1]
    by_cases h2 : M.N h b' = 0
    · simp [h2]
    rw [← M.G_00 b b' (hN b h1) (hN b' h2)]; ring
  have hgf : gf G h h = gf G (M.L h) (M.L h) + gf G r r + gf G (M.N h) (M.N h) + 2 * gf G (M.L h) r
      + 2 * gf G (M.L h) (M.N h) + 2 * gf G r (M.N h) := by
    conv_lhs => rw [hsplit]
    exact gf_split G hG _ _ _
  unfold qf
  rw [hgf, hsq hsplit]
  linarith

theorem Kp_antisymm (h : B → ℝ) (x y : M.E) : M.ip (M.Kp h x) y = - M.ip x (M.Kp h y) := by
  unfold Kp
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun b _ => ?_
  by_cases h1 : M.R.side b = 0
  · rw [M.antisymm b h1]; ring
  · simp [N, h1]

/-- The reflection inequality `q(h) ≤ (q(h^l) + q(h^r))/2`, from formula (4.20). -/
theorem reflection_ineq (hZ : 0 < Z) (hG : ∀ b b', G b b' = G b' b) (h : B → ℝ) :
    qf G c d h ≤ (qf G c d (M.R.hl h) + qf G c d (M.R.hr h)) / 2 := by
  have tri : ∀ x : SignType, x = -1 ∨ x = 0 ∨ x = 1 := by decide
  have n1 : (1 : SignType) ≠ -1 := by decide
  have n2 : (-1 : SignType) ≠ 1 := by decide
  have n3 : (0 : SignType) ≠ -1 := by decide
  have n4 : (0 : SignType) ≠ 1 := by decide
  have a1 : M.L (M.R.hl h) = M.L h := by
    funext b; simp only [L, Reflection.hl]; split_ifs <;> rfl
  have a2 : M.Rr (M.R.hl h) = M.L h := by
    funext b
    simp only [L, Rr, Reflection.hl, M.R.side_θ, M.R.invol, M.R.s_θ]
    rcases tri (M.R.side b) with hb | hb | hb <;> simp [hb, n1, n2, n3, ← mul_assoc, M.R.s_sq]
  have a3 : M.L (M.R.hr h) = M.Rr h := by
    funext b
    simp only [L, Rr, Reflection.hr]
    rcases tri (M.R.side b) with hb | hb | hb <;> simp [hb, n1, n2, n3]
  have a4 : M.Rr (M.R.hr h) = M.Rr h := by
    funext b
    simp only [Rr, Reflection.hr, M.R.side_θ]
    rcases tri (M.R.side b) with hb | hb | hb <;> simp [hb, n1, n3]
  have a5 : M.Kp (M.R.hl h) = 0 := by
    unfold Kp
    refine sum_eq_zero fun b _ => ?_
    have : M.N (M.R.hl h) b = 0 := by
      simp only [N, Reflection.hl]; split_ifs with h1 h2 h3 <;> simp_all
    rw [this, zero_smul]
  have a6 : M.Kp (M.R.hr h) = 0 := by
    unfold Kp
    refine sum_eq_zero fun b _ => ?_
    have : M.N (M.R.hr h) b = 0 := by
      simp only [N, Reflection.hr]; split_ifs with h1 h2 h3 <;> simp_all
    rw [this, zero_smul]
  have hq := M.Z_mul_qf hG h
  have hql := M.Z_mul_qf hG (M.R.hl h)
  have hqr := M.Z_mul_qf hG (M.R.hr h)
  rw [a1, a2, a5] at hql
  rw [a3, a4, a6] at hqr
  simp only [LinearMap.zero_apply, map_zero, mul_zero, add_zero, sub_zero] at hql hqr
  have key := completing_square_bilin M.ip M.symm (M.Kp h) (M.Kp_antisymm h) Z hZ M.a
    (M.lin (M.L h)) (M.quad (M.L h)) (M.lin (M.Rr h)) (M.quad (M.Rr h))
    (qf G c d h) (qf G c d (M.R.hl h)) (qf G c d (M.R.hr h)) hq
    (by rw [hql, M.symm M.a (M.quad (M.L h))]; ring) (by rw [hqr, M.symm M.a (M.quad (M.Rr h))]; ring)
  have pos : 0 ≤ M.ip (M.lin (M.L h) - M.lin (M.Rr h) - M.Kp h M.a)
      (M.lin (M.L h) - M.lin (M.Rr h) - M.Kp h M.a) / Z := div_nonneg (M.nonneg _) hZ.le
  linarith

end MirrorForm

/-- **Gaussian domination for mirror forms**, with the term `⟨D_b⟩` kept. -/
theorem gaussian_domination_sharp {P : Type*} {Z : ℝ} (hZ : 0 < Z) {G : B → B → ℝ} {c d : B → ℝ}
    (hG : ∀ b b', G b b' = G b' b) (M : P → MirrorForm B Z G c d)
    (hcov : ∀ b, ∃ p, (M p).R.side b = 0) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * (c b - d b) := by
  have h1 : qf G c d h ≤ 0 := by
    refine max_argument_of_continuous (qf G c d) ?_ ?_ (fun p => (M p).R.cross) (fun p => (M p).R.hl)
      (fun p => (M p).R.hr) (fun p => (M p).R.norm_identity)
      (fun p => (M p).reflection_ineq hZ hG)
      (fun b => (hcov b).imp fun p hp => by simp [Reflection.cross, hp]) h
    · unfold qf gf; fun_prop
    · intro t h
      unfold qf gf
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
      congr 1
      · exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
      · exact sum_congr rfl fun b _ => by ring
  unfold qf gf at h1
  linarith

/-- **Gaussian domination for mirror forms.**  `⟨T (∑ h_b K_b)²⟩ ≤ ∑ h_b² c_b`, `c_b = (1/2)|w_b|²`. -/
theorem gaussian_domination {P : Type*} {Z : ℝ} (hZ : 0 < Z) {G : B → B → ℝ} {c d : B → ℝ}
    (hG : ∀ b b', G b b' = G b' b) (M : P → MirrorForm B Z G c d)
    (hcov : ∀ b, ∃ p, (M p).R.side b = 0) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * c b := by
  refine (gaussian_domination_sharp hZ hG M hcov h).trans (sum_le_sum fun b _ => ?_)
  obtain ⟨p, hp⟩ := hcov b
  have := (M p).d_nonneg b hp
  nlinarith [sq_nonneg (h b)]

end GD
