import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Basic.Sign.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Star.SelfAdjoint
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! # Completing the square, formula (4.20) -/

namespace GD
open scoped RealInnerProductSpace

/-- Formula (4.20) for a symmetric bilinear form `ip` (positivity is not needed for the identity). -/
theorem completing_square_bilin {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ip : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, ip x y = ip y x)
    (K : E →ₗ[ℝ] E) (hK : ∀ x y, ip (K x) y = - ip x (K y))
    (Z : ℝ) (hZ : 0 < Z) (a al all br brr : E) (q ql qr : ℝ)
    (hq : Z * q = ip all a + ip a brr - ip (K a) (K a) + 2 * ip al br + 2 * ip a (K br)
      + 2 * ip al (K a))
    (hql : Z * ql = 2 * ip all a + 2 * ip al al)
    (hqr : Z * qr = 2 * ip a brr + 2 * ip br br) :
    (ql + qr) / 2 - q = ip (al - br - K a) (al - br - K a) / Z := by
  have e1 : ip (al - br - K a) (al - br - K a) = ip al al + ip br br + ip (K a) (K a)
      - 2 * ip al br - 2 * ip al (K a) - 2 * ip a (K br) := by
    simp only [map_sub, LinearMap.sub_apply]
    have h1 := hK a br
    have h2 := hsymm br al
    have h3 := hsymm (K a) al
    have h4 := hsymm br (K a)
    linarith
  rw [eq_div_iff hZ.ne', e1]
  linarith

/-- Formula (4.20) in a real inner product space, `K` antisymmetric. -/
theorem completing_square {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : E →ₗ[ℝ] E) (hK : ∀ x y : E, ⟪K x, y⟫ = - ⟪x, K y⟫)
    (Z : ℝ) (hZ : 0 < Z) (a al all br brr : E) (q ql qr : ℝ)
    (hq : Z * q = ⟪all, a⟫ + ⟪a, brr⟫ - ‖K a‖ ^ 2 + 2 * ⟪al, br⟫ + 2 * ⟪a, K br⟫ + 2 * ⟪al, K a⟫)
    (hql : Z * ql = 2 * ⟪all, a⟫ + 2 * ‖al‖ ^ 2)
    (hqr : Z * qr = 2 * ⟪a, brr⟫ + 2 * ‖br‖ ^ 2) :
    (ql + qr) / 2 - q = ‖al - br - K a‖ ^ 2 / Z := by
  simp only [← real_inner_self_eq_norm_sq] at *
  exact completing_square_bilin (innerₗ E) (fun x y => real_inner_comm y x) K hK Z hZ
    a al all br brr q ql qr hq hql hqr

end GD
