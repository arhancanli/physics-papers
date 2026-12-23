import Mathlib
import Laws.Statement
import Laws.Correlation
import Laws.Gap
import Laws.FourPoint

/-! The two laws in the notation of `Statement.lean`. -/

open Finset
open scoped ComplexConjugate InnerProductSpace

namespace Laws
open BoseHubbard

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ip_eq (f g : Fock V) : ⟪f, g⟫_ℂ = IP (V := V) f g := by
  change ip (ι := V) f g = _
  unfold ip IP wt
  refine sum_congr rfl fun m _ => ?_
  push_cast; rfl

omit [DecidableEq V] in
theorem has_iff (N : ℕ) (f : Fock V) : f ∈ particles V N ↔ Has (V := V) N f := by
  constructor
  · intro h m hm; by_contra h1; exact hm (h m h1)
  · intro h m hm; by_contra h1; exact hm (h m h1)

/-- The model of the library. -/
def Model.bh {t : V → V → ℝ} {U : V → ℝ} (h : Model t U) (μ : V → ℝ) : BH V where
  t := t
  u := U
  w := μ
  t_symm := h.symm
  t_nonneg := h.nonneg
  u_nonneg := h.repulsive
  conn := h.connected

variable {t : V → V → ℝ} {μ U : V → ℝ} (h : Model t U)

theorem ham_eq (f : Fock V) : (h.bh μ).H f = Ham (V := V) t μ U f := by
  have h1 : (h.bh μ).H f = -(∑ x, ∑ y, (t x y : ℂ) • dF x (cF y f)) + ∑ x, ((U x / 2 : ℝ) : ℂ) • dF x (dF x (cF x (cF x f)))
      + ∑ x, (μ x : ℂ) • dF x (cF x f) := by
    simp only [BH.H, BoseHubbard.Ham, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply]
    rfl
  rw [h1, add_right_comm]
  unfold Ham
  simp only [MvPolynomial.C_mul']
  rfl

theorem eig_iff (f : MvPolynomial V ℂ) (e : ℝ) :
    (h.bh μ).H (show Fock V from f) = (e : ℂ) • (show Fock V from f) ↔ Ham t μ U f = MvPolynomial.C (e : ℂ) * f := by
  rw [ham_eq, MvPolynomial.C_mul']; exact Iff.rfl

theorem eigen_eq (N : ℕ) : Eigen t μ U N = {e : ℝ | ∃ f ∈ particles V N, f ≠ 0 ∧ (h.bh μ).H f = (e : ℂ) • f} := by
  ext e
  constructor
  · rintro ⟨f, h0, h1, h2⟩
    exact ⟨f, (has_iff N f).mpr h1, h0, (eig_iff h f e).mpr h2⟩
  · rintro ⟨f, h1, h0, h2⟩
    exact ⟨f, h0, (has_iff N f).mp h1, (eig_iff h f e).mp h2⟩

theorem least_eq [Nonempty V] {N : ℕ} {E : ℝ} (hE : IsLeast (Eigen t μ U N) E) : (h.bh μ).E N = E := by
  rw [eigen_eq h] at hE
  exact ((h.bh μ).E_least N).unique hE

theorem law1_fock [Nonempty V] {N : ℕ} {ψ : Fock V} (h1 : ψ ∈ particles V N) (h2 : ⟪ψ, ψ⟫_ℂ = 1) (h3 : (h.bh μ).H ψ = ((h.bh μ).E N : ℂ) • ψ)
    (x y : V) (hxy : x ≠ y) : |num2 (V := V) x y ψ - num (V := V) x ψ * num (V := V) y ψ| ≤ ‖gam (V := V) x y ψ‖ ^ 2 := by
  have h4 := (h.bh μ).law1 h1 h2 h3 x y hxy
  rw [ip_eq ψ, ip_eq ψ, ip_eq ψ, ip_eq ψ] at h4
  exact h4

/-- **Law 1.** `|⟨n_x n_y⟩ - ⟨n_x⟩ ⟨n_y⟩| ≤ |⟨a*_x a_y⟩|²` in the ground state, for `x ≠ y`. -/
theorem law1 {V : Type*} [Fintype V] (t : V → V → ℝ) (μ U : V → ℝ) (h : Model t U) (N : ℕ) (E : ℝ) (hE : IsLeast (Eigen t μ U N) E)
    (ψ : MvPolynomial V ℂ) (h1 : Has N ψ) (h2 : IP ψ ψ = 1) (h3 : Ham t μ U ψ = MvPolynomial.C (E : ℂ) * ψ) (x y : V) (hxy : x ≠ y) :
    |num2 x y ψ - num x ψ * num y ψ| ≤ ‖gam x y ψ‖ ^ 2 := by
  classical
  haveI : Nonempty V := ⟨x⟩
  exact law1_fock h (μ := μ) (ψ := ψ) ((has_iff N ψ).mpr h1) ((ip_eq (V := V) ψ ψ).trans h2)
    (by rw [least_eq h hE]; exact (eig_iff h ψ E).mpr h3) x y hxy

/-- **Law 2.** Every eigenvalue for `N` bosons other than the lowest lies above it by at least `E (N + 1) + E (N - 1) - 2 E N`, and by more if there
is a repulsion at one site at least. -/
theorem law2 {V : Type*} [Fintype V] [Nonempty V] (t : V → V → ℝ) (μ U : V → ℝ) (h : Model t U) (N : ℕ) (hN : 1 ≤ N) (Em E Ep : ℝ)
    (hm : IsLeast (Eigen t μ U (N - 1)) Em) (hE : IsLeast (Eigen t μ U N) E) (hp : IsLeast (Eigen t μ U (N + 1)) Ep)
    (e : ℝ) (he : e ∈ Eigen t μ U N) (hne : e ≠ E) : Ep + Em - 2 * E ≤ e - E ∧ ((∃ x, 0 < U x) → Ep + Em - 2 * E < e - E) := by
  classical
  obtain ⟨K, rfl⟩ : ∃ K, N = K + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hm
  have hle : E ≤ e := hE.2 he
  rw [eigen_eq h] at he
  obtain ⟨φ, hφ, h0, h1⟩ := he
  have strict : (∃ x, 0 < U x) → Ep + Em - 2 * E < e - E := fun hu => by
    have h2 := (h.bh μ).law2 hu hφ h0 h1 (by rw [least_eq h hE]; exact hne)
    rwa [least_eq h hE, least_eq h hm, least_eq h hp] at h2
  refine ⟨?_, strict⟩
  by_cases hu : ∃ x, 0 < U x
  · exact (strict hu).le
  · push Not at hu
    obtain ⟨φ, -, hg⟩ := (h.bh μ).free_ground fun x => le_antisymm (hu x) (h.repulsive x)
    have g0 := (hg K).1
    have g1 := (hg (K + 1)).1
    have g2 := (hg (K + 1 + 1)).1
    rw [least_eq h hm] at g0
    rw [least_eq h hE] at g1
    rw [least_eq h hp] at g2
    push_cast at g0 g1 g2
    linarith

theorem four_fock [Nonempty V] {N : ℕ} {ψ : Fock V} (h1 : ψ ∈ particles V N) (h2 : ⟪ψ, ψ⟫_ℂ = 1) (h3 : (h.bh μ).H ψ = ((h.bh μ).E N : ℂ) • ψ)
    (x x' y y' : V) :
    ((gam (V := V) x y ψ).im = 0 ∧ 0 ≤ (gam (V := V) x y ψ).re ∧ (gam4 (V := V) x x' y y' ψ).im = 0) ∧
      |(gam (V := V) x y ψ).re * (gam (V := V) x' y' ψ).re - (gam (V := V) x y' ψ).re * (gam (V := V) x' y ψ).re| ≤ (gam4 (V := V) x x' y y' ψ).re ∧
      (gam4 (V := V) x x' y y' ψ).re ≤ (gam (V := V) x y ψ).re * (gam (V := V) x' y' ψ).re + (gam (V := V) x y' ψ).re * (gam (V := V) x' y ψ).re := by
  have h4 := (h.bh μ).four_point h1 h2 h3 x x' y y'
  simp only [ip_eq ψ] at h4
  exact h4

/-- **Between the determinant and the permanent.** -/
theorem four_point {V : Type*} [Fintype V] (t : V → V → ℝ) (μ U : V → ℝ) (h : Model t U) (N : ℕ) (E : ℝ) (hE : IsLeast (Eigen t μ U N) E)
    (ψ : MvPolynomial V ℂ) (h1 : Has N ψ) (h2 : IP ψ ψ = 1) (h3 : Ham t μ U ψ = MvPolynomial.C (E : ℂ) * ψ) (x x' y y' : V) :
    ((gam x y ψ).im = 0 ∧ 0 ≤ (gam x y ψ).re ∧ (gam4 x x' y y' ψ).im = 0) ∧
      |(gam x y ψ).re * (gam x' y' ψ).re - (gam x y' ψ).re * (gam x' y ψ).re| ≤ (gam4 x x' y y' ψ).re ∧
      (gam4 x x' y y' ψ).re ≤ (gam x y ψ).re * (gam x' y' ψ).re + (gam x y' ψ).re * (gam x' y ψ).re := by
  classical
  haveI : Nonempty V := ⟨x⟩
  exact four_fock h (μ := μ) (ψ := ψ) ((has_iff N ψ).mpr h1) ((ip_eq (V := V) ψ ψ).trans h2)
    (by rw [least_eq h hE]; exact (eig_iff h ψ E).mpr h3) x x' y y'

/-- The statements of `Statement.lean`. -/
theorem law1_holds : Law1 := fun _ _ t μ U h N E hE ψ h1 h2 h3 x y hxy => law1 t μ U h N E hE ψ h1 h2 h3 x y hxy
theorem fourPoint_holds : FourPoint := fun _ _ t μ U h N E hE ψ h1 h2 h3 x x' y y' => four_point t μ U h N E hE ψ h1 h2 h3 x x' y y'
theorem law2_holds : Law2 := fun _ _ _ t μ U h N hN Em E Ep hm hE hp e he hne => law2 t μ U h N hN Em E Ep hm hE hp e he hne

end Laws
