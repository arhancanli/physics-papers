import GDTrotterWords
import GDTrotterPos
import GDTrotterModel
import GDTrotterTK

/-!
# Gaussian domination in continuous time (Theorem 5.1 of the paper, positive temperature)

`theorem_GD`: for the Hamiltonian `H = ∑_B (β^{|B|} κ)_B - ∑_b s_b ∑_i J_i ψ_B(i) ψ_{B'}(i)` on the torus (any even block
operator `κ`, any hopping weights `J ≥ 0`) and any `β > 0`:  `Tr e^{-βH} ≥ 0` and
`𝒯[K_h²] ≤ (1/2) |w|² (∑ h_b²) Tr e^{-βH}` for two-electron words with a bounded, almost everywhere continuous,
antisymmetric weight `w((t,i),(t',j))` and integrals over the times.  Proof: `theorem_F` for the slicing `Sys.sliced`,
and convergence of the slicing.
-/

open Filter Topology MeasureTheory Finset

noncomputable section

namespace GD

/-! ## Gaussian domination -/

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **Gaussian domination in continuous time** (Theorem 5.1 of the paper): Gaussian domination for `e^{-βH}`.  No assumption on time slicings.
Torus with sides `2 n_μ ≥ 2`, `d ≥ 1`; any finite nonempty set of modes `A` with signs `e_a`; any even operator `κ` of one
block; any hopping weights `J ≥ 0`; `β > 0`; `w` antisymmetric, bounded and continuous at almost every point of the square;
any real `h` on the bonds. -/
theorem theorem_GD [NeZero d] {A : Type} [Fintype A] [LinearOrder A] [Nonempty A] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1)
    (κ : Bil A) (J : A ×ₗ Bool → ℝ) (hJ : ∀ i, 0 ≤ J i) {β : ℝ} (hβ : 0 < β)
    (w : A ×ₗ Bool → A ×ₗ Bool → ℝ → ℝ → ℝ) (hw : ∀ i j t t', w i j t t' = - w j i t' t)
    {c : ℝ} (hc : ∀ i j t t', |w i j t t'| ≤ c)
    (hwc : ∀ i j, ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => w i j p.1 p.2) p)
    (h : Bnd n → ℝ) :
    0 ≤ (model n e e_sq J hJ).Zc κ β ∧
      TKc (model n e e_sq J hJ) κ β w h
        ≤ (1 / 2 : ℝ) * (model n e e_sq J hJ).wnc β w * (∑ b, h b ^ 2) * (model n e e_sq J hJ).Zc κ β := by
  have hne : Nonempty (A ×ₗ Bool) := ⟨toLex (Classical.arbitrary A, true)⟩
  let k : A ×ₗ Bool → Bil A := fun _ => ((Fintype.card (A ×ₗ Bool) : ℝ)⁻¹) • κ
  have hk : ∑ i, k i = κ := by
    simp only [k]
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  have key := fun N => sliced_F e e_sq J hJ k hβ w hw h N
  have hZ := (model n e e_sq J hJ).Z_limit k hβ hk
  have hW := (model n e e_sq J hJ).wn_limit k hβ hc hwc
  have hT := TK_limit (model n e e_sq J hJ) κ k hβ w h fun B B' =>
    (model n e e_sq J hJ).XX_limit k hβ hw hc hwc hk B B'
  exact ⟨ge_of_tendsto' hZ fun N => (key N).1,
    le_of_tendsto_of_tendsto' hT (((hW.const_mul _).mul_const _).mul hZ) fun N => (key N).2⟩

/-- **Gaussian domination for a symmetric Hamiltonian**: `Tr e^{-βH} > 0` and `⟨T K_h²⟩ ≤ (1/2) |w|² ∑ h_b²`. -/
theorem theorem_GD_symm [NeZero d] {A : Type} [Fintype A] [LinearOrder A] [Nonempty A] (e : A → ℝ)
    (e_sq : ∀ a, e a * e a = 1) (κ : Bil A) (J : A ×ₗ Bool → ℝ) (hJ : ∀ i, 0 ≤ J i)
    (hH : (Sys.op ((model n e e_sq J hJ).Ham κ)).IsSymm) {β : ℝ} (hβ : 0 < β)
    (w : A ×ₗ Bool → A ×ₗ Bool → ℝ → ℝ → ℝ) (hw : ∀ i j t t', w i j t t' = - w j i t' t)
    {c : ℝ} (hc : ∀ i j t t', |w i j t t'| ≤ c)
    (hwc : ∀ i j, ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => w i j p.1 p.2) p)
    (h : Bnd n → ℝ) :
    0 < (model n e e_sq J hJ).Zc κ β ∧
      TKc (model n e e_sq J hJ) κ β w h / (model n e e_sq J hJ).Zc κ β
        ≤ (1 / 2 : ℝ) * (model n e e_sq J hJ).wnc β w * ∑ b, h b ^ 2 := by
  have hZ : 0 < (model n e e_sq J hJ).Zc κ β := trace_exp_pos (hH.smul (-β))
  exact ⟨hZ, (div_le_iff₀ hZ).2 (theorem_GD e e_sq κ J hJ hβ w hw hc hwc h).2⟩

end GD
