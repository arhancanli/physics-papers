import PGTrotterWords
import PGTrotterTK
import GDTrotterPos

/-!
# Gaussian domination for two-electron words: half filling, constraint, contact orbitals of any norm (continuous time)

Torus with sides `2 n_μ ≥ 2`, `d ≥ 1`.  `A`: the modes of one block, with signs `e_a = ±1` in the particle-hole map
`β(c_a) = e_a c_a* Π`.  `κ`: any even operator of a block.  `q`: any even operator of a block (in the papers: the projection onto
"one localised electron per site").  `ω_s`, `s : σ`: any real vectors on the modes (contact orbitals `∑_a ω_s(a) c_a`, no norm or
orthogonality needed).  `J_s ≥ 0`: hopping weights.
`H = ∑_B (β^{|B|} κ)_B - ∑_b s_b ∑_s J_s (ψ_B(s,+) ψ_{B'}(s,+) + ψ_B(s,-) ψ_{B'}(s,-))`.
-/

open GD Filter Topology MeasureTheory Finset

noncomputable section

namespace PG

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)] {A σ : Type} [Fintype A] [LinearOrder A] [Fintype σ] [LinearOrder σ]

/-- `Y_B` on an even block, `(β Y)_B` on an odd block. -/
def onBlock (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (e : A → ℝ) (B : Blk n) : Bil A →ₐ[ℝ] GD.Poly (Blk n × A) :=
  FreeAlgebra.lift ℝ fun i => if evT B then Sys.gn B i.1 * Sys.gn B i.2
    else (bs i.1.2 i.2.2 * (e i.1.1 * e i.2.1)) • (Sys.gn B (i.1.1, !i.1.2) * Sys.gn B (i.2.1, !i.2.2))

/-- The constraint `∏_B (β^{|B|} q)_B`. -/
def constraint (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (e : A → ℝ) (q : Bil A) : GD.Poly (Blk n × A) :=
  ((univ : Finset (Blk n)).toList.map fun B => onBlock n e B q).prod

/-- `P_*`: the constraint, and for `half = true` also the projection onto half filling of all modes. -/
def PStar (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (e : A → ℝ) (q : Bil A) (half : Bool) : GD.Poly (Blk n × A) :=
  if half then constraint n e q * Sys.proj (Blk n) A (Fintype.card (Blk n × A) / 2) else constraint n e q

/-- The model on the torus. -/
def model (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : σ → A → ℝ) (J : σ → ℝ)
    (hJ : ∀ s, 0 ≤ J s) (top : GD.Poly (Blk n × A)) : Sys (Blk n) (Bnd n) A (σ ×ₗ Bool) :=
  torus n e e_sq (fun i => ω (ofLex i).1) (fun i => (ofLex i).2) (fun i => J (ofLex i).1) (fun _ => hJ _) (fun _ => 1) top

theorem card_even [NeZero d] : Fintype.card (Blk n × A) = 2 * (Fintype.card (Blk n × A) / 2) := by
  classical
  let S : Sys (Blk n) (Bnd n) A Unit := torus n (fun _ => 1) (fun _ => by norm_num) (fun _ _ => 0) (fun _ => true) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => 1) 1
  let M : Mir S := mirT (n := n) (fun _ => 1) (fun _ => by norm_num) (fun _ _ => 0) (fun _ => true) (fun _ => 0)
    (fun _ => le_rfl) (fun _ => 1) 1 0 0
  have h := Fintype.card_congr M.φ
  rw [Fintype.card_sum, Fintype.card_congr (ofLex : Blk n ×ₗ A ≃ Blk n × A)] at h
  omega

/-- `P_*` has the form needed for every system on the torus and every pair of planes. -/
def topStar [NeZero d] {K : Type} [Fintype K] [LinearOrder K] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : K → A → ℝ) (ty : K → Bool)
    (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k) (G : K → Bil A) (q : Bil A) (half : Bool) (μ : Fin d) (j : ZMod (2 * n μ)) :
    Top (mirT (n := n) e e_sq ω ty g g_nonneg G (PStar n e q half) μ j) :=
  match half with
  | false => Mir.topAll _ q rfl
  | true => Mir.topHalf _ q card_even rfl

/-- **Gaussian domination in continuous time with `P_*`.**  `Z_* = Tr P_* e^{-βH} ≥ 0` and
`𝒯_*[K_h²] ≤ (1/2) |w|² (∑ h_b²) Z_*`; `P_*` stands at the far left. -/
theorem theorem_GD_star [NeZero d] [Nonempty σ] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (κ q : Bil A) (half : Bool)
    (ω : σ → A → ℝ) (J : σ → ℝ) (hJ : ∀ s, 0 ≤ J s) {β : ℝ} (hβ : 0 < β)
    (w : σ ×ₗ Bool → σ ×ₗ Bool → ℝ → ℝ → ℝ) (hw : ∀ i j t t', w i j t t' = - w j i t' t)
    {c : ℝ} (hc : ∀ i j t t', |w i j t t'| ≤ c)
    (hwc : ∀ i j, ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => w i j p.1 p.2) p)
    (h : Bnd n → ℝ) :
    0 ≤ (model n e e_sq ω J hJ (PStar n e q half)).Zc κ β ∧
      TKc (model n e e_sq ω J hJ (PStar n e q half)) κ β w h
        ≤ (1 / 2 : ℝ) * (model n e e_sq ω J hJ (PStar n e q half)).wnc β w * (∑ b, h b ^ 2)
          * (model n e e_sq ω J hJ (PStar n e q half)).Zc κ β := by
  have hne : Nonempty (σ ×ₗ Bool) := ⟨toLex (Classical.arbitrary σ, true)⟩
  set S := model n e e_sq ω J hJ (PStar n e q half) with hS
  let k : σ ×ₗ Bool → Bil A := fun _ => ((Fintype.card (σ ×ₗ Bool) : ℝ)⁻¹) • κ
  have hk : ∑ i, k i = κ := by
    simp only [k]
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  have key : ∀ N : ℕ, 0 ≤ (S.sliced k hβ N).Z ∧ TKh (S.sliced k hβ N) (Sys.wN β w N) h
      ≤ (1 / 2 : ℝ) * (S.sliced k hβ N).wn (Sys.wN β w N) * (∑ b, h b ^ 2) * (S.sliced k hβ N).Z := fun N => by
    haveI : Nonempty (Fin (N + 1) ×ₗ (σ ×ₗ Bool)) := ⟨toLex (0, Classical.arbitrary _)⟩
    exact theorem_F (n := n) e e_sq (S.sliced k hβ N).ω (S.sliced k hβ N).ty (S.sliced k hβ N).g (S.sliced k hβ N).g_nonneg
      (S.sliced k hβ N).G (PStar n e q half) (topStar e e_sq _ _ _ _ _ q half) (Sys.wN β w N) (fun x y => hw _ _ _ _) h
  have hZ := S.Z_limit k hβ hk
  have hW := S.wn_limit k hβ hc hwc
  have hT := TK_limit S κ k hβ w h fun B B' => S.XX_limit k hβ hw hc hwc hk B B'
  exact ⟨ge_of_tendsto' hZ fun N => (key N).1,
    le_of_tendsto_of_tendsto' hT (((hW.const_mul _).mul_const _).mul hZ) fun N => (key N).2⟩

end PG
