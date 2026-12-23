import PGTop
import GDTrotterLim
import GDTrotterSys

/-!
# Continuous time, part 5: the time slicing of a system of blocks

For a system `S` with letter types `i : I` (fields `a`, `ty`, `g i` = hopping weight; the field `G` is not used) and an even
block operator `κ`:  `Ham` is the Hamiltonian, `XXc` is `𝒯[X_B X_{B'}]` in continuous time, `wnc` is `|w|²`.
`sliced` is the slicing with `N + 1` slices, each with one step per letter type.
-/

open GD Filter Topology MeasureTheory Finset

noncomputable section

namespace PG

namespace Sys

/-! ## Definitions -/

section Defs
variable {Bl Bd A I : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype I] [LinearOrder I] (S : Sys Bl Bd A I)

/-- The matrix of an operator on the Fock space of all modes. -/
def op : GD.Poly (Bl × A) →ₐ[ℝ] Matrix (Finset (Bl ×ₗ A)) (Finset (Bl ×ₗ A)) ℝ :=
  (toM (L := Bl ×ₗ A)).toAlgHom.comp (GD.ev (fun i => an (toLex i)) fun i => cr (toLex i))

/-- **The Hamiltonian** `H = ∑_B (β^{|B|} κ)_B - ∑_b s_b ∑_i g_i ψ_{p b}(i) ψ_{q b}(i)`. -/
def Ham (κ : Bil A) : GD.Poly (Bl × A) :=
  ∑ B, S.plc B κ - ∑ b, ∑ i, (S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i)

/-- The trace with the operator `P_*` at the far left. -/
def tr (X : Matrix (Finset (Bl ×ₗ A)) (Finset (Bl ×ₗ A)) ℝ) : ℝ := Matrix.trace (op S.top * X)

/-- `Tr P_* e^{-βH}`. -/
def Zc (κ : Bil A) (β : ℝ) : ℝ := S.tr (NormedSpace.exp (-β • op (S.Ham κ)))

/-- The four letters `ψ_B(i₀) ψ_B(i₁) ψ_{B'}(i₂) ψ_{B'}(i₃)` of `X_B X_{B'}`. -/
def lt4 (B B' : Bl) (i : Fin 4 → I) : Fin 4 → Matrix (Finset (Bl ×ₗ A)) (Finset (Bl ×ₗ A)) ℝ :=
  ![op (S.psi B (i 0)), op (S.psi B (i 1)), op (S.psi B' (i 2)), op (S.psi B' (i 3))]

/-- `𝒯[X_B X_{B'}]`, `X_B = ε_B (1/2) ∑_{ij} ∬ g_i g_j w((t,i),(t',j)) T[ψ_B(t,i) ψ_B(t',j)] dt dt'`, inside `Tr e^{-βH}`. -/
def XXc (κ : Bil A) (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) (B B' : Bl) : ℝ :=
  S.eps B * S.eps B' * ((1 / 4 : ℝ) * ∑ i : Fin 4 → I, ∫ t in cube β 4,
    S.g (i 0) * S.g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (S.g (i 2) * S.g (i 3) * w (i 2) (i 3) (t 2) (t 3))
      * TO S.tr (op (S.Ham κ)) β t (S.lt4 B B' i))

/-- `|w|² = ∑_{ij} ∬ g_i g_j w((t,i),(t',j))² dt dt'`. -/
def wnc (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) : ℝ :=
  ∑ i, ∑ j, S.g i * S.g j * ∫ t in cube β 2, w i j (t 0) (t 1) ^ 2

/-- The slicing: `N + 1` slices, one step for each letter type, `g = δ g_i`, `G = 1 - δ k_i`, `δ = β / (N+1)`. -/
def sliced (k : I → Bil A) {β : ℝ} (hβ : 0 < β) (N : ℕ) : Sys Bl Bd A (Fin (N + 1) ×ₗ I) where
  ev := S.ev
  p := S.p
  q := S.q
  hp := S.hp
  hq := S.hq
  s := S.s
  e := S.e
  e_sq := S.e_sq
  ω x := S.ω (ofLex x).2
  ty x := S.ty (ofLex x).2
  g x := β / ((N : ℝ) + 1) * S.g (ofLex x).2
  g_nonneg x := mul_nonneg (by positivity) (S.g_nonneg _)
  G x := 1 - (β / ((N : ℝ) + 1)) • k (ofLex x).2
  top := S.top

/-- The weight function at the times `β - m δ` of the slices. -/
def wN (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) (N : ℕ) (x y : Fin (N + 1) ×ₗ I) : ℝ :=
  w (ofLex x).2 (ofLex y).2 (β - (((ofLex x).1 : ℕ) : ℝ) * (β / ((N : ℝ) + 1)))
    (β - (((ofLex y).1 : ℕ) : ℝ) * (β / ((N : ℝ) + 1)))

/-- One step `V 𝒢` of length `δ`. -/
def stepP (k : I → Bil A) (i : I) (δ : ℝ) : GD.Poly (Bl × A) :=
  ((univ : Finset Bd).toList.map fun b => 1 + (δ * S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i)).prod
    * ((univ : Finset Bl).toList.map fun B => S.plc B (1 - δ • k i)).prod

/-- `𝒯[X_B X_{B'}]` antisymmetry of the letters. -/
theorem lt4_swap01 (B B' : Bl) (i : Fin 4 → I) : S.lt4 B B' (i ∘ Equiv.swap 0 1) = S.lt4 B B' i ∘ Equiv.swap 0 1 := by
  funext j; fin_cases j <;> rfl

theorem lt4_swap23 (B B' : Bl) (i : Fin 4 → I) : S.lt4 B B' (i ∘ Equiv.swap 2 3) = S.lt4 B B' i ∘ Equiv.swap 2 3 := by
  funext j; fin_cases j <;> rfl

theorem sum_four {M : ℕ} (Ψ : Fin M ×ₗ I → Fin M ×ₗ I → Fin M ×ₗ I → Fin M ×ₗ I → ℝ) :
    ∑ k, ∑ l, ∑ k', ∑ l', Ψ k l k' l' = ∑ i : Fin 4 → I, ∑ m : Fin 4 → Fin M,
      Ψ (toLex (m 0, i 0)) (toLex (m 1, i 1)) (toLex (m 2, i 2)) (toLex (m 3, i 3)) := by
  let E : (Fin 4 → I) × (Fin 4 → Fin M) ≃ (Fin M ×ₗ I) × (Fin M ×ₗ I) × (Fin M ×ₗ I) × (Fin M ×ₗ I) :=
    { toFun := fun p => (toLex (p.2 0, p.1 0), toLex (p.2 1, p.1 1), toLex (p.2 2, p.1 2), toLex (p.2 3, p.1 3))
      invFun := fun q => (![(ofLex q.1).2, (ofLex q.2.1).2, (ofLex q.2.2.1).2, (ofLex q.2.2.2).2],
        ![(ofLex q.1).1, (ofLex q.2.1).1, (ofLex q.2.2.1).1, (ofLex q.2.2.2).1])
      left_inv := fun p => by
        refine Prod.ext ?_ ?_ <;> funext j <;> fin_cases j <;> rfl
      right_inv := fun q => rfl }
  have h := E.sum_comp fun q => Ψ q.1 q.2.1 q.2.2.1 q.2.2.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [Fintype.sum_prod_type (α₁ := Fin M ×ₗ I)] at h
  exact h.symm

theorem sum_two {M : ℕ} (Ψ : Fin M ×ₗ I → Fin M ×ₗ I → ℝ) :
    ∑ k, ∑ l, Ψ k l = ∑ i, ∑ j, ∑ m : Fin 2 → Fin M, Ψ (toLex (m 0, i)) (toLex (m 1, j)) := by
  let E : (I × I) × (Fin 2 → Fin M) ≃ (Fin M ×ₗ I) × (Fin M ×ₗ I) :=
    { toFun := fun p => (toLex (p.2 0, p.1.1), toLex (p.2 1, p.1.2))
      invFun := fun q => (((ofLex q.1).2, (ofLex q.2).2), ![(ofLex q.1).1, (ofLex q.2).1])
      left_inv := fun p => by
        refine Prod.ext rfl ?_; funext j; fin_cases j <;> rfl
      right_inv := fun q => rfl }
  have h := E.sum_comp fun q => Ψ q.1 q.2
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  exact h.symm

end Defs

/-! ## The slices are curves through 1 with velocity `-H` -/

section Limits
open scoped Matrix.Norms.Operator

variable {Bl Bd A I : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype I] [LinearOrder I] (S : Sys Bl Bd A I) (k : I → Bil A)

/-- Velocity of the step `i`. -/
def vel (i : I) : GD.Poly (Bl × A) :=
  ∑ b, (S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i) - ∑ B, S.plc B (k i)

theorem curve_step (i : I) : Curve (fun δ => op (S.stepP k i δ)) (op (S.vel k i)) := by
  have h1 := Curve.list (univ : Finset Bd).toList
    (fun b δ => op (1 + (δ * S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i)))
    (fun b => op ((S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i))) (fun b => by
      have e : (fun δ : ℝ => op (1 + (δ * S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i)))
          = fun δ : ℝ => 1 + δ • op ((S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i)) := by
        funext δ; rw [map_add, map_one, mul_assoc, mul_smul, map_smul]
      rw [e]; exact Curve.linear _)
  have h2 := Curve.list (univ : Finset Bl).toList (fun B δ => op (S.plc B (1 - δ • k i)))
    (fun B => op (- S.plc B (k i))) (fun B => by
      have e : (fun δ : ℝ => op (S.plc B (1 - δ • k i))) = fun δ : ℝ => 1 + δ • op (- S.plc B (k i)) := by
        funext δ; rw [map_sub, map_one, map_smul, map_sub, map_one, map_smul, map_neg, smul_neg, sub_eq_add_neg]
      rw [e]; exact Curve.linear _)
  have h := h1.mul h2
  rw [Finset.sum_map_toList, Finset.sum_map_toList] at h
  have e1 : (fun δ => op (S.stepP k i δ)) = fun δ =>
      ((univ : Finset Bd).toList.map fun b => op (1 + (δ * S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i))).prod
        * ((univ : Finset Bl).toList.map fun B => op (S.plc B (1 - δ • k i))).prod := by
    funext δ
    unfold stepP
    rw [map_mul, map_list_prod, map_list_prod, List.map_map, List.map_map]; rfl
  have e2 : op (S.vel k i) = ∑ b, op ((S.g i * S.s b) • (S.psi (S.p b) i * S.psi (S.q b) i))
      + ∑ B, op (- S.plc B (k i)) := by
    unfold vel
    rw [map_sub, map_sum, map_sum, sub_eq_add_neg, ← sum_neg_distrib]
    simp only [map_neg]
  rw [e1, e2]; exact h

theorem sum_vel {κ : Bil A} (hk : ∑ i, k i = κ) : - ∑ i, op (S.vel k i) = op (S.Ham κ) := by
  rw [← map_sum, ← map_neg]
  congr 1
  unfold vel Ham
  rw [sum_sub_distrib, sum_comm (s := (univ : Finset I)) (t := (univ : Finset Bd)),
    sum_comm (s := (univ : Finset I)) (t := (univ : Finset Bl)), neg_sub]
  simp only [← map_sum, hk]

/-- The trace with `P_*` as a continuous linear functional. -/
def trL : Matrix (Finset (Bl ×ₗ A)) (Finset (Bl ×ₗ A)) ℝ →L[ℝ] ℝ :=
  { toLinearMap := (Matrix.traceLinearMap (Finset (Bl ×ₗ A)) ℝ ℝ).comp (LinearMap.mulLeft ℝ (op S.top))
    cont := LinearMap.continuous_of_finiteDimensional _ }

theorem Tr_sliced {β : ℝ} (hβ : 0 < β) (N : ℕ) (J : Fin (N + 1) ×ₗ I → GD.Poly (Bl × A)) :
    (S.sliced k hβ N).Tr J
      = S.tr (dpath (fun i δ => op (S.stepP k i δ)) N (β / ((N : ℝ) + 1)) fun x => op (J x)) := by
  unfold Sys.Tr
  rw [trace_toM]
  refine congrArg Matrix.trace ?_
  refine (map_mul (op (Bl := Bl) (A := A)) S.top ((S.sliced k hβ N).path J)).trans (congrArg (op S.top * ·) ?_)
  show op ((S.sliced k hβ N).path J) = _
  unfold Sys.path dpath
  rw [map_list_prod, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun x _ => ?_)
  simp only [Function.comp, mul_assoc]
  rw [map_mul]; rfl

variable {β : ℝ} (hβ : 0 < β)

/-- **`Z` of the slicing converges to `Tr e^{-βH}`.** -/
theorem Z_limit {κ : Bil A} (hk : ∑ i, k i = κ) :
    Tendsto (fun N => (S.sliced k hβ N).Z) atTop (𝓝 (S.Zc κ β)) := by
  have h := slice_pow (S.curve_step k) hβ (a := fun N => N + 1) (s := β) (by
    refine tendsto_const_nhds.congr fun N => ?_
    push_cast; field_simp)
  have h2 := ((S.trL).continuous.tendsto _).comp h
  have e : β • ∑ i, op (S.vel k i) = -β • op (S.Ham κ) := by rw [← S.sum_vel k hk, neg_smul_neg]
  rw [e] at h2
  refine Tendsto.congr (fun N => ?_) h2
  unfold Sys.Z
  rw [Tr_sliced]
  simp only [map_one]
  rw [dpath_seg _ N _ _ (slice (fun i δ => op (S.stepP k i δ)) (β / ((N : ℝ) + 1)) fun _ => 1),
    seg_const _ (slice (fun i δ => op (S.stepP k i δ)) (β / ((N : ℝ) + 1)) fun _ => 1)
      (fun j _ _ => by simp only [dite_eq_ite, ite_self])]
  rfl

end Limits

end Sys

end PG
