import PGMain

/-! # Every number of particles against half filling: `Tr P_(r) e^{-βH} ≤ Tr P_(half) e^{-βH}`, with the constraint -/

open GD Filter Topology MeasureTheory Finset Matrix
open scoped Kronecker

noncomputable section

namespace PG

section Swap
variable {m : Type} [Fintype m] [DecidableEq m]

/-- Exchange of the two halves. -/
def swp : Matrix (m × m) (m × m) ℝ ≃ₐ[ℝ] Matrix (m × m) (m × m) ℝ := Matrix.reindexAlgEquiv ℝ ℝ (Equiv.prodComm m m)

theorem swp_kron (X Y : Matrix m m ℝ) : swp (X ⊗ₖ Y) = Y ⊗ₖ X := by
  ext ⟨a, b⟩ ⟨c, d⟩
  show X b d * Y a c = Y a c * X b d
  exact mul_comm _ _

theorem trace_swp (X : Matrix (m × m) (m × m) ℝ) : trace (swp X) = trace X :=
  Equiv.sum_comp (Equiv.prodComm m m).symm fun i => X i i

end Swap

section
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] {S : Sys Bl Bd A K} (M : Mir S)

/-- The time-ordered product without insertions is invariant under the exchange of the two halves. -/
theorem swp_path : swp (M.im (S.path fun _ => 1)) = M.im (S.path fun _ => 1) := by
  unfold Sys.path
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map, List.map_map]
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  simp only [Function.comp_apply, one_mul, map_mul]
  rw [M.im_Gk, M.im_Vk, map_mul, swp_kron, swp_kron, map_list_prod, List.map_map]
  congr 3
  refine List.map_congr_left fun d _ => ?_
  simp only [Function.comp_apply, map_add, map_one, map_smul, swp_kron]

/-- The bilinear form `Tr (Y ⊗ Y') ∏ V_k 𝒢_k`. -/
def FF (Y Y' : M.Mat) : ℝ := trace ((Y ⊗ₖ Y') * M.im (S.path fun _ => 1))

theorem FF_symm (Y Y' : M.Mat) : FF M Y Y' = FF M Y' Y := by
  unfold FF
  rw [← trace_swp, map_mul, swp_kron, swp_path]

theorem FF_nonneg [Nonempty K] (Y : M.Mat) (hY : PM * Y = Y * PM) : 0 ≤ FF M Y Y := by
  have h := (M.withY Y hY).Z_nonneg
  unfold MirY.Z at h
  rw [M.withY_Tr Y hY] at h
  exact h

theorem FF_le [Nonempty K] (Y Y' : M.Mat) (hY : PM * Y = Y * PM) (hY' : PM * Y' = Y' * PM) :
    FF M Y Y' ≤ (1 / 2 : ℝ) * FF M Y Y + (1 / 2 : ℝ) * FF M Y' Y' := by
  have h := FF_nonneg M (Y - Y') (by rw [mul_sub, sub_mul, hY, hY'])
  have e : FF M (Y - Y') (Y - Y') = FF M Y Y - FF M Y Y' - FF M Y' Y + FF M Y' Y' := by
    have e1 : (Y - Y') ⊗ₖ (Y - Y') = Y ⊗ₖ Y - Y ⊗ₖ Y' - Y' ⊗ₖ Y + Y' ⊗ₖ Y' := by
      ext ⟨a, b⟩ ⟨c, d⟩
      simp only [kroneckerMap_apply, Matrix.sub_apply, Matrix.add_apply]; ring
    unfold FF
    rw [e1, add_mul, sub_mul, sub_mul, trace_add, trace_sub, trace_sub]
  rw [e, FF_symm M Y' Y] at h
  linarith

/-- The projection onto `r` particles in the mirror representation: the two halves differ by `r - half`. -/
theorem Mir.im_proj_gen {r : ℕ} (hr : r ≤ Fintype.card (Bl × A)) :
    M.im (Sys.proj Bl A r) = ∑ a : Fin (Fintype.card M.L + 1), ∑ b : Fin (Fintype.card M.L + 1),
      (if (a : ℕ) + Fintype.card M.L = r + b then (1 : ℝ) else 0) • (cardP (a : ℕ) ⊗ₖ cardP (b : ℕ)) := by
  have hc : Fintype.card (Bl × A) = 2 * Fintype.card M.L := by
    have := Fintype.card_congr M.φ
    rw [Fintype.card_sum, Fintype.card_congr (ofLex : Bl ×ₗ A ≃ Bl × A)] at this; omega
  unfold Sys.proj
  rw [← Polynomial.aeval_algHom_apply, M.im_Num, aeval_diagonal]
  ext ⟨x, x'⟩ ⟨y, y'⟩
  have h1 := card_le_univ x
  have h2 := card_le_univ x'
  simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, kroneckerMap_apply, cardP, smul_eq_mul]
  rw [Sys.lag_eval hr (by omega)]
  by_cases h : x = y
  · by_cases h' : x' = y'
    · subst h; subst h'
      simp only [ite_true]
      rw [sum_eq_single ⟨x.card, by omega⟩, sum_eq_single ⟨x'.card, by omega⟩]
      · simp only [ite_true, mul_one]
        exact if_congr (by omega) rfl rfl
      · intro b _ hb
        have : x'.card ≠ b := fun h4 => hb (Fin.ext h4.symm)
        simp [this]
      · simp
      · intro a _ ha
        have : x.card ≠ a := fun h4 => ha (Fin.ext h4.symm)
        simp [this]
      · simp
    · simp [h']
  · simp [h]

/-- **Discrete time**: `Z` with `r` particles is at most `Z` at half filling (Lemma 4.2 of pair-order-triangles), with a constraint `q`. -/
theorem proj_le_half [Nonempty K] (q : Bil A) {r r0 : ℕ} (hr : r ≤ Fintype.card (Bl × A)) (hr0 : Fintype.card (Bl × A) = 2 * r0) :
    trace (M.im (S.all q * Sys.proj Bl A r) * M.im (S.path fun _ => 1))
      ≤ trace (M.im (S.all q * Sys.proj Bl A r0) * M.im (S.path fun _ => 1)) := by
  set L := Fintype.card M.L
  let Y : Fin (L + 1) → M.Mat := fun a => M.hall q * cardP (a : ℕ)
  have hY : ∀ a, PM * Y a = Y a * PM := fun a => by
    show PM * (M.hall q * cardP (a : ℕ)) = M.hall q * cardP (a : ℕ) * PM
    rw [← mul_assoc, M.PM_hall, mul_assoc, PM_cardP, mul_assoc]
  have e0 : trace (M.im (S.all q * Sys.proj Bl A r0) * M.im (S.path fun _ => 1)) = ∑ a, FF M (Y a) (Y a) := by
    rw [map_mul, M.im_all, M.im_proj hr0, mul_sum, sum_mul, trace_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [← mul_kronecker_mul]; rfl
  have e1 : trace (M.im (S.all q * Sys.proj Bl A r) * M.im (S.path fun _ => 1))
      = ∑ a : Fin (L + 1), ∑ b : Fin (L + 1), (if (a : ℕ) + L = r + b then (1 : ℝ) else 0) * FF M (Y a) (Y b) := by
    rw [map_mul, M.im_all, M.im_proj_gen hr, mul_sum, sum_mul, trace_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum, sum_mul, trace_sum]
    refine sum_congr rfl fun b _ => ?_
    rw [mul_smul_comm, smul_mul_assoc, trace_smul, ← mul_kronecker_mul, smul_eq_mul]; rfl
  rw [e0, e1]
  have hpos := fun a => FF_nonneg M (Y a) (hY a)
  have b1 : ∀ a b : Fin (L + 1), (if (a : ℕ) + L = r + b then (1 : ℝ) else 0) * FF M (Y a) (Y b)
      ≤ (if (a : ℕ) + L = r + b then (1 / 2 : ℝ) * FF M (Y a) (Y a) else 0)
        + (if (a : ℕ) + L = r + b then (1 / 2 : ℝ) * FF M (Y b) (Y b) else 0) := by
    intro a b
    split_ifs
    · rw [one_mul]; exact FF_le M _ _ (hY a) (hY b)
    · simp
  refine (sum_le_sum fun a _ => sum_le_sum fun b _ => b1 a b).trans ?_
  simp only [sum_add_distrib]
  have one : ∀ (p : Fin (L + 1) → Prop) [DecidablePred p] (x : ℝ), 0 ≤ x → (∀ a b, p a → p b → a = b) →
      ∑ b, (if p b then x else 0) ≤ x := by
    intro p _ x hx hu
    by_cases h : ∃ a, p a
    · obtain ⟨a, ha⟩ := h
      rw [sum_eq_single a (fun b _ hb => ite_eq_right fun hpb => hb (hu b a hpb ha)) (by simp), ite_eq_left ha]
    · push Not at h
      rw [sum_eq_zero fun b _ => ite_eq_right (h b)]; exact hx
  have c1 : ∑ a : Fin (L + 1), ∑ b : Fin (L + 1), (if (a : ℕ) + L = r + b then (1 / 2 : ℝ) * FF M (Y a) (Y a) else 0)
      ≤ ∑ a, (1 / 2 : ℝ) * FF M (Y a) (Y a) :=
    sum_le_sum fun a _ => one (fun b => (a : ℕ) + L = r + b) _ (mul_nonneg (by norm_num) (hpos a))
      fun b b' h h' => Fin.ext (by omega)
  have c2 : ∑ a : Fin (L + 1), ∑ b : Fin (L + 1), (if (a : ℕ) + L = r + b then (1 / 2 : ℝ) * FF M (Y b) (Y b) else 0)
      ≤ ∑ a, (1 / 2 : ℝ) * FF M (Y a) (Y a) := by
    rw [sum_comm]
    exact sum_le_sum fun b _ => one (fun a => (a : ℕ) + L = r + b) _ (mul_nonneg (by norm_num) (hpos b))
      fun a a' h h' => Fin.ext (by omega)
  rw [← mul_sum] at c1 c2
  linarith

/-- The same system with another operator at the far left. -/
def Sys.wt (S : Sys Bl Bd A K) (t : GD.Poly (Bl × A)) : Sys Bl Bd A K := { S with top := t }

theorem Mir.Z_wt (t : GD.Poly (Bl × A)) : (S.wt t).Z = trace (M.im t * M.im (S.path fun _ => 1)) := by
  rw [← map_mul, ← M.trace_im]; rfl

include M in
theorem proj_le_half_Z [Nonempty K] (q : Bil A) {r r0 : ℕ} (hr : r ≤ Fintype.card (Bl × A)) (hr0 : Fintype.card (Bl × A) = 2 * r0) :
    (S.wt (S.all q * Sys.proj Bl A r)).Z ≤ (S.wt (S.all q * Sys.proj Bl A r0)).Z := by
  rw [M.Z_wt, M.Z_wt]; exact proj_le_half M q hr hr0

theorem Sys.sliced_wt (S : Sys Bl Bd A K) (t : GD.Poly (Bl × A)) (k : K → Bil A) {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (S.wt t).sliced k hβ N = (S.sliced k hβ N).wt t := rfl

theorem Sys.all_sliced (S : Sys Bl Bd A K) (q : Bil A) (k : K → Bil A) {β : ℝ} (hβ : 0 < β) (N : ℕ) :
    (S.sliced k hβ N).all q = S.all q := rfl

theorem number_le_half_sys [Nonempty K] (κ q : Bil A) {β : ℝ} (hβ : 0 < β)
    (MM : ∀ (k : K → Bil A) (N : ℕ), Mir (S.sliced k hβ N)) {r r0 : ℕ} (hr : r ≤ Fintype.card (Bl × A))
    (hr0 : Fintype.card (Bl × A) = 2 * r0) :
    (S.wt (S.all q * Sys.proj Bl A r)).Zc κ β ≤ (S.wt (S.all q * Sys.proj Bl A r0)).Zc κ β := by
  let k : K → Bil A := fun _ => ((Fintype.card K : ℝ)⁻¹) • κ
  have hk : ∑ i, k i = κ := by
    simp only [k]
    rw [sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
  refine le_of_tendsto_of_tendsto' (Sys.Z_limit _ k hβ hk) (Sys.Z_limit _ k hβ hk) fun N => ?_
  haveI : Nonempty (Fin (N + 1) ×ₗ K) := ⟨toLex (0, Classical.arbitrary _)⟩
  rw [Sys.sliced_wt, Sys.sliced_wt, ← Sys.all_sliced S q k hβ N]
  exact proj_le_half_Z (MM k N) q hr hr0

end

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)] {A σ : Type} [Fintype A] [LinearOrder A] [Fintype σ] [LinearOrder σ]

theorem model_wt (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : σ → A → ℝ) (J : σ → ℝ) (hJ : ∀ s, 0 ≤ J s)
    (t : GD.Poly (Blk n × A)) : model n e e_sq ω J hJ t = (model n e e_sq ω J hJ 1).wt t := rfl

theorem constraint_eq (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : σ → A → ℝ) (J : σ → ℝ) (hJ : ∀ s, 0 ≤ J s)
    (q : Bil A) : constraint n e q = (model n e e_sq ω J hJ 1).all q := rfl

/-- **Half filling has the largest partition function**, at every temperature and with the constraint:
`Tr C P_(r) e^{-βH} ≤ Tr C P_(half) e^{-βH}`. -/
theorem number_le_half [NeZero d] [Nonempty σ] (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (κ q : Bil A)
    (ω : σ → A → ℝ) (J : σ → ℝ) (hJ : ∀ s, 0 ≤ J s) {β : ℝ} (hβ : 0 < β) {r : ℕ} (hr : r ≤ Fintype.card (Blk n × A)) :
    (model n e e_sq ω J hJ (constraint n e q * Sys.proj (Blk n) A r)).Zc κ β
      ≤ (model n e e_sq ω J hJ (PStar n e q true)).Zc κ β := by
  haveI : Nonempty (σ ×ₗ Bool) := ⟨toLex (Classical.arbitrary σ, true)⟩
  have e1 : PStar n e q true = constraint n e q * Sys.proj (Blk n) A (Fintype.card (Blk n × A) / 2) := rfl
  rw [e1, model_wt e e_sq ω J hJ (_ * _), model_wt e e_sq ω J hJ (_ * _), constraint_eq e e_sq ω J hJ q]
  exact number_le_half_sys (S := model n e e_sq ω J hJ 1) κ q hβ
    (fun k N => mirT (n := n) e e_sq _ _ _ _ _ _ 0 0) hr card_even

end PG
