import PGModelA

/-!
# The triangle model of "pair-order-triangles"

Block with sites `0,…,4`, `T₀₁ = T₀₃ = 1`, `T₁₃ = t'`, `T₀₂ = T₀₄ = -1`, `T₂₄ = -t'`, `k = -∑_σ ∑_{x,y} T_xy c*_{xσ} c_{yσ} + U ∑_x (n_{x↑} - ½)(n_{x↓} - ½) - ε₀`,
contact orbital `a_σ = c₀ + ω₁ (c₁ + c₂ + c₃ + c₄)`; the paper has `ω₁ = ½`, `t' = 73/200`, `U = 6/5`.
-/

open GD Matrix Finset

noncomputable section

namespace PG

def triT (t' : ℝ) : Fin 5 → Fin 5 → ℝ := ![![0, 1, -1, 1, -1], ![1, 0, 0, t', 0], ![-1, 0, 0, 0, -t'], ![1, t', 0, 0, 0], ![-1, 0, -t', 0, 0]]
def triW (w1 : ℝ) : Fin 5 → ℝ := ![1, w1, w1, w1, w1]
/-- `0 ↦ 0`, `1 ↦ 2 ↦ 3 ↦ 4 ↦ 1`. -/
def rotT : Fin 5 ≃ Fin 5 := ⟨![0, 2, 3, 4, 1], ![0, 4, 1, 2, 3], by decide, by decide⟩

theorem triT_rot (t' : ℝ) (x y : Fin 5) : triT t' (rotT x) (rotT y) = - triT t' x y := by
  fin_cases x <;> fin_cases y <;> simp [triT, rotT]
theorem triT_symm (t' : ℝ) (x y : Fin 5) : triT t' x y = triT t' y x := by
  fin_cases x <;> fin_cases y <;> simp [triT]
theorem triT_self (t' : ℝ) (x : Fin 5) : triT t' x x = 0 := by fin_cases x <;> simp [triT]
theorem triW_rot (w1 : ℝ) (x : Fin 5) : triW w1 (rotT x) = triW w1 x := by fin_cases x <;> simp [triW, rotT]

section
variable {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡]

/-- **`k` as in the paper**, `d = c*`. -/
def hT (c d : ModeA → 𝓡) (t' U ε0 : ℝ) : 𝓡 :=
  - ∑ s : Bool, ∑ x : Fin 5, ∑ y : Fin 5, triT t' x y • (d (mA x s) * c (mA y s))
  + U • ∑ x : Fin 5, (d (mA x true) * c (mA x true) - (1 / 2 : ℝ) • 1) * (d (mA x false) * c (mA x false) - (1 / 2 : ℝ) • 1)
  - ε0 • 1
/-- The contact orbital `a_σ`. -/
def aT (w1 : ℝ) (c : ModeA → 𝓡) (s : Bool) : 𝓡 := ∑ x : Fin 5, triW w1 x • c (mA x s)
end

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

/-- **The Hamiltonian of the paper**: `∑_B k_B - λ ∑_b s_b ∑_σ (a*_{Bσ} a_{B+μ,σ} + a*_{B+μ,σ} a_{Bσ})`. -/
def HT (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (t' U ε0 w1 lam : ℝ) : FM n ModeA :=
  ∑ B : Blk n, hT (cc B) (cs B) t' U ε0
  - lam • ∑ b : Bnd n, sT b • ∑ s : Bool, (aT w1 (cs b.1) s * aT w1 (cc (shift b.1 b.2)) s + aT w1 (cs (shift b.1 b.2)) s * aT w1 (cc b.1) s)

def κT (t' U ε0 : ℝ) : Bil ModeA :=
  - ∑ s : Bool, ∑ x : Fin 5, ∑ y : Fin 5, triT t' x y • EE (mA x s) (mA y s)
  + U • ∑ x : Fin 5, (EE (mA x true) (mA x true) - (1 / 2 : ℝ) • 1) * (EE (mA x false) (mA x false) - (1 / 2 : ℝ) • 1)
  - ε0 • 1
def ωT (w1 : ℝ) (s : Bool) (a : ModeA) : ℝ := if a.2 = s then triW w1 a.1 else 0

theorem orbT {M : Type} [Ring M] [Algebra ℝ M] (w1 : ℝ) (c : ModeA → M) (s : Bool) : orb (ωT w1) c s = aT w1 c s := by
  unfold orb aT
  rw [sum_ModeA]
  refine sum_congr rfl fun x _ => ?_
  have h1 : ∀ s', ωT w1 s (mA x s') = if s' = s then triW w1 x else 0 := fun _ => rfl
  simp only [h1]
  rw [Fintype.sum_eq_single s (fun s' hs => by rw [ite_eq_right hs, zero_smul]), ite_eq_left rfl]

theorem HT_eq (t' U ε0 w1 lam : ℝ) : HT n t' U ε0 w1 lam = Hlit (κT t' U ε0) (ωT w1) (fun _ => lam) := by
  unfold HT Hlit
  have e1 : ∀ B : Blk n, (evB (cc B) (cs B) (κT t' U ε0) : FM n ModeA) = hT (cc B) (cs B) t' U ε0 := fun B => by
    unfold κT hT
    simp only [map_sub, map_add, map_neg, map_smul, map_sum, map_mul, map_one, evB_EE]
  simp only [e1, orbT]
  congr 1
  rw [smul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [smul_comm, ← smul_sum]

def πT : ModeA ≃ ModeA := Equiv.prodCongr rotT (Equiv.refl Bool)
theorem πT_apply (x : Fin 5) (s : Bool) : πT (mA x s) = mA (rotT x) s := rfl

theorem selfDual_T (t' U ε0 : ℝ) : SelfDual (sperm πT (fun _ => 1)) (fun _ => 1) (κT t' U ε0) := by
  unfold κT
  refine SelfDual.sub (SelfDual.add ?_ (SelfDual.smul _ ?_)) (SelfDual.smul _ SelfDual.one)
  · intro 𝓡 _ _ c d hc
    simp only [map_neg, map_sum, map_smul, evB_EE, dual_EE, mul_one, one_smul]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    have l1 : ∑ x, ∑ y, triT t' x y • (c (πT (mA x s)) * d (πT (mA y s))) = ∑ x, ∑ y, triT t' (rotT x) (rotT y) • (d (mA (rotT y) s) * c (mA (rotT x) s)) := by
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases h : x = y
      · subst h; rw [triT_self, triT_self, zero_smul, zero_smul]
      · have h1 : mA (rotT x) s ≠ mA (rotT y) s := fun h' => h (rotT.injective (Prod.mk.inj h').1)
        rw [πT_apply, πT_apply, hc.cd', ite_eq_right h1, zero_sub, triT_rot, smul_neg, neg_smul]
    rw [l1]
    have l2 : ∑ x, ∑ y, triT t' (rotT x) (rotT y) • (d (mA (rotT y) s) * c (mA (rotT x) s)) = ∑ x, ∑ y, triT t' x y • (d (mA y s) * c (mA x s)) := by
      rw [← Equiv.sum_comp rotT (fun x => ∑ y, triT t' x y • (d (mA y s) * c (mA x s)))]
      exact sum_congr rfl fun x _ => Equiv.sum_comp rotT (fun y => triT t' (rotT x) y • (d (mA y s) * c (mA (rotT x) s)))
    rw [l2, sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [triT_symm]
  · intro 𝓡 _ _ c d hc
    simp only [map_sum]
    rw [← Equiv.sum_comp rotT (fun x => evB c d ((EE (mA x true) (mA x true) - (1 / 2 : ℝ) • 1) * (EE (mA x false) (mA x false) - (1 / 2 : ℝ) • 1)))]
    refine sum_congr rfl fun x _ => ?_
    simp only [map_sub, map_smul, map_mul, map_one, evB_EE, dual_n πT (fun _ => 1) hc (fun _ => by norm_num), πT_apply]
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    module

theorem symm_T (t' U ε0 : ℝ) : SymP (κT t' U ε0) := by
  unfold κT
  refine SymP.sub (SymP.add (SymP.neg (SymP.sum _ _ fun s _ => ?_)) (SymP.smul _ (SymP.sum _ _ fun x _ => ?_))) (SymP.one.smul _)
  · intro m _ _ c hc
    simp only [map_sum, map_smul, evB_EE]
    rw [Matrix.IsSymm, transpose_sum, sum_congr rfl fun x _ => transpose_sum _ _, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [transpose_smul, transpose_mul, transpose_transpose, triT_symm]
  · exact ((SymP.nn _).sub (SymP.one.smul _)).mul ((SymP.nn _).sub (SymP.one.smul _))
      (((((ComP.nn _ _).sub (ComP.one.smul _)).symm).sub (ComP.one.smul _)).symm)

theorem num_T (t' U ε0 : ℝ) : ComP NN (κT t' U ε0) := by
  unfold κT
  exact ((ComP.sum _ _ fun s _ => ComP.sum _ _ fun x _ => ComP.sum _ _ fun y _ => (ComP.NN_EE _ _).smul _).neg.add
    ((ComP.sum _ _ fun x _ => ((ComP.NN_EE _ _).sub (ComP.one.smul _)).mul ((ComP.NN_EE _ _).sub (ComP.one.smul _))).smul _)).sub (ComP.one.smul _)

theorem orth_T (w1 : ℝ) (s : Bool) (b : ModeA) : ∑ a, ωT w1 s a * 1 * sperm πT (fun _ => 1) a b = ωT w1 s b := by
  have h : ∀ a, ωT w1 s a * 1 * sperm πT (fun _ => 1) a b = if πT a = b then ωT w1 s b else 0 := fun a => by
    unfold sperm
    split_ifs with h
    · rw [← h, mul_one, mul_one]
      obtain ⟨x, s'⟩ := a
      show (if s' = s then triW w1 x else 0) = if s' = s then triW w1 (rotT x) else 0
      rw [triW_rot]
    · simp
  simp only [h]
  rw [Fintype.sum_eq_single (πT.symm b) (fun a ha => ite_eq_right fun h' => ha (by rw [← h', Equiv.symm_apply_apply]))]
  simp

section Results
variable [NeZero d] (t' U ε0 w1 : ℝ) {lam : ℝ} (hl : 0 ≤ lam)
include hl

/-- **Triangle model, positive temperature** (Theorem 5.1 of pair-order-triangles, `half = true`: exactly `5 L³` electrons). -/
theorem GD_T (half : Bool) {β : ℝ} (hβ : 0 < β) {w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Weight β w) (h : Bnd n → ℝ) :
    0 < trace (Qlit (n := n) (1 : Bil ModeA) half * NormedSpace.exp (-β • HT n t' U ε0 w1 lam)) ∧
    TKm epsB (fun _ => lam) (ψlit (ωT w1)) (fun X => (trace (Qlit (n := n) (1 : Bil ModeA) half * NormedSpace.exp (-β • HT n t' U ε0 w1 lam)))⁻¹
        * trace (Qlit (n := n) (1 : Bil ModeA) half * X)) (HT n t' U ε0 w1 lam) β w h
      ≤ (1 / 2 : ℝ) * wnm (fun _ : Bool ×ₗ Bool => lam) β w * ∑ b, h b ^ 2 := by
  rw [HT_eq]
  have G := Good.of_one (symm_T t' U ε0) (num_T t' U ε0) (ωT w1)
  have hne : (Clit (1 : Bil ModeA) : FM n ModeA) ≠ 0 := by rw [Clit_one]; exact one_ne_zero
  exact ⟨Z_pos (sperm_orth πT (fun _ => by norm_num)) (fun _ => by norm_num) (selfDual_T t' U ε0) SelfDual.one (orth_T w1) (fun _ => hl) G hne half hβ,
    GD_textbook (sperm_orth πT (fun _ => by norm_num)) (fun _ => by norm_num) (selfDual_T t' U ε0) SelfDual.one (orth_T w1) (fun _ => hl) G hne half hβ hw h⟩

/-- **Triangle model, ground states with `5 L³` electrons**; `E(N) ≥ E(5 L³)` for every `N`. -/
theorem ground_T : ∃ (E0 : ℝ) (P0 : FM n ModeA), P0.IsSymm ∧ P0 * P0 = P0 ∧ 0 < trace P0 ∧
    (∀ v, P0 *ᵥ v = v ↔ (∀ ξ, ξ.card ≠ 5 * Fintype.card (Blk n) → v ξ = 0) ∧ HT n t' U ε0 w1 lam *ᵥ v = E0 • v) ∧
    (∀ v, E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (HT n t' U ε0 w1 lam *ᵥ v)) ∧
    ∀ τ : ℝ, 0 < τ → ∀ w : Bool ×ₗ Bool → Bool ×ₗ Bool → ℝ → ℝ → ℝ, Weight τ w → ∀ h : Bnd n → ℝ,
      TKm epsB (fun _ => lam) (ψlit (ωT w1)) (fun X => (trace P0)⁻¹ * trace (P0 * X)) (HT n t' U ε0 w1 lam - E0 • 1) τ w h
        ≤ (1 / 2 : ℝ) * wnm (fun _ : Bool ×ₗ Bool => lam) τ w * ∑ b, h b ^ 2 := by
  have G := Good.of_one (symm_T t' U ε0) (num_T t' U ε0) (ωT w1)
  have hne : (Clit (1 : Bil ModeA) : FM n ModeA) ≠ 0 := by rw [Clit_one]; exact one_ne_zero
  have h := GD_ground (n := n) (sperm_orth πT (fun _ => by norm_num)) (fun _ => by norm_num) (selfDual_T t' U ε0) SelfDual.one (orth_T w1) (fun _ => hl) G hne
  rw [← HT_eq, half_A, Clit_one] at h
  simpa only [one_mulVec, true_and, true_implies] using h

end Results

end PG
