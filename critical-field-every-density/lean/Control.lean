import TwoCopiesMain

/-!
# Control

Four changed statements, each of them false.  The kernel of Lean is asked whether it accepts the proofs of this folder for them; it has to refuse.
For the statements as they are it has to accept.  Three of the changed statements are refuted here: `not_Trace101`, `not_Energy101`, `not_EnergyPot`.
-/

open Matrix Finset Function

namespace TwoCopies

/-- `|M v| ≤ 1.01 |v|` in the place of `|M v| ≤ |v|`. -/
def Con101 (M : Matrix (Fin 2) (Fin 2) ℂ) : Prop := ∀ v : Fin 2 → ℂ, ∑ a, ‖(M *ᵥ v) a‖ ^ 2 ≤ (101 / 100 : ℝ) ^ 2 * ∑ a, ‖v a‖ ^ 2
/-- The partition function with the bound `1.01`: false. -/
def Trace101 : Prop := ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → ℝ)
  (U : B → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, s b ≠ t b) → (∀ b, Con101 (U b)) → ∀ β : ℝ, 0 < β →
  (Matrix.trace (NormedSpace.exp (-(β : ℂ) • K s t μ U))).re ≤ (Matrix.trace (NormedSpace.exp (-(β : ℂ) • K s t μ fun _ => 1))).re
/-- The ground state with the bound `1.01`: false. -/
def Energy101 : Prop := ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → ℝ)
  (U : B → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, s b ≠ t b) → (∀ b, Con101 (U b)) → 2 * E (H s t μ 0) ≤ E (K s t μ U)
/-- Two copies with potentials `μ x a` that may differ in the two copies. -/
noncomputable def K2 {V B : Type} [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → Fin 2 → ℝ)
    (U : B → Matrix (Fin 2) (Fin 2) ℂ) : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ :=
  -∑ b : B, ∑ a : Fin 2, ∑ c : Fin 2, (U b a c • ((S (s b, a))ᴴ * S (t b, c)) + star (U b a c) • ((S (t b, c))ᴴ * S (s b, a)))
    - ∑ x : V, ∑ a : Fin 2, (μ x a : ℂ) • ((S (x, a))ᴴ * S (x, a))
/-- The ground state with different potentials in the two copies: false. -/
def EnergyPot : Prop := ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → Fin 2 → ℝ)
  (U : B → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, s b ≠ t b) → (∀ b, Con (U b)) → E (K2 s t μ fun _ => 1) ≤ E (K2 s t μ U)
/-- The ground state with an attraction `-w n_x n_y` of neighbours inside each copy: false for every `w > 0`, by the example with one bond
in Section 3.2 of the paper (worked out there by hand, not in Lean). -/
def EnergyAtt : Prop := ∀ (V B : Type) [Fintype V] [DecidableEq V] [Fintype B] (s t : B → V) (μ : V → ℝ) (w : ℝ)
  (U : B → Matrix (Fin 2) (Fin 2) ℂ), (∀ b, s b ≠ t b) → (∀ b, Con (U b)) → 0 ≤ w →
  let N := (w : ℂ) • ∑ b : B, ∑ a : Fin 2, (S (s b, a))ᴴ * S (s b, a) * ((S (t b, a))ᴴ * S (t b, a))
  E (K s t μ (fun _ => 1) - N) ≤ E (K s t μ U - N)
theorem con101 : Con101 (((101 / 100 : ℝ) : ℂ) • 1) := fun v => by
  rw [smul_mulVec, one_mulVec, mul_sum]
  refine le_of_eq (sum_congr rfl fun a _ => ?_)
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
theorem not_Energy101 : ¬ Energy101 := by
  intro h
  have h1 := h (Fin 2) Unit s₁ t₁ (fun _ => 0) (fun _ => ((101 / 100 : ℝ) : ℂ) • 1) (fun _ => by simp [s₁, t₁]) fun _ => con101
  rw [E_bond, K_smul] at h1
  obtain ⟨ρ, hρ, h2⟩ := exists_ground (K_herm s₁ t₁ (fun _ => 0) fun _ => 1)
  have h3 := K_herm s₁ t₁ (fun _ => 0) (fun _ => ((101 / 100 : ℝ) : ℂ) • 1)
  rw [K_smul] at h3
  have h4 := E_le_val hρ h3
  rw [map_smul, h2, E_two_bond, smul_eq_mul, Complex.re_ofReal_mul, Complex.ofReal_re] at h4
  linarith
theorem not_Trace101 : ¬ Trace101 := by
  intro h
  have h1 := K_herm s₁ t₁ (fun _ => 0) (fun _ => 1)
  have hE := E_isLeast h1
  rw [eig_set h1] at hE
  obtain ⟨i, hi⟩ := hE.1
  set D : ℝ := ((Fintype.card (Fin 2 × Fin 2 → Bool) : ℕ) : ℝ) with hDd
  have hD : 0 < D := by positivity
  obtain ⟨β, hb⟩ : ∃ β : ℝ, β = 100 * D := ⟨_, rfl⟩
  have hβ : 0 < β := by rw [hb]; linarith
  have h5 := h (Fin 2) Unit s₁ t₁ (fun _ => 0) (fun _ => ((101 / 100 : ℝ) : ℂ) • 1) (fun _ => by simp [s₁, t₁]) (fun _ => con101) β hβ
  have e : -(β : ℂ) • K s₁ t₁ (fun _ => 0) (fun _ => ((101 / 100 : ℝ) : ℂ) • 1) =
      -((β * (101 / 100) : ℝ) : ℂ) • K s₁ t₁ (fun _ => 0) fun _ => 1 := by
    rw [K_smul, smul_smul, neg_mul, ← Complex.ofReal_mul]
  rw [e, trace_exp h1, trace_exp h1, Complex.ofReal_re, Complex.ofReal_re] at h5
  rw [E_two_bond] at hi hE
  have a1 : ∑ j, Real.exp (-(β * h1.eigenvalues j)) ≤ D * Real.exp (β * 2) := by
    calc _ ≤ ∑ _j : Fin 2 × Fin 2 → Bool, Real.exp (β * 2) := sum_le_sum fun j _ =>
          Real.exp_le_exp.2 (by nlinarith [hE.2 ⟨j, rfl⟩])
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]
  have a2 : D * Real.exp (β * 2) < Real.exp (D * 2) * Real.exp (β * 2) := by
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    linarith [Real.add_one_le_exp (D * 2)]
  have a3 : Real.exp (D * 2) * Real.exp (β * 2) = Real.exp (-(β * (101 / 100) * h1.eigenvalues i)) := by
    rw [hi, ← Real.exp_add, hb]; ring_nf
  have a4 : Real.exp (-(β * (101 / 100) * h1.eigenvalues i)) ≤ ∑ j, Real.exp (-(β * (101 / 100) * h1.eigenvalues j)) :=
    single_le_sum (f := fun j => Real.exp (-(β * (101 / 100) * h1.eigenvalues j))) (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
  linarith

section potentials
open scoped ComplexOrder

/-! One bond, the potentials `3/4` and `-3/4`, `U` = exchange of the copies: `E(K(1)) ≥ -2` and `E(K(U)) ≤ -5/2`. -/

/-- The potentials: `3/4` in the copy `0`, `-3/4` in the copy `1`. -/
noncomputable def pm : Fin 2 → Fin 2 → ℝ := fun _ a => if a = 0 then 3 / 4 else -(3 / 4)
abbrev P := Fin 2 × Fin 2
theorem K2_one : K2 s₁ t₁ pm (fun _ => 1) - ((-2 : ℝ) : ℂ) • 1 =
    (7 / 8 : ℂ) • ((S ((0, 0) : P) - S (1, 0)) * (S ((0, 0) : P) - S (1, 0))ᴴ) + (1 / 8 : ℂ) • ((S ((0, 0) : P) - S (1, 0))ᴴ * (S ((0, 0) : P) - S (1, 0))) +
    ((1 / 8 : ℂ) • ((S ((0, 1) : P) - S (1, 1)) * (S ((0, 1) : P) - S (1, 1))ᴴ) + (7 / 8 : ℂ) • ((S ((0, 1) : P) - S (1, 1))ᴴ * (S ((0, 1) : P) - S (1, 1)))) := by
  have e : K2 s₁ t₁ pm (fun _ => 1) = -((S ((0, 0) : P))ᴴ * S (1, 0) + (S ((1, 0) : P))ᴴ * S (0, 0) + ((S ((0, 1) : P))ᴴ * S (1, 1) + (S ((1, 1) : P))ᴴ * S (0, 1)))
      - ((3 / 4 : ℂ) • ((S ((0, 0) : P))ᴴ * S (0, 0)) - (3 / 4 : ℂ) • ((S ((0, 1) : P))ᴴ * S (0, 1)) +
        ((3 / 4 : ℂ) • ((S ((1, 0) : P))ᴴ * S (1, 0)) - (3 / 4 : ℂ) • ((S ((1, 1) : P))ᴴ * S (1, 1)))) := by
    simp only [K2, s₁, t₁, pm, univ_unique, sum_singleton, Fin.sum_univ_two, one_apply_eq, one_apply_ne (zero_ne_one : (0 : Fin 2) ≠ 1),
      one_apply_ne (one_ne_zero : (1 : Fin 2) ≠ 0), star_one, star_zero, one_smul, zero_smul, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0)]
    push_cast
    module
  rw [e]
  simp only [conjTranspose_sub, sub_mul, mul_sub]
  rw [eq_sub_of_add_eq (S_anti ((0, 0) : P)), eq_sub_of_add_eq (S_anti ((1, 0) : P)), eq_sub_of_add_eq (S_anti ((0, 1) : P)), eq_sub_of_add_eq (S_anti ((1, 1) : P)),
    S_comm' (show ((0, 0) : P) ≠ (1, 0) by decide), S_comm' (show ((1, 0) : P) ≠ (0, 0) by decide),
    S_comm' (show ((0, 1) : P) ≠ (1, 1) by decide), S_comm' (show ((1, 1) : P) ≠ (0, 1) by decide)]
  push_cast
  module
theorem K2_herm (U : Unit → Matrix (Fin 2) (Fin 2) ℂ) : (K2 s₁ t₁ pm U).IsHermitian := by
  unfold K2 IsHermitian
  simp only [conjTranspose_sub, conjTranspose_neg, conjTranspose_sum, conjTranspose_add, conjTranspose_smul, conjTranspose_mul,
    conjTranspose_conjTranspose, star_star]
  refine congrArg₂ HSub.hSub (congrArg Neg.neg ?_) ?_
  · refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [add_comm]
  · refine sum_congr rfl fun x _ => sum_congr rfl fun a _ => ?_
    rw [Complex.star_def, Complex.conj_ofReal]
theorem low : -2 ≤ E (K2 s₁ t₁ pm fun _ => 1) := by
  refine le_E (K2_herm _) ?_
  rw [K2_one]
  have p1 : (0 : ℂ) ≤ 7 / 8 := by norm_num [Complex.le_def]
  have p2 : (0 : ℂ) ≤ 1 / 8 := by norm_num [Complex.le_def]
  exact (((posSemidef_self_mul_conjTranspose _).smul p1).add ((posSemidef_conjTranspose_mul_self _).smul p2)).add
    (((posSemidef_self_mul_conjTranspose _).smul p2).add ((posSemidef_conjTranspose_mul_self _).smul p1))
/-- `2` and `1` on a chain of two sites with one boson. -/
def g (p q : Bool) : ℂ := if p = q then 0 else if p = true then 2 else 1
theorem high : E (K2 s₁ t₁ pm fun _ => fl) ≤ -(5 / 2) := by
  have e : K2 s₁ t₁ pm (fun _ => fl) = -((S ((0, 0) : P))ᴴ * S (1, 1) + (S ((1, 1) : P))ᴴ * S (0, 0) + ((S ((0, 1) : P))ᴴ * S (1, 0) + (S ((1, 0) : P))ᴴ * S (0, 1)))
      - ((3 / 4 : ℂ) • ((S ((0, 0) : P))ᴴ * S (0, 0)) - (3 / 4 : ℂ) • ((S ((0, 1) : P))ᴴ * S (0, 1)) +
        ((3 / 4 : ℂ) • ((S ((1, 0) : P))ᴴ * S (1, 0)) - (3 / 4 : ℂ) • ((S ((1, 1) : P))ᴴ * S (1, 1)))) := by
    simp only [K2, s₁, t₁, pm, fl, of_apply, univ_unique, sum_singleton, Fin.sum_univ_two, if_true, if_neg (one_ne_zero : (1 : Fin 2) ≠ 0),
      if_neg (zero_ne_one : (0 : Fin 2) ≠ 1), star_one, star_zero, one_smul, zero_smul]
    push_cast
    module
  let v : (P → Bool) → ℂ := fun σ => g (σ (0, 0)) (σ (1, 1)) * g (σ (1, 0)) (σ (0, 1))
  refine (E_isLeast (K2_herm _)).2 ⟨v, fun h => ?_, ?_⟩
  · have := congrFun h fun p => decide (p.2 = 0)
    simp [v, g] at this
  · rw [e]
    funext σ
    simp only [sub_mulVec, neg_mulVec, add_mulVec, smul_mulVec, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply]
    rw [SHS_act (by decide), SHS_act (by decide), SHS_act (by decide), SHS_act (by decide), number_act, number_act, number_act, number_act]
    rcases h1 : σ (0, 0) <;> rcases h2 : σ (0, 1) <;> rcases h3 : σ (1, 0) <;> rcases h4 : σ (1, 1) <;>
      simp [v, g, h1, h2, h3, h4, update_apply] <;> norm_num
theorem not_EnergyPot : ¬ EnergyPot := fun h => by
  have := h (Fin 2) Unit s₁ t₁ pm (fun _ => fl) (fun _ => by simp [s₁, t₁]) fun _ => con_fl
  linarith [low, high]
end potentials
end TwoCopies

open Lean in
/-- The kernel itself is asked to accept `proof : statement`; the elaborator takes no part. -/
def ask (what : String) (statement proof : Name) : CoreM Unit := do
  let env ← getEnv
  let d := Declaration.thmDecl { name := `controlTest, levelParams := [], type := mkConst statement, value := mkConst proof }
  match env.addDeclCore 0 100000 d none with
  | .ok _ => logInfo m!"{what}: ACCEPTED"
  | .error e => logInfo m!"{what}: REFUSED ({(e.toMessageData {})})"
#eval ask "traces, unchanged" ``TwoCopies.TraceInequality ``TwoCopies.two_copies_trace
#eval ask "energies, unchanged" ``TwoCopies.EnergyInequality ``TwoCopies.two_copies_energy
#eval ask "reference state, unchanged" ``TwoCopies.StateInequality ``TwoCopies.comparison
#eval ask "torus, unchanged" ``TwoCopies.TorusInequality ``TwoCopies.comparison_torus
#eval ask "traces with the bound 1.01" ``TwoCopies.Trace101 ``TwoCopies.two_copies_trace
#eval ask "energies with the bound 1.01" ``TwoCopies.Energy101 ``TwoCopies.two_copies_energy
#eval ask "energies with different potentials" ``TwoCopies.EnergyPot ``TwoCopies.two_copies_energy
#eval ask "energies with attraction" ``TwoCopies.EnergyAtt ``TwoCopies.two_copies_energy
#print axioms TwoCopies.not_Trace101
#print axioms TwoCopies.not_Energy101
#print axioms TwoCopies.not_EnergyPot
