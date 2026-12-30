/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Main
import NoChargedOrder.Check
import NoChargedOrder.Axioms

/-!
# Instances and tests of the statements (written by an AI system that had not written the other files)

1. For every theorem of `Main.lean` a concrete system that satisfies all hypotheses: two sites, hopping `-1`, site energies `-1`, `U = 4`, `J = 1/2`, `β = 1`, and the ground state
   with `m = 1`.
2. The sign of `U` on one site, calculated from the definitions: inequality (1.2) holds there if and only if `U ≥ 0` (`sign_of_U`).
3. The hypotheses of `no_charged_order` are not contradictory: sites without hopping, `U = 1`, `β = 1`, number of sites `→ ∞` (`not_vacuous`).
4. All constants of the package: which of them are axioms or unsafe, and the axioms on which its theorems depend.
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Nat Kronecker Matrix.Norms.L2Operator

namespace NoChargedOrderInstances
open NoChargedOrder

/-! ### 1. The instance -/

def A2 : Matrix (Fin 2) (Fin 2) ℂ := !![-1, -1; -1, -1]
def U2 : Fin 2 → ℝ := fun _ => 4
noncomputable def J2 : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2

theorem attr : Attractive A2 U2 J2 where
  herm := by ext i j; fin_cases i <;> fin_cases j <;> simp [A2]
  U_nonneg _ := by norm_num [U2]
  J_nonneg _ _ := by norm_num [J2]
  J_symm _ _ := rfl

theorem st_eq : IsState A2 U2 J2 (rho 1 A2 U2 J2) := .equilibrium 1 one_pos

theorem st_gr : ∃ ρ, IsState A2 U2 J2 ρ ∧ Tendsto (fun T : ℝ => gsN T 1 A2 U2 J2) atTop (𝓝 ρ) := by
  obtain ⟨Ω, E, _, _, _, _, hl, _⟩ := ground_state attr 1 (by simp)
  exact ⟨_, .ground 1 le_rfl (by simp) _ hl, hl⟩

section
variable {ρ : Matrix (Conf (Fin 2)) (Conf (Fin 2)) ℂ} (hρ : IsState A2 U2 J2 ρ)
include hρ

example : 0 ≤ G ρ 0 1 ∧ G ρ 0 1 ≤ 1 := ⟨(pair_correlation attr hρ 0 1).2.1, (pair_correlation attr hρ 0 1).2.2.1⟩
example : ‖avg ρ ((cE 0 .up)ᴴ * cE 1 .up)‖ ^ 2 ≤ G ρ 0 1 := hubbard_one_electron attr hρ 0 1 .up
example : ‖avg ρ ((cE 0 .up)ᴴ * (cE 1 .dn)ᴴ * cE 0 .dn * cE 1 .up)‖ ^ 2 ≤ G ρ 0 1 * G ρ 1 0 := hubbard_electron_pair attr hρ 0 1 0 1
example : (avg ρ ((b 0)ᴴ * (b 1)ᴴ * b 1 * b 0)).re ≤ 2 * (G ρ 0 0 * G ρ 1 1 + G ρ 0 1 * G ρ 1 0) := (hubbard_quartet attr hρ 0 1 1 0).2.2
/-- Theorem 2.1 with `r = 2`, `k = 2`: the factor is `2! (1 - 0/2) (1 - 1/2) = 1`. -/
theorem inst_groups : (avg ρ ((∑ x : Fin 2, ((1 : ℝ) : ℂ) • b x)ᴴ ^ 2 * (∑ x : Fin 2, ((1 : ℝ) : ℂ) • b x) ^ 2)).re
    ≤ 1 * (avg ρ ((∑ x : Fin 2, ((1 : ℝ) : ℂ) • b x)ᴴ * ∑ x : Fin 2, ((1 : ℝ) : ℂ) • b x)).re ^ 2 := by
  have h := (hubbard_groups attr hρ (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one) 2 (by simp) two_pos 2).2
  refine h.trans (le_of_eq ?_)
  congr 1
  rw [prod_range_succ, prod_range_one]; norm_num [Nat.factorial]
example := hubbard_groups_zeros attr hρ (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one)
example := hubbard_products attr hρ (p := 1) (q := 1) ![0] ![1] ![1] ![0] (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
  (Function.injective_of_subsingleton _) (Function.injective_of_subsingleton _)
example := hubbard_pairs attr hρ (p := 2) ![0, 1] ![1, 0] (by decide) (by decide)
/-- Theorem 2.3 with the regions `{0}`, `{1}`, one up electron, `ε = 1/2` allowed whenever `G(1,0) ≤ 1/2`. -/
theorem inst_local (ε : ℝ) (hε : 0 ≤ ε) (hG : G ρ 1 0 ≤ ε) :
    ‖avg ρ ((cE 1 .up)ᴴ * cE 0 .up)‖ ≤ Cst 1 * ‖cE (0 : Fin 2) .up‖ * ‖cE (1 : Fin 2) .up‖ * Real.sqrt ε ^ 1 := by
  simpa using hubbard_local_operators attr hρ 1 {0} {1} (by simp) (by simp) (by simp) 1 0 (cE 0 .up) (cE 1 .up) (local_c (by simp) _) (local_c (by simp) _)
    (type_c 0).1 (type_c 1).1 ε hε (by simpa using hG)
example (ε : ℝ) (hε : 0 ≤ ε) (hG : G ρ 1 0 ≤ ε) := hubbard_monomials attr hρ [] [1] [] [1] [] [0] [] [0] (by simp) (by simp) (by simp) (by simp) (by simp) (by simp)
  (by simp) (by simp) {0} {1} (by simp) (by simp) (by simp) rfl rfl ε hε (by simpa using hG)
example := (hubbard_order_finite attr hρ 1 1 1 (fun x => {x}) (by simp) (fun z => by simp [Finset.filter_eq]) b (fun x => local_b (by simp)) type_b norm_b).2 (by norm_num)
example := hubbard_form_factor attr hρ (Fin 2) ![1 / 2, -1 / 2] (fun d x => x + d) (fun d => add_left_injective d)
example := hubbard_decay attr hρ (fun _ _ => 1) (Real.exp 1) 1 (Real.exp_pos _).le one_pos
  (fun x y => by rw [div_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero]; exact (pair_correlation attr hρ y x).2.2.1)
  1 {0} {1} (by simp) (by simp) (by simp) 1 (by simp) 1 0 (cE 0 .up) (cE 1 .up) (local_c (by simp) _) (local_c (by simp) _) (type_c 0).1 (type_c 1).1
end

example (ρ) (hl : Tendsto (fun T : ℝ => gsN T 1 A2 U2 J2) atTop (𝓝 ρ)) :=
  hubbard_groups_ground attr 1 le_rfl (by simp) hl (fun _ => 1) (fun _ => 1) (fun _ => zero_le_one) (fun _ => zero_le_one) 1 (by simp) one_pos 2

/-! ### 2. One site: the sign of `U` -/

theorem ham_diag {Λ : Type} [LinearOrder Λ] [Fintype Λ] (U : Λ → ℝ) :
    Ham (0 : Matrix Λ Λ ℂ) U (fun _ _ => 0) = diagonal fun S : Conf Λ => -∑ x, (U x : ℂ) * if x ∈ S.1 ∧ x ∈ S.2 then 1 else 0 := by
  have h : ∀ x : Λ, (U x : ℂ) • (num x .up * num x .dn) = diagonal fun S : Conf Λ => (U x : ℂ) * if x ∈ S.1 ∧ x ∈ S.2 then 1 else 0 := fun x => by
    rw [num_diag, num_diag, diagonal_mul_diagonal, ← diagonal_smul]; congr 1; ext S
    by_cases h1 : x ∈ S.1 <;> by_cases h2 : x ∈ S.2 <;> simp [h1, h2]
  rw [Ham]; simp only [h]
  ext S T
  by_cases hST : S = T
  · subst hST; simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, diagonal_apply_ne _ hST]

theorem rho_diag {Λ : Type} [LinearOrder Λ] [Fintype Λ] (β : ℝ) (U : Λ → ℝ) :
    rho β (0 : Matrix Λ Λ ℂ) U (fun _ _ => 0) = diagonal fun S : Conf Λ => Complex.exp (β * ∑ x, (U x : ℂ) * if x ∈ S.1 ∧ x ∈ S.2 then 1 else 0) := by
  have e : -((β : ℂ) • diagonal fun S : Conf Λ => -∑ x, (U x : ℂ) * if x ∈ S.1 ∧ x ∈ S.2 then 1 else 0)
      = diagonal fun S : Conf Λ => (β : ℂ) * ∑ x, (U x : ℂ) * if x ∈ S.1 ∧ x ∈ S.2 then 1 else 0 := by
    ext S T
    by_cases hST : S = T
    · subst hST; simp only [Matrix.neg_apply, Matrix.smul_apply, diagonal_apply_eq, smul_eq_mul]; ring
    · simp only [Matrix.neg_apply, Matrix.smul_apply, diagonal_apply_ne _ hST, smul_zero, neg_zero]
  rw [rho, ham_diag, e, Matrix.exp_diagonal]
  congr 1; funext S
  exact (Pi.coe_exp _ _).trans (congrFun Complex.exp_eq_exp_ℂ _).symm

theorem four_conf (f : Conf (Fin 1) → ℂ) : ∑ S, f S = f (∅, ∅) + f (∅, {0}) + f ({0}, ∅) + f ({0}, {0}) := by
  have h : (univ : Finset (Conf (Fin 1))) = {(∅, ∅), (∅, {0}), ({0}, ∅), ({0}, {0})} := by decide
  rw [h, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]; ring

/-- `⟨n_↑ n_↓⟩ = e^U / (3 + e^U)`: attraction (`U > 0`) puts two electrons on the site. -/
theorem one_site_G (u : ℝ) : G (rho 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => u) (fun _ _ => 0)) 0 0 = Real.exp u / (3 + Real.exp u) := by
  have e : avg (rho 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => u) (fun _ _ => 0)) ((b 0)ᴴ * b 0) = ((Real.exp u / (3 + Real.exp u) : ℝ) : ℂ) := by
    rw [avg, ← num_num, num_diag, num_diag, rho_diag, diagonal_mul_diagonal, diagonal_mul_diagonal, trace_diagonal, trace_diagonal, four_conf, four_conf]
    simp; ring
  rw [G, e, Complex.ofReal_re]

theorem one_site_n (u : ℝ) : avg (rho 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => u) (fun _ _ => 0)) ((cE 0 .up)ᴴ * cE 0 .up) = (((1 + Real.exp u) / (3 + Real.exp u) : ℝ) : ℂ) := by
  have h := num_diag (0 : Fin 1) .up
  rw [num] at h
  rw [avg, h, rho_diag, diagonal_mul_diagonal, trace_diagonal, trace_diagonal, four_conf, four_conf]
  simp; ring

/-- **The inequality (1.2) on one site holds exactly for `U ≥ 0`.**  So the wrong sign of `U` makes the theorem false. -/
theorem sign_of_U (u : ℝ) : ‖avg (rho 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => u) (fun _ _ => 0)) ((cE 0 .up)ᴴ * cE 0 .up)‖ ^ 2
    ≤ G (rho 1 (0 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ => u) (fun _ _ => 0)) 0 0 ↔ 0 ≤ u := by
  have h0 := Real.exp_pos u
  rw [one_site_n, one_site_G, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, div_le_div_iff₀ (by positivity) (by positivity), ← Real.one_le_exp_iff]
  constructor
  · intro h
    have h1 : (1 + Real.exp u) ^ 2 ≤ Real.exp u * (3 + Real.exp u) := by
      have h2 : (1 + Real.exp u) ^ 2 * (3 + Real.exp u) ≤ (Real.exp u * (3 + Real.exp u)) * (3 + Real.exp u) := by nlinarith
      exact le_of_mul_le_mul_right h2 (by positivity)
    nlinarith
  · intro h
    have h1 : (1 + Real.exp u) ^ 2 ≤ Real.exp u * (3 + Real.exp u) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 3 + Real.exp u)]

/-! ### 3. The hypotheses of `no_charged_order` are not contradictory -/

theorem hop_diag_zero {Λ : Type} [LinearOrder Λ] [Fintype Λ] {x y : Λ} (h : x ≠ y) (S : Finset Λ) : (fc y * fa x) S S = 0 := by
  rw [Matrix.mul_apply]
  refine sum_eq_zero fun R _ => ?_
  simp only [fc, fa, of_apply]
  split_ifs with h1 h2
  · obtain ⟨h3, h4⟩ := h1
    obtain ⟨h5, h6⟩ := h2
    exact absurd (by rw [h4]; exact mem_insert_self y R : y ∈ S) fun h7 => h3 (by rw [h6]; exact mem_erase.2 ⟨h.symm, h7⟩)
  all_goals simp

theorem G_off {Λ : Type} [LinearOrder Λ] [Fintype Λ] (β : ℝ) (U : Λ → ℝ) {x y : Λ} (h : x ≠ y) : G (rho β (0 : Matrix Λ Λ ℂ) U (fun _ _ => 0)) y x = 0 := by
  have t : trace (rho β (0 : Matrix Λ Λ ℂ) U (fun _ _ => 0) * ((b y)ᴴ * b x)) = 0 := by
    rw [rho_diag, ← pc_dE, ← pa_cE, pcpa_eq]
    refine sum_eq_zero fun S _ => ?_
    rw [diag_apply, diagonal_mul, kroneckerMap_apply, hop_diag_zero h, zero_mul, mul_zero]
  rw [G, avg, t, zero_div, Complex.zero_re]

abbrev L (n : ℕ) : Type := Fin (n + 1)

theorem attr0 (n : ℕ) : Attractive (0 : Matrix (L n) (L n) ℂ) (fun _ => 1) (fun _ _ => 0) where
  herm := by simp [IsHermitian]
  U_nonneg _ := zero_le_one
  J_nonneg _ _ := le_rfl
  J_symm _ _ := rfl

theorem no_pairs : Tendsto (fun n => (∑ x, ∑ y, G (rho 1 (0 : Matrix (L n) (L n) ℂ) (fun _ => 1) (fun _ _ => 0)) y x) / (Fintype.card (L n) : ℝ) ^ 2) atTop (𝓝 0) := by
  have key : ∀ n, 0 ≤ (∑ x, ∑ y, G (rho 1 (0 : Matrix (L n) (L n) ℂ) (fun _ => 1) (fun _ _ => 0)) y x) / (Fintype.card (L n) : ℝ) ^ 2 ∧
      (∑ x, ∑ y, G (rho 1 (0 : Matrix (L n) (L n) ℂ) (fun _ => 1) (fun _ _ => 0)) y x) / (Fintype.card (L n) : ℝ) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    have p := fun y x : L n => pair_correlation (attr0 n) (.equilibrium 1 one_pos) y x
    have h1 : ∑ x, ∑ y, G (rho 1 (0 : Matrix (L n) (L n) ℂ) (fun _ => 1) (fun _ _ => 0)) y x ≤ (n : ℝ) + 1 := by
      calc _ ≤ ∑ _x : L n, (1 : ℝ) := by
            refine sum_le_sum fun x _ => ?_
            rw [sum_eq_single x (fun y _ hy => G_off 1 _ hy.symm) (by simp)]
            exact (p x x).2.2.1
        _ = _ := by simp
    refine ⟨div_nonneg (sum_nonneg fun x _ => sum_nonneg fun y _ => (p y x).2.1) (by positivity), ?_⟩
    have h2 : (Fintype.card (L n) : ℝ) = (n : ℝ) + 1 := by simp
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [(by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (key n).1) (fun n => (key n).2)

/-- All hypotheses of `no_charged_order` hold here; the conclusion for one electron, for quartets and for `d`-wave like pairs. -/
theorem not_vacuous : Tendsto (fun n => (∑ x : L n, ∑ y : L n, ‖avg (rho 1 (0 : Matrix (L n) (L n) ℂ) (fun _ => 1) (fun _ _ => 0)) ((cE y .up)ᴴ * cE x .up)‖)
    / (Fintype.card (L n) : ℝ) ^ 2) atTop (𝓝 0) :=
  no_charged_order L (fun _ => 0) (fun _ _ => 1) (fun _ _ _ => 0) attr0 _ (fun _ => .equilibrium 1 one_pos)
    (by simpa using tendsto_add_atTop_nat 1) no_pairs 1 1 0 (by simp) (fun _ x => {x}) (by simp) (fun n z => by simp [Finset.filter_eq])
    (fun _ x => cE x .up) (fun _ x => local_c (by simp) _) (fun _ x => (type_c x).1) (fun _ x => norm_c x _)
example := no_quartet_order L (fun _ => 0) (fun _ _ => 1) (fun _ _ _ => 0) attr0 _ (fun _ => .equilibrium 1 one_pos)
    (by simpa using tendsto_add_atTop_nat 1) no_pairs (fun _ x => x + 1) (fun _ => add_left_injective 1)
example := no_triplet_order L (fun _ => 0) (fun _ _ => 1) (fun _ _ _ => 0) attr0 _ (fun _ => .equilibrium 1 one_pos)
    (by simpa using tendsto_add_atTop_nat 1) no_pairs (fun _ x => x + 1) (fun _ => add_left_injective 1)
example := no_shaped_pair_order L (fun _ => 0) (fun _ _ => 1) (fun _ _ _ => 0) attr0 _ (fun _ => .equilibrium 1 one_pos)
    (by simpa using tendsto_add_atTop_nat 1) no_pairs (Fin 4) ![1 / 4, 1 / 4, -1 / 4, -1 / 4] (by simp [Fin.sum_univ_four]; norm_num) (fun n i x => x + Fin.ofNat (n + 1) i.val)
    (fun _ i => add_left_injective _)

end NoChargedOrderInstances

/-! ### 4. All constants of the package -/

open Lean in
def deps (ci : ConstantInfo) : Array Name := ci.type.getUsedConstants ++ (match ci with
  | .thmInfo v => v.value.getUsedConstants
  | .defnInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | .inductInfo v => v.ctors.toArray
  | .recInfo v => v.all.toArray
  | _ => #[])

open Lean in
partial def reach (env : Environment) (todo : Array Name) (seen : Std.HashSet Name) (ax : Array Name) : Std.HashSet Name × Array Name := Id.run do
  let mut todo := todo; let mut seen := seen; let mut ax := ax
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => ax := ax.push (`MISSING ++ n)
    | some ci =>
      if ci matches .axiomInfo _ then ax := ax.push n
      for d in deps ci do if !seen.contains d then todo := todo.push d
  return (seen, ax)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut own : Array Name := #[]; let mut odd : Array Name := #[]; let mut inst : Array Name := #[]; let mut thms : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless m.getRoot == `NoChargedOrder do continue
    own := own.push n
    if ci matches .thmInfo _ then thms := thms.push n
    if (ci matches .axiomInfo _) || (ci matches .opaqueInfo _) || ci.isUnsafe || ci.isPartial then odd := odd.push n
    if Meta.isInstanceCore env n then inst := inst.push n
  let (seen, ax) := reach env thms {} #[]
  logInfo m!"constants of the package {own.size}, theorems among them {thms.size}; instances: {inst}"
  logInfo m!"axioms, opaque, unsafe or partial constants of the package: {odd}; those that a theorem of the package uses: {odd.filter (seen.contains ·)}"
  logInfo m!"constants on which the theorems of the package depend: {seen.size}; axioms among them: {ax}"

#print axioms NoChargedOrderInstances.not_vacuous
#print axioms NoChargedOrderInstances.sign_of_U
#print axioms NoChargedOrderInstances.inst_groups
#print axioms NoChargedOrderInstances.st_gr
