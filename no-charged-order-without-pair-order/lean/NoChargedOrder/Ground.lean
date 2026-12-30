/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Extract
import NoChargedOrder.Order

/-!
# States with a fixed equal number of up and down electrons

`gs T m A U J = e^{-TH} (B*)^m |0⟩⟨0| B^m e^{-TH}`, `B = ∑ b_x`: the density of the vector `e^{-TH} (B*)^m |0⟩` with `m` up and `m` down electrons.
`gs_pairState`: it has all the properties `PairState`.  The step from the sources `e^{z B*}`, `e^{z' B}` to the powers is `extract`.
`PairState.lim`: the properties pass to limits, in particular to the ground state that is reached for `T → ∞`.
-/

open Matrix Finset NormedSpace Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder Matrix.Norms.Operator Nat

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-- The projection on the state without electrons. -/
def P0 : Matrix (Conf Λ) (Conf Λ) ℂ := diagonal fun S => if S = (∅, ∅) then 1 else 0

/-- `e^{-TH} (B*)^m |0⟩⟨0| B^m e^{-TH}`, `B = ∑ b_x`. -/
noncomputable def gs (T : ℝ) (m : ℕ) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) : Matrix (Conf Λ) (Conf Λ) ℂ :=
  rho T A U J * (∑ x, b x)ᴴ ^ m * P0 * (∑ x, b x) ^ m * rho T A U J

theorem sum_b : (∑ x : Λ, b x) = An 1 := by simp [An_eq]

theorem P0_mul : (P0 : Matrix (Conf Λ) (Conf Λ) ℂ) * P0 = P0 := by
  rw [P0, diagonal_mul_diagonal]; congr 1; ext S; split_ifs <;> simp

theorem P0_star : (P0 : Matrix (Conf Λ) (Conf Λ) ℂ)ᴴ = P0 := by
  rw [P0, diagonal_conjTranspose]; congr 1; ext S; simp only [Pi.star_apply]; split_ifs <;> simp

theorem Cr_star (f : Λ → ℝ) : (Cr f)ᴴ = An f := by rw [← An_star, conjTranspose_conjTranspose]

theorem Gn_P0 : Gn * (P0 : Matrix (Conf Λ) (Conf Λ) ℂ) = (1 : ℂ) • (P0 * Gn) := by
  rw [one_smul, Gn, P0, diagonal_mul_diagonal, diagonal_mul_diagonal]; congr 1; ext S; ring

theorem gs_eq (T : ℝ) (m : ℕ) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) :
    gs T m A U J = rho T A U J * (Cr 1 ^ m * P0 * An 1 ^ m) * rho T A U J := by
  rw [gs, sum_b, An_star]; simp only [mul_assoc]

/-! ### The vacuum as a word -/

/-- Sums of words with `k` creation and `l` annihilation operators. -/
def WW (k l : ℕ) (X : Matrix (Conf Λ) (Conf Λ) ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (L : ι → Word Λ), (∀ i, nc (L i) = k ∧ na (L i) = l) ∧ X = ∑ i, w2 (L i)

theorem WW.mul {k l k' l' : ℕ} {X Y : Matrix (Conf Λ) (Conf Λ) ℂ} (hX : WW k l X) (hY : WW k' l' Y) : WW (k + k') (l + l') (X * Y) := by
  obtain ⟨ι, _, L, hL, rfl⟩ := hX
  obtain ⟨κ, _, M, hM, rfl⟩ := hY
  refine ⟨ι × κ, inferInstance, fun i => L i.1 ++ M i.2, fun i => ?_, ?_⟩
  · have h1 := hL i.1
    have h2 := hM i.2
    have e1 : nc (L i.1 ++ M i.2) = nc (L i.1) + nc (M i.2) := by simp [nc]
    have e2 : na (L i.1 ++ M i.2) = na (L i.1) + na (M i.2) := by simp [na]
    exact ⟨by rw [e1, h1.1, h2.1], by rw [e2, h1.2, h2.2]⟩
  · rw [Fintype.sum_prod_type, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [w2]

theorem WW.one : WW 0 0 (1 : Matrix (Conf Λ) (Conf Λ) ℂ) := ⟨Unit, inferInstance, fun _ => [], fun _ => ⟨rfl, rfl⟩, by simp [w2]⟩

theorem WW_Cr (m : ℕ) : WW m 0 ((Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact WW.one
  | succ m ih =>
    have h1 : WW 1 0 (Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) :=
      ⟨Λ, inferInstance, fun x => [(x, true)], fun _ => ⟨rfl, rfl⟩, by rw [Cr_eq]; exact sum_congr rfl fun x _ => by simp [w2, pc_dE]⟩
    rw [pow_succ]; exact ih.mul h1

theorem WW_An (m : ℕ) : WW 0 m ((An 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact WW.one
  | succ m ih =>
    have h1 : WW 0 1 (An 1 : Matrix (Conf Λ) (Conf Λ) ℂ) :=
      ⟨Λ, inferInstance, fun x => [(x, false)], fun _ => ⟨rfl, rfl⟩, by rw [An_eq]; exact sum_congr rfl fun x _ => by simp [w2, pa_cE]⟩
    rw [pow_succ]; exact ih.mul h1

/-- `b_x b*_x` for all sites of a list. -/
def vacw (l : List Λ) : Word Λ := l.flatMap fun x => [(x, false), (x, true)]

theorem vacw_eq (l : List Λ) : w2 (vacw l) = diagonal fun S : Conf Λ => if ∀ x ∈ l, x ∉ S.1 ∧ x ∉ S.2 then (1 : ℂ) else 0 := by
  induction l with
  | nil => simp [vacw, w2]
  | cons x l ih =>
    have h1 : w2 (vacw (x :: l)) = w2 [(x, false), (x, true)] * w2 (vacw l) := by simp [vacw, w2, mul_assoc]
    have h2 : fa x * fc x = diagonal fun S : Finset Λ => if x ∈ S then (0 : ℂ) else 1 := by
      have := fa_fc x x
      rw [if_pos rfl] at this
      rw [eq_sub_of_add_eq this, fc_fa_diag, ← diagonal_one, diagonal_sub]
      congr 1; ext S; split_ifs <;> simp
    have h3 : w1 [(x, false), (x, true)] = fa x * fc x := by simp [w1]
    rw [h1, ih, word_eq _ rfl, h3, h2, diagonal_kronecker_diagonal, diagonal_mul_diagonal]
    congr 1; ext S
    by_cases a : x ∈ S.1 <;> by_cases c : x ∈ S.2 <;> simp [a, c]

theorem P0_word : (P0 : Matrix (Conf Λ) (Conf Λ) ℂ) = w2 (vacw univ.toList) := by
  rw [vacw_eq, P0]
  congr 1; ext S
  have : S = (∅, ∅) ↔ ∀ x ∈ (univ : Finset Λ).toList, x ∉ S.1 ∧ x ∉ S.2 := by
    simp only [mem_toList, mem_univ, forall_true_left, Prod.ext_iff, eq_empty_iff_forall_notMem]
    exact forall_and.symm
  simp only [this]

theorem WW_P0 : ∃ k, WW k k (P0 : Matrix (Conf Λ) (Conf Λ) ℂ) := by
  refine ⟨nc (vacw (univ : Finset Λ).toList), Unit, inferInstance, fun _ => vacw univ.toList, fun _ => ⟨rfl, ?_⟩, by simp [P0_word]⟩
  generalize (univ : Finset Λ).toList = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    have e1 : nc (vacw (x :: l)) = 1 + nc (vacw l) := by simp [vacw, nc]
    have e2 : na (vacw (x :: l)) = 1 + na (vacw l) := by simp [vacw, na]
    rw [e1, e2, ih]

theorem WW.mir {k : ℕ} {X : Matrix (Conf Λ) (Conf Λ) ℂ} (h : WW k k X) : Mir X := by
  obtain ⟨ι, _, L, hL, rfl⟩ := h
  exact ⟨ι, inferInstance, fun i => w1 (L i), sum_congr rfl fun i _ => by rw [w1_real, word_eq _ ((hL i).1.trans (hL i).2.symm)]⟩

/-! ### The vectors are not zero -/

theorem An1_nil : (An 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ (Fintype.card Λ + 1) = 0 := An_pow_zero 1 univ (by simp) _ (by simp)
theorem An_nil (f : Λ → ℝ) : (An f) ^ (Fintype.card Λ + 1) = 0 := An_pow_zero f univ (by simp) _ (by simp)
theorem Cr_nil (f : Λ → ℝ) : (Cr f) ^ (Fintype.card Λ + 1) = 0 := Cr_pow_zero f univ (by simp) _ (by simp)

theorem pairs_ne (m : ℕ) (hm : m ≤ Fintype.card Λ) : (Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ m * P0 ≠ 0 := by
  intro h0
  have h1 : (Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ Fintype.card Λ * P0 = 0 := by
    rw [show Fintype.card Λ = (Fintype.card Λ - m) + m by omega, pow_add, mul_assoc, h0, mul_zero]
  set l := (univ : Finset Λ).toList with hl
  have hlen : l.length = Fintype.card Λ := by rw [hl, length_toList, card_univ]
  have h2 := sum_pow_card (pc (dE : Λ → _)) (pc_comm car) (pc_sq car) (fun _ => (1 : ℂ)) l (nodup_toList _)
  have h3 : ∑ x ∈ l.toFinset, (1 : ℂ) • pc (dE : Λ → _) x = Cr 1 := by
    rw [hl, toList_toFinset, Cr_eq]; exact sum_congr rfl fun x _ => by simp [pc_dE]
  rw [h3, hlen] at h2
  have h4 : (l.map (pc (dE : Λ → _))).prod = w2 (l.map fun x => (x, true)) := by rw [w2, List.map_map]; congr 1
  rw [h2, h4, word_gen, smul_smul, smul_mul_assoc] at h1
  have h5 := congrFun (congrFun h1 (univ, univ)) (∅, ∅)
  have h6 : w1 (l.map fun x => (x, true)) = lc l := by rw [w1, List.map_map, lc]; congr 1
  have h7 : ‖lc l univ ∅‖ = 1 := by
    have := (mm_facts (univ : Finset Λ) ∅ univ ∅).2.2
    simpa [mm, la] using this
  have h8 : ∀ (X : Matrix (Finset Λ) (Finset Λ) ℂ) (k : ℕ) (S T : Finset Λ), ‖((par : Matrix (Finset Λ) (Finset Λ) ℂ) ^ k * X) S T‖ = ‖X S T‖ := fun X k S T => by
    rw [par, diagonal_pow, diagonal_mul]; simp
  rw [Matrix.smul_apply, P0, mul_diagonal, if_pos rfl, mul_one, kroneckerMap_apply, h6, Matrix.zero_apply, smul_eq_mul] at h5
  have h9 := (mul_eq_zero.1 h5).resolve_left (by simp [Nat.factorial_ne_zero])
  have h10 := congrArg norm h9
  rw [norm_mul, norm_zero] at h10
  dsimp only at h10
  rw [h8, h7] at h10
  norm_num at h10

section
variable {A : Matrix Λ Λ ℂ} {U : Λ → ℝ} {J : Λ → Λ → ℝ} (h : Attractive A U J) {T : ℝ} (hT : 0 < T)

theorem rho_unit (T : ℝ) (A : Matrix Λ Λ ℂ) (U : Λ → ℝ) (J : Λ → Λ → ℝ) (X : Matrix (Conf Λ) (Conf Λ) ℂ) (hX : rho T A U J * X = 0) : X = 0 := by
  have h1 := exp_neg_mul_exp (-((T : ℂ) • Ham A U J))
  calc X = exp (-(-((T : ℂ) • Ham A U J))) * rho T A U J * X := by rw [rho, h1, one_mul]
    _ = 0 := by rw [mul_assoc, hX, mul_zero]

include h in
theorem rho_star : (rho T A U J)ᴴ = rho T A U J := by
  rw [rho, ← Matrix.exp_conjTranspose, conjTranspose_neg, conjTranspose_smul, Ham_herm h]; simp

include h in
theorem gs_root (m : ℕ) : gs T m A U J = (rho T A U J * (Cr 1 ^ m * P0)) * (rho T A U J * (Cr 1 ^ m * P0))ᴴ := by
  rw [gs_eq, conjTranspose_mul, conjTranspose_mul, conjTranspose_pow, P0_star, Cr_star, rho_star h]
  calc _ = rho T A U J * (Cr 1 ^ m * (P0 * P0) * An 1 ^ m) * rho T A U J := by rw [P0_mul]
    _ = _ := by simp only [mul_assoc]

include h in
theorem gs_trace (m : ℕ) (hm : m ≤ Fintype.card Λ) : 0 < trace (gs T m A U J) := by
  rw [gs_root h]
  refine lt_of_le_of_ne (posSemidef_self_mul_conjTranspose _).trace_nonneg fun h0 => ?_
  have h1 := trace_mul_conjTranspose_self_eq_zero_iff.1 h0.symm
  exact pairs_ne m hm (rho_unit T A U J _ h1)

include h in
theorem gs_trace_real (m : ℕ) : trace (gs T m A U J) = ((trace (gs T m A U J)).re : ℂ) ∧ 0 ≤ (trace (gs T m A U J)).re := by
  have h1 : 0 ≤ trace (gs T m A U J) := by rw [gs_root h]; exact (posSemidef_self_mul_conjTranspose _).trace_nonneg
  rw [Complex.le_def] at h1
  simp only [Complex.zero_re, Complex.zero_im] at h1
  exact ⟨by apply Complex.ext <;> simp [← h1.2], h1.1⟩

/-- Only equal powers of creation and annihilation operators give a contribution. -/
theorem gs_ref (i l : ℕ) : trace (rho T A U J * (Cr 1 ^ i * P0 * An 1 ^ l) * rho T A U J) = if i = l then trace (gs T i A U J) else 0 := by
  split_ifs with hil
  · subst hil; rw [gs_eq]
  · rw [trace_mul_comm, ← mul_assoc]
    refine trace_scale ((Gn_rho T A U J).mul_right (Gn_rho T A U J)) _ ((2 : ℂ) ^ i * (2⁻¹ : ℂ) ^ l) (by positivity) (two_pow_ne _ _ hil) ?_
    have := scale_mul (scale_mul (scale_pow (Gn_Cr (1 : Λ → ℝ)) i) Gn_P0) (scale_pow (Gn_An (1 : Λ → ℝ)) l)
    rw [this, mul_one]

include h hT in
theorem gs_mp (m : ℕ) : MP (gs T m A U J) := by
  obtain ⟨k, hk⟩ := WW_P0 (Λ := Λ)
  have h1 : Mir ((Cr 1 : Matrix (Conf Λ) (Conf Λ) ℂ) ^ m * P0 * An 1 ^ m) := by
    have := ((WW_Cr m).mul hk).mul (WW_An m)
    rw [zero_add, add_zero, add_comm k m] at this
    exact this.mir
  have hl := rho_limit T hT A U J
  rw [gs_eq]
  exact MP.lim (Eventually.of_forall fun N => (((((slice_mir h _ (by positivity)).pow _).mul h1).mul ((slice_mir h (T / ((N : ℝ) + 1)) (by positivity)).pow _))).mp)
    ((hl.mul_const _).mul hl)

theorem gs_cons (m : ℕ) : Commute Gn (gs T m A U J) := by
  have hr : Gn * rho T A U J = (1 : ℂ) • (rho T A U J * Gn) := by rw [one_smul]; exact (Gn_rho T A U J).eq
  have := scale_mul (scale_mul hr (scale_mul (scale_mul (scale_pow (Gn_Cr (1 : Λ → ℝ)) m) Gn_P0) (scale_pow (Gn_An (1 : Λ → ℝ)) m))) hr
  rw [← gs_eq] at this
  have e : (1 : ℂ) * ((2 : ℂ) ^ m * 1 * (2⁻¹ : ℂ) ^ m) * 1 = 1 := by rw [one_mul, mul_one, mul_one, ← mul_pow]; norm_num
  rw [e, one_smul] at this
  exact this

/-! ### Zeros -/

/-- The operators `N_i` of the sources. -/
def N4 (f g f' g' : Λ → ℝ) : Fin 4 → Matrix (Conf Λ) (Conf Λ) ℂ := ![Cr f, An g, Cr f', An g']
def N5 (f g f' g' : Λ → ℝ) : Fin 5 → Matrix (Conf Λ) (Conf Λ) ℂ := ![An 1, Cr f, An g, Cr f', An g']
def M4 (X : Matrix (Conf Λ) (Conf Λ) ℂ) : Fin 4 → Matrix (Conf Λ) (Conf Λ) ℂ := ![X, 1, 1, 1]
def M5 (Q X : Matrix (Conf Λ) (Conf Λ) ℂ) : Fin 5 → Matrix (Conf Λ) (Conf Λ) ℂ := ![Q, X, 1, 1, 1]

theorem prodE4 (X : Matrix (Conf Λ) (Conf Λ) ℂ) (f g f' g' : Λ → ℝ) (u : Fin 4 → ℂ) :
    prodE 4 (M4 X) (N4 f g f' g') u = X * (exp (u 0 • Cr f) * (exp (u 1 • An g) * (exp (u 2 • Cr f') * exp (u 3 • An g')))) := by
  simp only [prodE, M4, N4, Matrix.cons_val_zero, Matrix.cons_val_succ, one_mul, mul_one, mul_assoc]
  rfl

theorem prodE5 (Q X : Matrix (Conf Λ) (Conf Λ) ℂ) (f g f' g' : Λ → ℝ) (u : Fin 5 → ℂ) :
    prodE 5 (M5 Q X) (N5 f g f' g') u = Q * exp (u 0 • An 1) * prodE 4 (M4 X) (N4 f g f' g') (fun i => u i.succ) := rfl

theorem N4_nil (f g f' g' : Λ → ℝ) (i : Fin 4) : N4 f g f' g' i ^ (Fintype.card Λ + 1) = 0 := by
  fin_cases i
  exacts [Cr_nil f, An_nil g, Cr_nil f', An_nil g']

theorem N5_nil (f g f' g' : Λ → ℝ) (i : Fin 5) : N5 f g f' g' i ^ (Fintype.card Λ + 1) = 0 := by
  fin_cases i
  exacts [An1_nil, Cr_nil f, An_nil g, Cr_nil f', An_nil g']

theorem vac_limit : Tendsto (fun s : ℝ => exp (-((s : ℂ) • kin cE dE (1 : Matrix Λ Λ ℂ)))) atTop (𝓝 (P0 : Matrix (Conf Λ) (Conf Λ) ℂ)) := by
  have h1 : kin cE dE (1 : Matrix Λ Λ ℂ) = diagonal fun S : Conf Λ => ((S.1.card + S.2.card : ℕ) : ℂ) := by
    have e : (1 : Matrix Λ Λ ℂ).map conj = 1 := Matrix.map_one _ (map_zero _) (map_one _)
    rw [kin_eq, e, ← Nop_hop, ← Nop_hop, Nop_eq, Nop_eq, diagonal_add]
    congr 1; ext S; push_cast; rfl
  have h2 : ∀ s : ℝ, exp (-((s : ℂ) • kin cE dE (1 : Matrix Λ Λ ℂ))) = diagonal fun S : Conf Λ => ((Real.exp (-(s * ((S.1.card + S.2.card : ℕ) : ℝ))) : ℝ) : ℂ) := by
    intro s
    rw [h1, ← diagonal_smul, diagonal_neg, Matrix.exp_diagonal]
    congr 1; ext S
    rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]; simp
  simp only [h2]
  refine tendsto_pi_nhds.2 fun S => tendsto_pi_nhds.2 fun S' => ?_
  by_cases hS : S = S'
  · subst hS
    simp only [diagonal_apply_eq, P0]
    split_ifs with h0
    · subst h0; simp
    · have hn : 0 < ((S.1.card + S.2.card : ℕ) : ℝ) := by
        have : 0 < S.1.card + S.2.card := by
          by_contra hc
          have h3 : S.1.card = 0 := by omega
          have h4 : S.2.card = 0 := by omega
          exact h0 (Prod.ext (card_eq_zero.1 h3) (card_eq_zero.1 h4))
        exact_mod_cast this
      have h3 : Tendsto (fun s : ℝ => Real.exp (-(s * ((S.1.card + S.2.card : ℕ) : ℝ)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hn)
      exact_mod_cast (Complex.continuous_ofReal.tendsto 0).comp h3
  · simp only [P0, diagonal_apply_ne _ hS]; exact tendsto_const_nhds

variable (f g f' g' : Λ → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hf' : ∀ x, 0 ≤ f' x) (hg' : ∀ x, 0 ≤ g' x)
include h hT hf hg hf' hg'

/-- The comparison for the trace with sources for the numbers of pairs. -/
theorem cmp_start : Cmp (Fintype.card Λ) (Psi (rho T A U J) (Cr 1) (M5 P0 (rho T A U J)) (N5 f g f' g') 0) := by
  -- the four limits
  have good : ∀ (z : ℂ) (f : Λ → ℝ), 0 < z.re → (∀ x, 0 ≤ f x) → Good cE dE (exp (z • An f)) := fun z f hz hf => by
    rw [smul_An]; exact good_ann car _ fun x => by simpa using mul_nonneg hz.le (hf x)
  have good' : ∀ (z : ℂ) (f : Λ → ℝ), 0 < z.re → (∀ x, 0 ≤ f x) → Good cE dE (exp (z • Cr f)) := fun z f hz hf => by
    rw [smul_Cr]; exact good_cre car _ fun x => by simpa using mul_nonneg hz.le (hf x)
  have one0 : ∀ x : Λ, (0 : ℝ) ≤ (1 : Λ → ℝ) x := fun _ => zero_le_one
  set S : ℝ → Matrix (Conf Λ) (Conf Λ) ℂ := fun e => exp (cre (dE : Λ → _) fun _ => (e : ℂ)) * exp (ann (cE : Λ → _) fun _ => (e : ℂ)) with hS
  set Q : ℝ → Matrix (Conf Λ) (Conf Λ) ℂ := fun s => exp (-((s : ℂ) • kin cE dE (1 : Matrix Λ Λ ℂ))) with hQ
  have a1 : ∀ (s : ℝ) (N : ℕ) (e : ℝ), 0 < e → Cmp (Fintype.card Λ) (Psi (S e * slice A U J e (T / ((N : ℝ) + 1)) ^ (N + 1)) (Cr 1)
      (M5 (Q s) (slice A U J e (T / ((N : ℝ) + 1)) ^ (N + 1))) (N5 f g f' g') 0) := by
    intro s N e he
    refine cmp_of_ne (Psi_poly _ _ _ _ _ (Cr_nil 1) (N5_nil f g f' g') 0) fun u hu => ?_
    have ht : 0 ≤ T / ((N : ℝ) + 1) := by positivity
    have z1 := ZF.good car (ZF.good car (ZF.good car (ZF.good car (ZF.one car) (good (u 5) g' (hu 5) hg')) (good' (u 4) f' (hu 4) hf')) (good (u 3) g (hu 3) hg))
      (good' (u 2) f (hu 2) hf)
    have z2 := ZF.good car (ZF.good car (ZF.good car (zf_slices h e _ he ht (N + 1) _ z1) (good (u 1) 1 (hu 1) one0)) (good_kin car 1 isHermitian_one s))
      (good' (u 0) 1 (hu 0) one0)
    have z3 := zf_slices h e _ he ht (N + 1) _ z2 _ (strict_src car (fun _ => (e : ℂ)) (fun _ => (e : ℂ)) (fun _ => by simpa using he) (fun _ => by simpa using he))
    refine fun h0 => z3 ?_
    rw [← h0, Psi, prodE5, prodE4]
    simp only [pow_zero, mul_one, mul_assoc, hS, hQ]
    rfl
  have a2 : ∀ (s : ℝ) (N : ℕ), Cmp (Fintype.card Λ) (Psi (slice A U J 0 (T / ((N : ℝ) + 1)) ^ (N + 1)) (Cr 1)
      (M5 (Q s) (slice A U J 0 (T / ((N : ℝ) + 1)) ^ (N + 1))) (N5 f g f' g') 0) := by
    intro s N
    set t := T / ((N : ℝ) + 1)
    have c1 : Continuous fun e : ℝ => exp (cre (dE : Λ → _) fun _ => (e : ℂ)) :=
      exp_continuous.comp ((lin (pc (dE : Λ → _))).continuous_of_finiteDimensional.comp (continuous_pi fun _ => Complex.continuous_ofReal))
    have c2 : Continuous fun e : ℝ => exp (ann (cE : Λ → _) fun _ => (e : ℂ)) :=
      exp_continuous.comp ((lin (pa (cE : Λ → _))).continuous_of_finiteDimensional.comp (continuous_pi fun _ => Complex.continuous_ofReal))
    have c3 : Continuous fun e : ℝ => slice A U J e t ^ (N + 1) :=
      Continuous.pow (continuous_const.mul (continuous_list_prod _ fun p _ => (c1.mul continuous_const).mul c2)) _
    have l3 := (c3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have l1 : Tendsto (fun e => S e * slice A U J e t ^ (N + 1)) (𝓝[>] 0) (𝓝 (slice A U J 0 t ^ (N + 1))) := by
      have c4 : Continuous fun e : ℝ => S e * slice A U J e t ^ (N + 1) := (c1.mul c2).mul c3
      have := (c4.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      have h0 : exp (cre (dE : Λ → _) fun _ => ((0 : ℝ) : ℂ)) * exp (ann (cE : Λ → _) fun _ => ((0 : ℝ) : ℂ)) = 1 := by simp [cre, ann, lin_apply]
      have h1 : S 0 = 1 := h0
      rw [h1, one_mul] at this
      exact this
    refine Cmp.lim (l := 𝓝[>] (0 : ℝ)) (eventually_nhdsWithin_of_forall fun e he => a1 s N e he) fun u => Psi_lim _ _ _ _ _ _ _ _ l1 fun i => ?_
    fin_cases i
    exacts [tendsto_const_nhds, l3, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds]
  have a3 : ∀ s : ℝ, Cmp (Fintype.card Λ) (Psi (rho T A U J) (Cr 1) (M5 (Q s) (rho T A U J)) (N5 f g f' g') 0) := by
    intro s
    refine Cmp.lim (Eventually.of_forall (a2 s)) fun u => Psi_lim _ _ _ _ _ _ _ _ (rho_limit T hT A U J) fun i => ?_
    fin_cases i
    exacts [tendsto_const_nhds, rho_limit T hT A U J, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds]
  refine Cmp.lim (l := (atTop : Filter ℝ)) (Eventually.of_forall a3) fun u => Psi_lim _ _ _ _ _ _ _ _ tendsto_const_nhds fun i => ?_
  fin_cases i
  exacts [vac_limit, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds]

omit h hT hf hg hf' hg' in
theorem prodE4_zero (X : Matrix (Conf Λ) (Conf Λ) ℂ) : prodE 4 (M4 X) (N4 f g f' g') (fun _ => 0) = X := by
  rw [prodE4]; simp [exp_zero]

omit h hT hf hg hf' hg' in
theorem prodE4_src (X : Matrix (Conf Λ) (Conf Λ) ℂ) (z w : ℂ) : prodE 4 (M4 X) (N4 f g f' g') ![w, z, w, z] = X * src f g f' g' z w := by
  rw [prodE4, src]; simp only [mul_assoc]; rfl

omit h hT hf hg hf' hg' in
/-- A function with a linear lower bound is not bounded. -/
theorem unbounded (F : ℝ → ℂ) (a : ℝ) (ha : 0 < a) (hF : ∀ t : ℝ, 1 ≤ t → t * a ≤ ‖F t‖) (B : ℝ) : ∃ t : ℝ, 0 < t ∧ B < ‖F t‖ := by
  refine ⟨|B| / a + 1, by positivity, ?_⟩
  have h1 := hF (|B| / a + 1) (by have : 0 ≤ |B| / a := by positivity
                                  linarith)
  have h2 : (|B| / a + 1) * a = |B| + a := by field_simp
  have := le_abs_self B
  linarith

theorem gs_zeros (m : ℕ) (hm : m ≤ Fintype.card Λ) : Ineq f g f' g' (gs T m A U J) := by
  set K := Fintype.card Λ with hK
  set r := rho T A U J with hr
  have apos : ∀ k ≤ K, 0 < (trace (gs T k A U J)).re := fun k hk => by
    have := gs_trace h (T := T) k hk
    rw [Complex.lt_def] at this; simpa using this.1
  -- first variable
  set Φ₁ := Psi r (Cr 1) (M5 P0 r) (N5 f g f' g') with hΦ₁
  have v1 : ∀ t : ℂ, ∀ j, Φ₁ j (Function.update ![0, 1, 0, 0, 0, 0] 0 t) = trace (r * Cr 1 ^ j * exp (t • Cr 1) * (P0 * exp (An 1) * r)) := by
    intro t j
    rw [hΦ₁, Psi, prodE5]
    have e1 : (fun i : Fin 4 => (fun i : Fin 5 => Function.update ![(0 : ℂ), 1, 0, 0, 0, 0] 0 t i.succ) i.succ) = fun _ => 0 := by
      ext i; fin_cases i <;> rfl
    rw [e1, prodE4_zero]
    have e2 : Function.update ![(0 : ℂ), 1, 0, 0, 0, 0] 0 t 0 = t := by simp
    have e3 : Function.update ![(0 : ℂ), 1, 0, 0, 0, 0] 0 t (0 : Fin 5).succ = 1 := rfl
    rw [e2, e3, one_smul]
  have ex : ∀ X : Matrix (Conf Λ) (Conf Λ) ℂ, X ^ (K + 1) = 0 → ∀ t : ℂ, exp (t • X) = ∑ k ∈ range (K + 1), ((k ! : ℂ)⁻¹ * t ^ k) • X ^ k := fun X hX t => by
    rw [nil_exp _ (K + 1) (by rw [smul_pow, hX, smul_zero])]
    exact sum_congr rfl fun k _ => by rw [smul_pow, smul_smul]
  have nv0 : ∀ u, Pos u → Φ₁ 0 u ≠ 0 := by
    refine fun u hu => (cmp_start h hT f g f' g' hf hg hf' hg').ne (Psi_cont _ _ _ _ _) (Function.update ![0, 1, 0, 0, 0, 0] 0 1) (fun i => by
      fin_cases i <;> simp [Function.update]) ?_ u hu
    change Φ₁ 0 _ ≠ 0
    rw [v1, one_smul]
    have e : r * Cr 1 ^ 0 * exp (Cr 1) * (P0 * exp (An 1) * r) = (r * (exp (Cr 1) * P0)) * (r * (exp (Cr 1) * P0))ᴴ := by
      rw [conjTranspose_mul, conjTranspose_mul, P0_star, ← Matrix.exp_conjTranspose, Cr_star, hr, rho_star h]
      calc _ = rho T A U J * exp (Cr 1) * ((P0 * P0) * exp (An 1) * rho T A U J) := by rw [P0_mul, pow_zero, mul_one]
        _ = _ := by simp only [mul_assoc]
    rw [e]
    intro h0
    have h1 := rho_unit T A U J _ (trace_mul_conjTranspose_self_eq_zero_iff.1 h0)
    have h2 : (P0 : Matrix (Conf Λ) (Conf Λ) ℂ) = 0 := by
      calc P0 = exp (-(Cr 1)) * exp (Cr 1) * P0 := by rw [exp_neg_mul_exp, one_mul]
        _ = 0 := by rw [mul_assoc, h1, mul_zero]
    have h3 := congrFun (congrFun h2 (∅, ∅)) (∅, ∅)
    simp [P0] at h3
  have nv1 := extract K m Φ₁ (fun j => Psi_poly _ _ _ _ _ (Cr_nil 1) (N5_nil f g f' g') j) (fun j => Psi_cont _ _ _ _ j) (fun j u z => Psi_deriv _ _ _ _ j u z) nv0
    ![0, 1, 0, 0, 0, 0] (fun i => by fin_cases i <;> simp) (fun j hj => by
      refine unbounded (fun t => Φ₁ j (Function.update ![0, 1, 0, 0, 0, 0] 0 (t : ℂ))) (((j + 1) ! : ℝ)⁻¹ * (trace (gs T (j + 1) A U J)).re)
        (mul_pos (by positivity) (apos _ (by omega))) fun t ht => ?_
      simp only [v1]
      have e1 : trace (r * Cr 1 ^ j * exp ((t : ℂ) • Cr 1) * (P0 * exp (An 1) * r))
          = ((∑ i ∈ range (K + 1), ∑ l ∈ range (K + 1), (i ! : ℝ)⁻¹ * t ^ i * (l ! : ℝ)⁻¹ * if j + i = l then (trace (gs T (j + i) A U J)).re else 0 : ℝ) : ℂ) := by
        have ex1 := ex (An 1) An1_nil 1
        rw [one_smul] at ex1
        rw [ex _ (Cr_nil 1), ex1]
        simp only [mul_sum, sum_mul, trace_sum, Complex.ofReal_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
        have e2 : r * Cr 1 ^ j * ((i ! : ℂ)⁻¹ * (t : ℂ) ^ i) • Cr 1 ^ i * (P0 * ((l ! : ℂ)⁻¹ * 1 ^ l) • An 1 ^ l * r)
            = (((i ! : ℂ)⁻¹ * (t : ℂ) ^ i) * (l ! : ℂ)⁻¹) • (r * (Cr 1 ^ (j + i) * P0 * An 1 ^ l) * r) := by
          simp only [mul_smul_comm, smul_mul_assoc, smul_smul, one_pow, mul_one, pow_add, mul_assoc]
          congr 1; ring
        rw [e2, trace_smul, gs_ref, smul_eq_mul]
        push_cast
        congr 1
        split_ifs
        · exact (gs_trace_real h _).1
        · simp
      rw [e1, Complex.norm_real]
      refine le_trans ?_ (le_abs_self _)
      have nn : ∀ i l : ℕ, 0 ≤ (i ! : ℝ)⁻¹ * t ^ i * (l ! : ℝ)⁻¹ * if j + i = l then (trace (gs T (j + i) A U J)).re else 0 := fun i l => by
        have h1 : 0 ≤ (if j + i = l then (trace (gs T (j + i) A U J)).re else 0) := by
          split_ifs
          · exact (gs_trace_real h _).2
          · exact le_rfl
        have : 0 ≤ t := by linarith
        positivity
      calc _ = (1 ! : ℝ)⁻¹ * t ^ 1 * ((j + 1) ! : ℝ)⁻¹ * if j + 1 = j + 1 then (trace (gs T (j + 1) A U J)).re else 0 := by rw [if_pos rfl]; simp; ring
        _ ≤ ∑ l ∈ range (K + 1), (1 ! : ℝ)⁻¹ * t ^ 1 * (l ! : ℝ)⁻¹ * if j + 1 = l then (trace (gs T (j + 1) A U J)).re else 0 :=
            single_le_sum (f := fun l => (1 ! : ℝ)⁻¹ * t ^ 1 * (l ! : ℝ)⁻¹ * if j + 1 = l then (trace (gs T (j + 1) A U J)).re else 0) (fun l _ => nn 1 l)
              (mem_range.2 (by omega))
        _ ≤ _ := single_le_sum (f := fun i => ∑ l ∈ range (K + 1), (i ! : ℝ)⁻¹ * t ^ i * (l ! : ℝ)⁻¹ * if j + i = l then (trace (gs T (j + i) A U J)).re else 0)
              (fun i _ => sum_nonneg fun l _ => nn i l) (mem_range.2 (by omega)))
    m le_rfl
  -- second variable
  set Φ₂ := Psi (r * Cr 1 ^ m * P0) (An 1) (M4 r) (N4 f g f' g') with hΦ₂
  have rel : (fun θ : Fin 5 → ℂ => Φ₁ m (Fin.cons 0 θ)) = Φ₂ 0 := by
    funext θ
    rw [hΦ₁, Psi_drop, prodE5, hΦ₂, Psi]
    simp only [pow_zero, mul_one, mul_assoc]
  have v2 : ∀ t : ℂ, ∀ j, Φ₂ j (Function.update (fun _ => 0) 0 t) = ∑ i ∈ range (K + 1), ((i ! : ℂ)⁻¹ * t ^ i) * if m = j + i then trace (gs T m A U J) else 0 := by
    intro t j
    have e1 : (fun i : Fin 4 => Function.update (fun _ : Fin 5 => (0 : ℂ)) 0 t i.succ) = fun _ => 0 := by ext i; fin_cases i <;> rfl
    rw [hΦ₂, Psi, e1, prodE4_zero, Function.update_self, ex _ An1_nil]
    simp only [mul_sum, sum_mul, trace_sum]
    refine sum_congr rfl fun i _ => ?_
    have e2 : r * Cr 1 ^ m * P0 * An 1 ^ j * ((i ! : ℂ)⁻¹ * t ^ i) • An 1 ^ i * r = ((i ! : ℂ)⁻¹ * t ^ i) • (r * (Cr 1 ^ m * P0 * An 1 ^ (j + i)) * r) := by
      simp only [mul_smul_comm, smul_mul_assoc, pow_add, mul_assoc]
    rw [e2, trace_smul, gs_ref, smul_eq_mul]
  have nz : trace (gs T m A U J) ≠ 0 := (gs_trace h m hm).ne'
  have c2 : Cmp K (Φ₂ 0) := by
    rw [← rel]
    exact (cmp_of_ne (Psi_poly _ _ _ _ _ (Cr_nil 1) (N5_nil f g f' g') m) nv1).drop (Psi_cont _ _ _ _ m)
  have nv2 : ∀ u, Pos u → Φ₂ 0 u ≠ 0 := by
    refine fun u hu => c2.ne (Psi_cont _ _ _ _ 0) (Function.update (fun _ => 0) 0 1) (fun i => by fin_cases i <;> simp [Function.update]) ?_ u hu
    rw [v2, sum_eq_single m]
    · simp [nz, Nat.factorial_ne_zero]
    · intro i _ hi; rw [if_neg (by omega), mul_zero]
    · intro hi; exact absurd (mem_range.2 (by omega)) hi
  have nv3 := extract K m Φ₂ (fun j => Psi_poly _ _ _ _ _ An1_nil (N4_nil f g f' g') j) (fun j => Psi_cont _ _ _ _ j) (fun j u z => Psi_deriv _ _ _ _ j u z) nv2
    (fun _ => 0) (fun _ => by simp) (fun j hj => by
      refine unbounded (fun t => Φ₂ j (Function.update (fun _ => 0) 0 (t : ℂ))) (((m - j) ! : ℝ)⁻¹ * (trace (gs T m A U J)).re)
        (mul_pos (by positivity) (apos m hm)) fun t ht => ?_
      simp only [v2]
      rw [sum_eq_single (m - j)]
      · rw [if_pos (by omega), (gs_trace_real h m).1, norm_mul, norm_mul, norm_inv, norm_pow, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (apos m hm).le,
          Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ t), Complex.norm_natCast]
        have h1 : t ≤ t ^ (m - j) := le_self_pow₀ ht (by omega)
        have h2 := (apos m hm).le
        simp only [Complex.ofReal_re]
        calc _ = ((m - j) ! : ℝ)⁻¹ * t * (trace (gs T m A U J)).re := by ring
          _ ≤ _ := by gcongr
      · intro i _ hi; rw [if_neg (by omega), mul_zero]
      · intro hi; exact absurd (mem_range.2 (by omega)) hi)
    m le_rfl
  have c3 := (cmp_of_ne (Psi_poly _ _ _ _ _ An1_nil (N4_nil f g f' g') m) nv3).drop (Psi_cont _ _ _ _ m)
  have e3 : (fun θ : Fin 4 → ℂ => Φ₂ m (Fin.cons 0 θ)) = fun θ => trace (r * Cr 1 ^ m * P0 * An 1 ^ m * prodE 4 (M4 r) (N4 f g f' g') θ) := by
    funext θ; rw [hΦ₂, Psi_drop]
  rw [e3] at c3
  refine ineq_of_ne f g f' g' _ fun z w hz hw => ?_
  have h1 := c3.ne ((continuous_const.mul (prodE_cont _ _ _)).matrix_trace) (fun _ => 0) (fun _ => by simp) (by
    rw [prodE4_zero]
    have : r * Cr 1 ^ m * P0 * An 1 ^ m * r = gs T m A U J := by rw [gs_eq]; simp only [mul_assoc, hr]
    rw [this]; exact nz) ![w, z, w, z] (fun i => by fin_cases i <;> simpa)
  rw [prodE4_src] at h1
  have : gs T m A U J * src f g f' g' z w = r * Cr 1 ^ m * P0 * An 1 ^ m * (r * src f g f' g' z w) := by rw [gs_eq]; simp only [mul_assoc, hr]
  rw [this]; exact h1

omit hf hg hf' hg' f g f' g' in
/-- **The vectors `e^{-TH} (B*)^m |0⟩` define states with all the properties that are used.** -/
theorem gs_pairState (m : ℕ) (hm : m ≤ Fintype.card Λ) : PairState (gs T m A U J) where
  psd := by rw [gs_root h]; exact posSemidef_self_mul_conjTranspose _
  ne := (gs_trace h m hm).ne'
  mp := gs_mp h hT m
  cons := gs_cons m
  zeros f g f' g' hf hg hf' hg' := gs_zeros h hT f g f' g' hf hg hf' hg' m hm

end

end NoChargedOrder
