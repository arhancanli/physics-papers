/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.Fock

/-!
# The trace inequality

`Dom 1 1`, and `Dom A B` implies `Dom (N(U) A) (N(1) B)` for `N(U) = c - K(U)`, `c ≥ 2 ∑ |μ_x|`.  `Dom A B` implies `|Tr A| ≤ Tr B`: the row
label and the column label of every site are contracted.  So `|Tr N(U)^k| ≤ Tr N(1)^k`, and the power series of `exp` gives
`|Tr e^{-βK(U)}| ≤ Tr e^{-βK(1)}`.
-/

open Matrix Finset Function
open scoped ComplexConjugate Nat

namespace TwoCopies

variable {V : Type} [DecidableEq V] [Fintype V]

/-! ### The identity -/

theorem arcs_diag (X : Finset V) : Arcs (X.image Sum.inl ∪ X.image Sum.inr : Finset (V ⊕ V))
    (fun ℓ => ∏ x ∈ X, fl (ℓ (.inl x)) (ℓ (.inr x))) (fun ℓ => ∏ x ∈ X, fl (ℓ (.inl x)) (ℓ (.inr x))) := by
  induction X using Finset.induction_on with
  | empty => simpa using Arcs.nil (Λ := V ⊕ V) (T := fun _ => 1) (W := fun _ => 1) (fun _ => rfl) (fun _ => rfl)
  | insert a s ha ih =>
    refine .arc (.inl a) (.inr a) fl ih (by simp [ha]) (by simp [ha]) (by simp) con_fl ?_ (fun ℓ => prod_insert ha) (fun ℓ => prod_insert ha)
    ext (z | z) <;> simp [eq_comm]

theorem cfg_ext {σ τ : V × Fin 2 → Bool} (h : occ σ = occ τ) (hl : ∀ x, occ σ x = 1 → lab σ x = lab τ x) : σ = τ := by
  funext ⟨x, a⟩
  have hx : occ σ x = occ τ x := congrFun h x
  have h2 := occ_le σ x
  rcases (by omega : occ σ x = 0 ∨ occ σ x = 1 ∨ occ σ x = 2) with h0 | h0 | h0
  · rw [occ_zero h0, occ_zero (hx.symm.trans h0)]
  · rw [Bool.eq_iff_iff, occ_one h0, occ_one (hx.symm.trans h0), hl x h0]
  · rw [occ_two h0, occ_two (hx.symm.trans h0)]

theorem dom_one : Dom (1 : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) 1 := by
  have e : (1 : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) = ∑ r ∈ univ.image occ,
      ((1 : ℝ) : ℂ) • Em r r fun ℓ => ∏ x ∈ univ.filter (fun x => r x = 1), fl (ℓ (.inl x)) (ℓ (.inr x)) := by
    ext σ τ
    simp only [Matrix.sum_apply, Matrix.smul_apply, Em, of_apply, Complex.ofReal_one, one_smul]
    rw [sum_eq_single (occ σ) (fun r _ hr => ite_eq_right fun h => hr h.1.symm) (fun h => absurd (mem_image_of_mem _ (mem_univ _)) h)]
    by_cases h : σ = τ
    · subst h
      rw [one_apply_eq, ite_eq_left ⟨rfl, rfl⟩]
      exact (prod_eq_one fun x _ => by simp [jn, fl_nt]).symm
    · rw [one_apply_ne h]
      by_cases h1 : occ τ = occ σ
      · rw [ite_eq_left ⟨rfl, h1⟩]
        obtain ⟨x, hx, hl⟩ : ∃ x, occ σ x = 1 ∧ lab σ x ≠ lab τ x := by
          by_contra hc; push Not at hc; exact h (cfg_ext h1.symm hc)
        refine (prod_eq_zero (i := x) (by simp [hx]) ?_).symm
        have : ∀ a c : Fin 2, a ≠ c → fl a (nt c) = 0 := by
          intro a c hac; fin_cases a <;> fin_cases c <;> simp [fl, nt] at hac ⊢
        exact this _ _ hl
      · rw [ite_eq_right fun h => h1 h.2]
  conv_lhs => rw [e]
  conv_rhs => rw [e]
  refine Dom.sum _ _ _ fun r _ => .basic r r _ _ _ 1 ?_ (by simp)
  have : one r r = (univ.filter fun x => r x = 1).image Sum.inl ∪ (univ.filter fun x => r x = 1).image Sum.inr := by
    ext (z | z) <;> simp [one]
  rw [this]; exact arcs_diag _

/-! ### The trace -/

/-- The exchange of the two copies at the site `x`. -/
def sw (x : V) (σ : V × Fin 2 → Bool) : V × Fin 2 → Bool := fun p => if p.1 = x then σ (x, nt p.2) else σ p
theorem sw_sw (x : V) (σ : V × Fin 2 → Bool) : sw x (sw x σ) = σ := by
  funext ⟨z, a⟩
  by_cases h : z = x
  · subst h; simp [sw, nt_nt]
  · simp [sw, h]
theorem occ_sw (x : V) (σ : V × Fin 2 → Bool) : occ (sw x σ) = occ σ := by
  funext z
  by_cases h : z = x
  · subst h; simp [occ, sw, nt, add_comm]
  · simp [occ, sw, h]
theorem lab_sw_of_ne {x z : V} (h : z ≠ x) (σ : V × Fin 2 → Bool) : lab (sw x σ) z = lab σ z := by simp [lab, sw, h]
theorem lab_sw {x : V} {σ : V × Fin 2 → Bool} (h : occ σ x = 1) : lab (sw x σ) x = nt (lab σ x) := by
  unfold occ at h
  rcases h0 : σ (x, 0) <;> rcases h1 : σ (x, 1) <;> simp [h0, h1] at h <;> simp [lab, sw, h0, h1, nt]

/-- The row label and the column label of `x` are contracted. -/
theorem sum_pair {x : V} {σ : V × Fin 2 → Bool} (h : occ σ x = 1) (T : (V ⊕ V → Fin 2) → ℂ) :
    T (jn σ σ) + T (jn (sw x σ) (sw x σ)) =
      ∑ d, ∑ c, fl d c * T (update (update (jn σ σ) (.inl x) d) (.inr x) c) := by
  have e1 : jn σ σ = update (update (jn σ σ) (.inl x) (lab σ x)) (.inr x) (nt (lab σ x)) := by
    have a1 : update (jn σ σ) (.inl x) (lab σ x) = jn σ σ := update_eq_self_iff.2 rfl
    rw [a1]; exact (update_eq_self_iff.2 rfl).symm
  have e2 : jn (sw x σ) (sw x σ) = update (update (jn σ σ) (.inl x) (nt (lab σ x))) (.inr x) (nt (nt (lab σ x))) := by
    funext z
    rcases z with z | z
    · rw [update_of_ne (by simp)]
      by_cases hz : z = x
      · subst hz; rw [update_self]; exact lab_sw h
      · rw [update_of_ne (by simpa using hz)]; exact lab_sw_of_ne hz σ
    · by_cases hz : z = x
      · subst hz; rw [update_self]; exact congrArg nt (lab_sw h)
      · rw [update_of_ne (by simpa using hz), update_of_ne (by simp)]; exact congrArg nt (lab_sw_of_ne hz σ)
  have e3 : ∀ d, ∑ c, fl d c * T (update (update (jn σ σ) (.inl x) d) (.inr x) c) =
      T (update (update (jn σ σ) (.inl x) d) (.inr x) (nt d)) := fun d => by simp [fl_nt]
  have e4 : ∀ (F : Fin 2 → ℂ) (a : Fin 2), F a + F (nt a) = ∑ d, F d := fun F a => by
    fin_cases a <;> simp [nt, Fin.sum_univ_two, add_comm]
  simp only [e3]
  rw [congrArg T e2]
  exact (congrArg (· + _) (congrArg T e1)).trans
    (e4 (fun d => T (update (update (jn σ σ) (.inl x) d) (.inr x) (nt d))) (lab σ x))

/-- All row labels are contracted with the column labels. -/
theorem arcs_close (r : V → ℕ) : ∀ (n : ℕ) {S : Finset (V ⊕ V)} {T W : (V ⊕ V → Fin 2) → ℂ}, S.card = n → Arcs S T W →
    (∀ x, .inl x ∈ S ↔ .inr x ∈ S) → (∀ x, .inl x ∈ S → r x = 1) → ∃ (α : ℂ) (β : ℝ), ‖α‖ ≤ β ∧
      (∑ σ, if occ σ = r then T (jn σ σ) else 0) = α * ((univ.filter fun σ : V × Fin 2 → Bool => occ σ = r).card : ℝ) ∧
      (∑ σ, if occ σ = r then W (jn σ σ) else 0) = β * ((univ.filter fun σ : V × Fin 2 → Bool => occ σ = r).card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S T W hn hA hS hr
  by_cases h0 : S = ∅
  · obtain ⟨hT, hW⟩ := hA.empty h0
    refine ⟨1, 1, by simp, ?_, ?_⟩ <;> simp [hT, hW, Finset.sum_ite]
  · obtain ⟨x, hx⟩ : ∃ x, .inl x ∈ S := by
      obtain ⟨z | z, hz⟩ := nonempty_iff_ne_empty.2 h0
      · exact ⟨z, hz⟩
      · exact ⟨z, (hS z).2 hz⟩
    have hx' := (hS x).1 hx
    obtain ⟨T', W', α, β, hA', hab, hT', hW'⟩ := hA.cap con_fl hx hx' (by simp)
    have hcard : ((S.erase (.inl x)).erase (.inr x)).card < n := by
      rw [← hn]
      exact (card_le_card (erase_subset _ _)).trans_lt (card_erase_lt_of_mem hx)
    obtain ⟨α', β', hab', h1, h2⟩ := ih _ hcard rfl hA' (fun z => by simp [hS z]) (fun z hz => hr z (by simp at hz; exact hz.2))
    have key : ∀ {F F' : (V ⊕ V → Fin 2) → ℂ} {γ : ℂ}, (∀ ℓ, ∑ d, ∑ c, fl d c * F (update (update ℓ (.inl x) d) (.inr x) c) = γ * F' ℓ) →
        (∑ σ, if occ σ = r then F (jn σ σ) else 0) = γ / 2 * ∑ σ, if occ σ = r then F' (jn σ σ) else 0 := by
      intro F F' γ hF
      have e1 : (∑ σ : V × Fin 2 → Bool, if occ σ = r then F (jn σ σ) else 0) =
          ∑ σ : V × Fin 2 → Bool, if occ σ = r then F (jn (sw x σ) (sw x σ)) else 0 := by
        refine Fintype.sum_equiv ⟨sw x, sw x, sw_sw x, sw_sw x⟩ _ _ fun σ => ?_
        simp only [Equiv.coe_fn_mk, occ_sw, sw_sw]
      have e2 : (∑ σ : V × Fin 2 → Bool, if occ σ = r then F (jn σ σ) else 0) +
          (∑ σ : V × Fin 2 → Bool, if occ σ = r then F (jn (sw x σ) (sw x σ)) else 0) =
          γ * ∑ σ : V × Fin 2 → Bool, if occ σ = r then F' (jn σ σ) else 0 := by
        rw [← sum_add_distrib, mul_sum]
        refine sum_congr rfl fun σ _ => ?_
        by_cases h : occ σ = r
        · rw [ite_eq_left h, ite_eq_left h, ite_eq_left h, sum_pair (by rw [h]; exact hr x hx), hF]
        · simp [h]
      rw [← e1] at e2
      linear_combination e2 / 2
    refine ⟨α / 2 * α', β / 2 * β', ?_, ?_, ?_⟩
    · rw [norm_mul, norm_div, Complex.norm_ofNat]
      exact mul_le_mul (by linarith) hab' (norm_nonneg _) (by linarith [norm_nonneg α])
    · rw [key hT', h1]; ring
    · rw [key hW', h2]; push_cast; ring

theorem Dom.trace {A B : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ} (h : Dom A B) : ‖A.trace‖ ≤ (B.trace).re := by
  induction h with
  | zero => simp
  | basic r c T W α β h hab =>
    by_cases hrc : r = c
    · subst hrc
      obtain ⟨α', β', hab', h1, h2⟩ := arcs_close r _ rfl h (fun x => by rw [mem_inl, mem_inr]) (fun x hx => mem_inl.1 hx)
      have e : ∀ T : (V ⊕ V → Fin 2) → ℂ, (Em r r T).trace = ∑ σ, if occ σ = r then T (jn σ σ) else 0 := fun T => by
        simp [Matrix.trace, Em]
      rw [trace_smul, trace_smul, e, e, h1, h2, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Nat.cast_nonneg _), ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hb := (norm_nonneg _).trans hab
      gcongr
    · have e : ∀ T : (V ⊕ V → Fin 2) → ℂ, (Em r c T).trace = 0 := fun T => by
        simp only [Matrix.trace, Matrix.diag_apply, Em, of_apply]
        exact sum_eq_zero fun σ _ => ite_eq_right fun h => hrc (h.1.symm.trans h.2)
      rw [trace_smul, trace_smul, e, e]; simp
  | add _ _ h1 h2 =>
    rw [trace_add, trace_add, Complex.add_re]; exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-! ### The Hamiltonian -/

theorem number_mul (p : V × Fin 2) (A : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) (σ τ : V × Fin 2 → Bool) :
    ((S p)ᴴ * S p * A) σ τ = if σ p = true then A σ τ else 0 := by rw [mul_act, number_act]

/-- The potentials. -/
noncomputable def pot (μ : V → ℝ) : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ :=
  ∑ x : V, ∑ a : Fin 2, (μ x : ℂ) • ((S (x, a))ᴴ * S (x, a))

theorem pot_mul (μ : V → ℝ) (A : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) (σ τ : V × Fin 2 → Bool) :
    (pot μ * A) σ τ = ((∑ x, μ x * occ σ x : ℝ) : ℂ) * A σ τ := by
  simp only [pot, Finset.sum_mul, Matrix.sum_apply, smul_mul, Matrix.smul_apply, smul_eq_mul, number_mul]
  push_cast
  rw [Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Fin.sum_univ_two]; unfold occ
  rcases σ (x, 0) <;> rcases σ (x, 1) <;> simp <;> ring

theorem Dom.pot {A B : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ} (h : Dom A B) (μ : V → ℝ) {c : ℝ} (hc : 2 * ∑ x, |μ x| ≤ c) :
    Dom (((c : ℂ) • 1 + TwoCopies.pot μ) * A) (((c : ℂ) • 1 + TwoCopies.pot μ) * B) := by
  induction h with
  | zero => rw [mul_zero]; exact .zero
  | basic r c' T W α β h hab =>
    by_cases hr : ∃ x, 2 < r x
    · obtain ⟨x, hx⟩ := hr
      rw [Em_zero T hx, Em_zero W hx]; simpa using Dom.zero
    push Not at hr
    have e : ∀ T : (V ⊕ V → Fin 2) → ℂ, ((c : ℂ) • 1 + TwoCopies.pot μ) * Em r c' T = ((c + ∑ x, μ x * r x : ℝ) : ℂ) • Em r c' T := fun T => by
      ext σ τ
      rw [add_mul, Matrix.add_apply, pot_mul, smul_mul, one_mul, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
      simp only [Em, of_apply]
      by_cases h : occ σ = r
      · subst h; push_cast; ring
      · simp [h]
    rw [mul_smul_comm, mul_smul_comm, e, e]
    refine (Dom.basic r c' T W _ _ h ?_).smul α β hab
    rw [Complex.norm_real, Real.norm_of_nonneg]
    have : ∑ x, -(2 * |μ x|) ≤ ∑ x, μ x * r x := sum_le_sum fun x _ => by
      have h2 : (r x : ℝ) ≤ 2 := by exact_mod_cast hr x
      have h3 : (0 : ℝ) ≤ r x := Nat.cast_nonneg _
      nlinarith [neg_abs_le (μ x), abs_nonneg (μ x)]
    rw [sum_neg_distrib, ← mul_sum] at this
    linarith
  | add _ _ h1 h2 => rw [mul_add, mul_add]; exact .add h1 h2

variable {B : Type} [Fintype B]

theorem hop_conj (x y : V) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    hop y x Uᴴ = ∑ a : Fin 2, ∑ c : Fin 2, star (U a c) • ((S (y, c))ᴴ * S (x, a)) := by
  rw [hop, sum_comm]; rfl

theorem K_eq (s t : B → V) (μ : V → ℝ) (U : B → Matrix (Fin 2) (Fin 2) ℂ) :
    K s t μ U = -(∑ b, (hop (s b) (t b) (U b) + hop (t b) (s b) (U b)ᴴ)) - pot μ := by
  unfold K pot
  congr 2
  refine sum_congr rfl fun b _ => ?_
  rw [hop_conj, hop, ← sum_add_distrib]
  exact sum_congr rfl fun a _ => sum_add_distrib

theorem dom_N {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) {U : B → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ b, Con (U b))
    {c : ℝ} (hc : 2 * ∑ x, |μ x| ≤ c) {X Y : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ} (h : Dom X Y) :
    Dom (((c : ℂ) • 1 - K s t μ U) * X) (((c : ℂ) • 1 - K s t μ fun _ => 1) * Y) := by
  have e : ∀ U : B → Matrix (Fin 2) (Fin 2) ℂ, (c : ℂ) • 1 - K s t μ U =
      ((c : ℂ) • 1 + pot μ) + ∑ b, (hop (s b) (t b) (U b) + hop (t b) (s b) (U b)ᴴ) := fun U => by rw [K_eq]; abel
  have e' : ∀ (U : B → Matrix (Fin 2) (Fin 2) ℂ) (X : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ), ((c : ℂ) • 1 - K s t μ U) * X =
      ((c : ℂ) • 1 + pot μ) * X + ∑ b, (hop (s b) (t b) (U b) + hop (t b) (s b) (U b)ᴴ) * X := fun U X => by
    rw [e, add_mul, Finset.sum_mul]
  rw [e', e']
  refine .add (h.pot μ hc) (Dom.sum _ _ _ fun b _ => ?_)
  rw [add_mul, add_mul, conjTranspose_one]
  exact .add (h.hop (hst b) (hU b)) (h.hop (hst b).symm (hU b).conj)

theorem dom_pow {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) {U : B → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ b, Con (U b))
    {c : ℝ} (hc : 2 * ∑ x, |μ x| ≤ c) (k : ℕ) :
    Dom (((c : ℂ) • 1 - K s t μ U) ^ k) (((c : ℂ) • 1 - K s t μ fun _ => 1) ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact dom_one
  | succ k ih => rw [pow_succ', pow_succ']; exact dom_N hst μ hU hc ih

/-! ### The exponential -/
section exponential
variable {n : Type} [Fintype n] [DecidableEq n]

theorem hasSum_trace_exp (A : Matrix n n ℂ) :
    HasSum (fun k : ℕ => (k ! : ℂ)⁻¹ * (A ^ k).trace) (NormedSpace.exp A).trace := by
  letI : NormedRing (Matrix n n ℂ) := Matrix.linftyOpNormedRing
  letI : NormedAlgebra ℂ (Matrix n n ℂ) := Matrix.linftyOpNormedAlgebra
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) A
  have h2 := h.map (Matrix.traceAddMonoidHom n ℂ) (Continuous.matrix_trace continuous_id)
  have e : (fun k : ℕ => (k ! : ℂ)⁻¹ * (A ^ k).trace) = (Matrix.traceAddMonoidHom n ℂ) ∘ fun k : ℕ => (k ! : ℂ)⁻¹ • A ^ k := by
    funext k; simp [Matrix.trace_smul]
  rw [e]; exact h2

theorem exp_smul_one (z : ℂ) : NormedSpace.exp (z • (1 : Matrix n n ℂ)) = Complex.exp z • (1 : Matrix n n ℂ) := by
  rw [smul_one_eq_diagonal, smul_one_eq_diagonal, Matrix.exp_diagonal]
  congr 1; funext i
  rw [Pi.coe_exp, Complex.exp_eq_exp_ℂ]

theorem exp_shift (M : Matrix n n ℂ) (c β : ℝ) : NormedSpace.exp (-(β : ℂ) • M) =
    Complex.exp (-(β * c)) • NormedSpace.exp ((β : ℂ) • ((c : ℂ) • 1 - M)) := by
  have e : -(β : ℂ) • M = (-(β * c) : ℂ) • (1 : Matrix n n ℂ) + (β : ℂ) • ((c : ℂ) • 1 - M) := by
    rw [smul_sub, smul_smul, neg_smul, neg_smul]; abel
  rw [e, Matrix.exp_add_of_commute _ _ ((Commute.one_left _).smul_left _), exp_smul_one, smul_mul, one_mul]
end exponential

/-- **The trace inequality**, for the absolute value of the trace. -/
theorem norm_trace_le {s t : B → V} (hst : ∀ b, s b ≠ t b) (μ : V → ℝ) {U : B → Matrix (Fin 2) (Fin 2) ℂ} (hU : ∀ b, Con (U b))
    {β : ℝ} (hβ : 0 ≤ β) : ‖(NormedSpace.exp (-(β : ℂ) • K s t μ U)).trace‖ ≤
      ((NormedSpace.exp (-(β : ℂ) • K s t μ fun _ => 1)).trace).re := by
  set c : ℝ := 2 * ∑ x, |μ x| with hc
  have h : ‖(NormedSpace.exp ((β : ℂ) • ((c : ℂ) • 1 - K s t μ U))).trace‖ ≤
      ((NormedSpace.exp ((β : ℂ) • ((c : ℂ) • 1 - K s t μ fun _ => 1))).trace).re := by
    refine (hasSum_trace_exp _).norm_le_of_bounded (Complex.hasSum_re (hasSum_trace_exp _)) fun k => ?_
    have h1 := (dom_pow hst μ hU hc.ge k).trace
    rw [smul_pow, smul_pow, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_assoc, norm_mul]
    have e : ((k ! : ℂ)⁻¹ * (β : ℂ) ^ k) = (((k ! : ℝ)⁻¹ * β ^ k : ℝ) : ℂ) := by push_cast; try rfl
    have h0 : (0 : ℝ) ≤ (k ! : ℝ)⁻¹ * β ^ k := by positivity
    rw [e, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_of_nonneg h0]
    exact mul_le_mul_of_nonneg_left h1 h0
  rw [exp_shift _ c, exp_shift (K s t μ fun _ => 1) c, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, norm_mul]
  have e : Complex.exp (-(β * c)) = ((Real.exp (-(β * c)) : ℝ) : ℂ) := by push_cast; try rfl
  rw [e, Complex.re_ofReal_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_left h (Real.exp_pos _).le

/-- `Tr e^{-βK(U)} ≤ Tr e^{-βK(1)}`. -/
theorem trace_inequality : TraceInequality := fun _ _ _ _ _ _ _ μ _ hst hU _ hβ =>
  (Complex.re_le_norm _).trans (norm_trace_le hst μ hU hβ.le)

end TwoCopies
