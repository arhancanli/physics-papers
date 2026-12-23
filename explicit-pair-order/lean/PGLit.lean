import PGCarU
import PGGround
import PGNumber
import GDTrotterSymm

/-!
# The Hamiltonian in textbook form, and the mirror form as a theorem

`cc B a`, `cs B a` are the annihilation and creation matrices of the mode `a` of the block `B` on the Fock space of all modes.
`Hlit = ∑_B k_B - ∑_b s_b ∑_s J_s (a*_{B,s} a_{B',s} + a*_{B',s} a_{B,s})`, the SAME block operator `k` in every block, `a_{B,s} = ∑_a ω_s(a) c_{B,a}`,
the bonds `b = (B, μ)`, `B' = B + e_μ` of the even torus, `s_b` the flux signs.
`mirror_form`: a renaming `R` of the modes on the odd blocks that carries `k` to its particle-hole image gives an orthogonal matrix `U` that carries the
mirror form of `PGMain` to `Hlit`.
-/

open GD Matrix Finset Filter Topology MeasureTheory

noncomputable section

namespace PG

section Alg
variable {A : Type} {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡]

/-- The value of an even block operator in a representation: `(a, true)` stands for `d a = c_a*`, `(a, false)` for `c a`. -/
def evB (c d : A → 𝓡) : Bil A →ₐ[ℝ] 𝓡 := FreeAlgebra.lift ℝ fun i =>
  (if i.1.2 then d i.1.1 else c i.1.1) * (if i.2.2 then d i.2.1 else c i.2.1)

/-- The particle-hole map `β(c_a) = e_a c_a* Π`, `β(c_a*) = e_a Π c_a` on even operators. -/
def bet (e : A → ℝ) : Bil A →ₐ[ℝ] Bil A := FreeAlgebra.lift ℝ fun i =>
  (bs i.1.2 i.2.2 * (e i.1.1 * e i.2.1)) • FreeAlgebra.ι ℝ ((i.1.1, !i.1.2), (i.2.1, !i.2.2))

variable [Fintype A]

/-- New modes `∑_b R_{ab} c_b`. -/
def ren (R : Matrix A A ℝ) (c : A → 𝓡) (a : A) : 𝓡 := ∑ b, R a b • c b

/-- The contact orbital `∑_a ω_s(a) c_a`. -/
def orb {σ : Type} (ω : σ → A → ℝ) (c : A → 𝓡) (s : σ) : 𝓡 := ∑ a, ω s a • c a

/-- The renaming `R` carries the block operator to its particle-hole image, as an identity in every algebra with the canonical relations. -/
def SelfDual [DecidableEq A] (R : Matrix A A ℝ) (e : A → ℝ) (Y : Bil A) : Prop :=
  ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → evB (ren R c) (ren R d) (bet e Y) = evB c d Y

theorem anti_sum (u v : A → ℝ) (x y : A → 𝓡) :
    (∑ a, u a • x a) * (∑ b, v b • y b) + (∑ b, v b • y b) * (∑ a, u a • x a) = ∑ a, ∑ b, (u a * v b) • (x a * y b + y b * x a) := by
  have e2 : (∑ b, v b • y b) * (∑ a, u a • x a) = ∑ a, ∑ b, (u a * v b) • (y b * x a) := by
    rw [sum_mul_sum, sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [smul_mul_smul_comm, mul_comm]
  rw [e2, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun b _ => by rw [smul_mul_smul_comm, smul_add]

theorem num_ren [DecidableEq A] {R : Matrix A A ℝ} (hR : Rᵀ * R = 1) (c d : A → 𝓡) : ∑ a, ren R d a * ren R c a = ∑ b, d b * c b := by
  have e1 : ∀ a, ren R d a * ren R c a = ∑ x, ∑ y, (R a x * R a y) • (d x * c y) := fun a => by
    unfold ren; rw [sum_mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => smul_mul_smul_comm _ _ _ _
  simp only [e1]
  rw [sum_comm]; refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  have e2 : ∀ y, ∑ a, (R a x * R a y) • (d x * c y) = (if x = y then (1 : ℝ) else 0) • (d x * c y) := fun y => by
    rw [← sum_smul]; congr 1
    have := congrFun (congrFun hR x) y
    rw [mul_apply, one_apply] at this
    exact this
  simp only [e2, ite_smul, one_smul, zero_smul, sum_ite_eq, mem_univ, ite_true]

theorem orb_ren {σ : Type} {R : Matrix A A ℝ} {e : A → ℝ} {ω : σ → A → ℝ} (hω : ∀ s b, ∑ a, ω s a * e a * R a b = ω s b) (c : A → 𝓡) (s : σ) :
    ∑ a, ω s a • (e a • ren R c a) = orb ω c s := by
  unfold ren orb
  simp only [smul_sum, smul_smul]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [← sum_smul]; congr 1; rw [← hω s b]
  exact sum_congr rfl fun a _ => by ring

end Alg

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)] {A σ : Type} [Fintype A] [LinearOrder A] [Fintype σ] [LinearOrder σ]

/-- Matrices on the Fock space of all modes. -/
abbrev FM (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] (A : Type) [Fintype A] [LinearOrder A] : Type :=
  Matrix (Finset (Blk n ×ₗ A)) (Finset (Blk n ×ₗ A)) ℝ

/-- `c_{B,a}`. -/
def cc (B : Blk n) (a : A) : FM n A := cM (toLex (B, a))
/-- `c*_{B,a}`. -/
def cs (B : Blk n) (a : A) : FM n A := dM (toLex (B, a))

/-- **The Hamiltonian in textbook form.** -/
def Hlit (κ : Bil A) (ω : σ → A → ℝ) (J : σ → ℝ) : FM n A :=
  ∑ B, evB (cc B) (cs B) κ - ∑ b : Bnd n, sT b • ∑ s, J s •
    (orb ω (cs b.1) s * orb ω (cc (shift b.1 b.2)) s + orb ω (cs (shift b.1 b.2)) s * orb ω (cc b.1) s)

/-- The constraint `∏_B q_B`. -/
def Clit (q : Bil A) : FM n A := ((univ : Finset (Blk n)).toList.map fun B => evB (cc B) (cs B) q).prod

/-- The letters: on even blocks `a*_s` (type `+`), `a_s` (type `-`); on odd blocks `a_s` (type `+`), `-a*_s` (type `-`). -/
def ψlit (ω : σ → A → ℝ) (B : Blk n) (i : σ ×ₗ Bool) : FM n A :=
  if evT B then (if (ofLex i).2 then orb ω (cs B) (ofLex i).1 else orb ω (cc B) (ofLex i).1)
    else (if (ofLex i).2 then orb ω (cc B) (ofLex i).1 else - orb ω (cs B) (ofLex i).1)

/-- `ε_B`: `1` on even, `-1` on odd blocks. -/
def epsB (B : Blk n) : ℝ := if evT B then 1 else -1

theorem cM_transpose {L : Type} [Fintype L] [LinearOrder L] (y : L) : (cM y)ᵀ = dM y := by
  unfold cM dM; rw [← toM_cr_transpose, transpose_transpose]

/-- The renaming, on odd blocks only. -/
def TT (R : Matrix A A ℝ) (B : Blk n) : Matrix A A ℝ := if evT B then 1 else R

/-- The renamed modes. -/
def cR (R : Matrix A A ℝ) (y : Blk n ×ₗ A) : FM n A := ren (TT R (ofLex y).1) (cc (ofLex y).1) (ofLex y).2
def dR (R : Matrix A A ℝ) (y : Blk n ×ₗ A) : FM n A := ren (TT R (ofLex y).1) (cs (ofLex y).1) (ofLex y).2

theorem car_block (B : Blk n) : CAR (cc B : A → FM n A) (cs B) where
  cc x y := CAR_M.cc _ _
  dd x y := CAR_M.dd _ _
  cd x y := by
    unfold cc cs; rw [CAR_M.cd]
    by_cases h : x = y
    · simp [h]
    · have : (toLex (B, x) : Blk n ×ₗ A) ≠ toLex (B, y) := fun h' => h (congrArg (fun z => (ofLex z).2) h')
      simp [h, this]

theorem TT_orth {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) (B : Blk n) : TT R B * (TT R B)ᵀ = 1 := by
  unfold TT; split_ifs
  · simp
  · exact hR

theorem car_R {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) : CAR (cR R : Blk n ×ₗ A → FM n A) (dR R) where
  cc x y := by
    unfold cR ren; rw [anti_sum]
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by unfold cc; rw [CAR_M.cc, smul_zero]
  dd x y := by
    unfold dR ren; rw [anti_sum]
    exact sum_eq_zero fun a _ => sum_eq_zero fun b _ => by unfold cs; rw [CAR_M.dd, smul_zero]
  cd x y := by
    unfold cR dR ren; rw [anti_sum]
    obtain ⟨⟨B, a⟩, rfl⟩ := toLex.surjective x
    obtain ⟨⟨B', a'⟩, rfl⟩ := toLex.surjective y
    simp only [ofLex_toLex]
    by_cases hB : B = B'
    · subst hB
      have e1 : ∀ p q, (cc B p : FM n A) * cs B q + cs B q * cc B p = if p = q then 1 else 0 := fun p q => (car_block B).cd p q
      simp only [e1, smul_ite, smul_zero, sum_ite_eq, mem_univ, ite_true]
      rw [← sum_smul]
      have e2 := congrFun (congrFun (TT_orth hR B) a) a'
      rw [mul_apply, one_apply] at e2
      simp only [transpose_apply] at e2
      rw [e2]
      by_cases h : a = a'
      · simp [h]
      · have : (toLex (B, a) : Blk n ×ₗ A) ≠ toLex (B, a') := fun h' => h (congrArg (fun z => (ofLex z).2) h')
        simp [h, this]
    · have hne : (toLex (B, a) : Blk n ×ₗ A) ≠ toLex (B', a') := fun h' => hB (congrArg (fun z => (ofLex z).1) h')
      rw [ite_eq_right hne]
      refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
      have hne2 : (toLex (B, p) : Blk n ×ₗ A) ≠ toLex (B', q) := fun h' => hB (congrArg (fun z => (ofLex z).1) h')
      unfold cc cs; rw [CAR_M.cd, ite_eq_right hne2, smul_zero]

theorem cR_transpose (R : Matrix A A ℝ) (y : Blk n ×ₗ A) : (cR R y : FM n A)ᵀ = dR R y := by
  unfold cR dR ren
  rw [transpose_sum]
  exact sum_congr rfl fun b _ => by rw [transpose_smul]; unfold cc cs; rw [cM_transpose]

/-- Evaluation of polynomials with the renamed modes. -/
def evR (R : Matrix A A ℝ) : GD.Poly (Blk n × A) →ₐ[ℝ] FM n A := GD.ev (fun i => cR R (toLex i)) (fun i => dR R (toLex i))

theorem evR_gn (R : Matrix A A ℝ) (B : Blk n) (a : A) (t : Bool) :
    evR R (Sys.gn B (a, t)) = if t then ren (TT R B) (cs B) a else ren (TT R B) (cc B) a := by
  unfold evR GD.ev Sys.gn
  rw [FreeAlgebra.lift_ι_apply]; rfl

theorem conj_ev {R : Matrix A A ℝ} {U : FM n A} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) (hc : ∀ y, U * cM y = cR R y * U)
    (hd : ∀ y, U * dM y = dR R y * U) (x : GD.Poly (Blk n × A)) : U * Sys.op x * Uᵀ = evR R x := by
  induction x using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc, h]
  | grade1 i =>
    obtain ⟨⟨B, a⟩, t⟩ := i
    have e2 := evR_gn R B a t
    unfold Sys.gn at e2
    have e1 : Sys.op (FreeAlgebra.ι ℝ ((B, a), t) : GD.Poly (Blk n × A)) = if t then dM (toLex (B, a)) else cM (toLex (B, a)) := by
      cases t
      · exact GD.Sys.op_gn_false B a
      · exact GD.Sys.op_gn_true B a
    rw [e1, e2]
    cases t
    · simp only [Bool.false_eq_true, ite_false]; rw [hc, mul_assoc, h, mul_one]; rfl
    · simp only [ite_true]; rw [hd, mul_assoc, h, mul_one]; rfl
  | mul a b ha hb =>
    rw [map_mul, map_mul, ← ha, ← hb]
    calc U * (Sys.op a * Sys.op b) * Uᵀ = U * Sys.op a * (Uᵀ * U) * Sys.op b * Uᵀ := by rw [h', mul_one]; simp only [mul_assoc]
      _ = _ := by simp only [mul_assoc]
  | add a b ha hb => rw [map_add, map_add, mul_add, add_mul, ha, hb]

theorem ren_one {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (c : A → 𝓡) (a : A) : ren 1 c a = c a := by
  unfold ren; simp [one_apply]

theorem evR_onBlock {R : Matrix A A ℝ} {e : A → ℝ} {Y : Bil A} (hY : SelfDual R e Y) (B : Blk n) :
    evR R (onBlock n e B Y) = evB (cc B) (cs B) Y := by
  cases hB : evT B
  · have h1 : (evR R).comp (onBlock n e B) = (evB (ren R (cc B)) (ren R (cs B))).comp (bet e) := by
      apply FreeAlgebra.hom_ext
      funext i
      obtain ⟨⟨a, t⟩, ⟨a', t'⟩⟩ := i
      have hT : TT R B = R := by unfold TT; rw [hB]; rfl
      simp only [Function.comp_apply, AlgHom.comp_apply, onBlock, bet, evB, FreeAlgebra.lift_ι_apply, hB, Bool.false_eq_true, ite_false,
        map_smul, map_mul, evR_gn, hT]
    have h2 := congrArg (fun F => F Y) h1
    simp only [AlgHom.comp_apply] at h2
    rw [h2]; exact hY _ _ _ (car_block B)
  · have h1 : (evR R).comp (onBlock n e B) = evB (cc B) (cs B) := by
      apply FreeAlgebra.hom_ext
      funext i
      obtain ⟨⟨a, t⟩, ⟨a', t'⟩⟩ := i
      have hT : TT R B = 1 := by unfold TT; rw [hB]; rfl
      simp only [Function.comp_apply, AlgHom.comp_apply, onBlock, evB, FreeAlgebra.lift_ι_apply, hB, ite_true, map_mul, evR_gn, hT, ren_one]
    exact congrArg (fun F => F Y) h1

variable (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (ω : σ → A → ℝ) (J : σ → ℝ) (hJ : ∀ s, 0 ≤ J s)

theorem evR_psi {R : Matrix A A ℝ} (hω : ∀ s b, ∑ a, ω s a * e a * R a b = ω s b) (B : Blk n) (i : σ ×ₗ Bool) :
    evR R ((model n e e_sq ω J hJ 1).psi B i) = ψlit ω B i := by
  obtain ⟨⟨s, t⟩, rfl⟩ := toLex.surjective i
  show evR R (∑ a, ω s a • (if evT B then Sys.gn B (a, t) else if t then e a • Sys.gn B (a, false) else - (e a • Sys.gn B (a, true)))) = _
  unfold ψlit
  rw [map_sum]
  cases hB : evT B
  · have hT : TT R B = R := by unfold TT; rw [hB]; rfl
    cases t
    · simp only [Bool.false_eq_true, ite_false, map_smul, map_neg, evR_gn, ite_true, hT, smul_neg, sum_neg_distrib, ofLex_toLex]
      rw [orb_ren hω]
    · simp only [Bool.false_eq_true, ite_false, map_smul, evR_gn, ite_true, hT, ofLex_toLex]
      rw [orb_ren hω]
  · have hT : TT R B = 1 := by unfold TT; rw [hB]; rfl
    cases t
    · simp only [Bool.false_eq_true, ite_false, map_smul, evR_gn, ite_true, hT, ren_one, ofLex_toLex]; rfl
    · simp only [ite_true, map_smul, evR_gn, hT, ren_one, ofLex_toLex]; rfl

theorem shift_ne (b : Bnd n) : b.1 ≠ shift b.1 b.2 := fun h => by
  have h1 := evT_shift b.1 b.2
  rw [← h] at h1
  cases h2 : evT b.1 <;> rw [h2] at h1 <;> simp at h1

/-- Orbitals of different blocks anticommute. -/
theorem orb_anti {B B' : Blk n} (h : B ≠ B') (s s' : σ) :
    (orb ω (cc B) s : FM n A) * orb ω (cs B') s' = - (orb ω (cs B') s' * orb ω (cc B) s) := by
  apply eq_neg_of_add_eq_zero_left
  unfold orb; rw [anti_sum]
  refine sum_eq_zero fun p _ => sum_eq_zero fun q _ => ?_
  have hne2 : (toLex (B, p) : Blk n ×ₗ A) ≠ toLex (B', q) := fun h' => h (congrArg (fun z => (ofLex z).1) h')
  unfold cc cs; rw [CAR_M.cd, ite_eq_right hne2, smul_zero]

theorem evR_Ham {R : Matrix A A ℝ} {κ : Bil A} (hκ : SelfDual R e κ) (hω : ∀ s b, ∑ a, ω s a * e a * R a b = ω s b) :
    evR R ((model n e e_sq ω J hJ 1).Ham κ) = Hlit κ ω J := by
  show evR R (∑ B, onBlock n e B κ - ∑ b : Bnd n, ∑ i : σ ×ₗ Bool, (J (ofLex i).1 * sT b) •
    ((model n e e_sq ω J hJ 1).psi (pT b) i * (model n e e_sq ω J hJ 1).psi (qT b) i)) = _
  unfold Hlit
  simp only [map_sub, map_sum, map_smul, map_mul, evR_onBlock hκ, evR_psi e e_sq ω J hJ hω]
  congr 1
  refine sum_congr rfl fun b _ => ?_
  rw [← Equiv.sum_comp (toLex : σ × Bool ≃ σ ×ₗ Bool), Fintype.sum_prod_type, smul_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool]
  have hpq := shift_ne b
  have hs := evT_shift b.1 b.2
  cases hB : evT b.1
  · have h1 : pT b = shift b.1 b.2 := by unfold pT; rw [hB]; rfl
    have h2 : qT b = b.1 := by unfold qT; rw [hB]; rfl
    rw [hB] at hs
    simp only [h1, h2, ψlit, ofLex_toLex, hs, hB, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    rw [mul_neg, orb_anti ω hpq.symm, neg_neg, ← smul_add, smul_smul, mul_comm (sT b), add_comm]
  · have h1 : pT b = b.1 := by unfold pT; rw [hB]; rfl
    have h2 : qT b = shift b.1 b.2 := by unfold qT; rw [hB]; rfl
    rw [hB] at hs
    simp only [h1, h2, ψlit, ofLex_toLex, hs, hB, Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    rw [mul_neg, orb_anti ω hpq, neg_neg, ← smul_add, smul_smul, mul_comm (sT b)]

theorem evR_constraint {R : Matrix A A ℝ} {q : Bil A} (hq : SelfDual R e q) : evR R (constraint n e q) = Clit q := by
  unfold constraint Clit
  rw [map_list_prod, List.map_map]
  exact congrArg List.prod (List.map_congr_left fun B _ => evR_onBlock hq B)

theorem evR_proj {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {r : ℕ} (hr : r ≤ Fintype.card (Blk n × A)) :
    evR R (Sys.proj (Blk n) A r) = (cardP r : FM n A) := by
  have h1 : evR R (Sys.Num (Blk n) A) = diagonal fun ξ : Finset (Blk n ×ₗ A) => (ξ.card : ℝ) := by
    rw [← sum_dM_cM]
    unfold Sys.Num
    rw [map_sum, Fintype.sum_prod_type, ← Equiv.sum_comp (toLex : Blk n × A ≃ Blk n ×ₗ A), Fintype.sum_prod_type]
    refine sum_congr rfl fun B _ => ?_
    have h2 : (TT R B)ᵀ * TT R B = 1 := mul_eq_one_comm.1 (TT_orth hR B)
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (num_ren h2 (cc B) (cs B))
    rw [map_mul]
    exact congrArg₂ (· * ·) (evR_gn R B a true) (evR_gn R B a false)
  unfold Sys.proj
  rw [← Polynomial.aeval_algHom_apply, h1, aeval_diagonal, cardP]
  congr 1; funext ξ
  exact Sys.lag_eval hr ((card_le_univ ξ).trans (le_of_eq (Fintype.card_congr ofLex)))

/-- **The mirror form as a theorem.**  If the renaming `R` of the modes on the odd blocks carries `k` to its particle-hole image and respects the
contact orbitals, one orthogonal matrix `U` carries the Hamiltonian, the letters, the constraint and the projections of the mirror form to those of the
textbook form. -/
theorem mirror_form {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {κ : Bil A} (hκ : SelfDual R e κ)
    (hω : ∀ s b, ∑ a, ω s a * e a * R a b = ω s b) :
    ∃ U : FM n A, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ U * Sys.op ((model n e e_sq ω J hJ 1).Ham κ) * Uᵀ = Hlit κ ω J ∧
      (∀ B i, U * Sys.op ((model n e e_sq ω J hJ 1).psi B i) * Uᵀ = ψlit ω B i) ∧
      (∀ q, SelfDual R e q → U * Sys.op (constraint n e q) * Uᵀ = Clit q) ∧
      (∀ q, SelfDual R e q → ∀ r, r ≤ Fintype.card (Blk n × A) →
        U * Sys.op (constraint n e q * Sys.proj (Blk n) A r) * Uᵀ = Clit q * cardP r) := by
  obtain ⟨U, h, h', hc, hd⟩ := car_orthogonal (car_R (n := n) hR) (cR_transpose R) cM_transpose
  refine ⟨U, h, h', ?_, fun B i => ?_, fun q hq => ?_, fun q hq r hr => ?_⟩
  · rw [conj_ev h h' hc hd, evR_Ham e e_sq ω J hJ hκ hω]
  · rw [conj_ev h h' hc hd, evR_psi e e_sq ω J hJ hω]
  · rw [conj_ev h h' hc hd, evR_constraint e hq]
  · rw [conj_ev h h' hc hd, map_mul, evR_constraint e hq, evR_proj hR hr]

end PG
