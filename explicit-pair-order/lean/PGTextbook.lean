import PGLit

/-!
# The theorems for the textbook Hamiltonian `Hlit`

Hypotheses on one block only (`Good`): `κ` real symmetric and number conserving; `q` (the constraint) a symmetric projection that commutes with `κ`, with the number
and with the contact orbitals; a renaming `R` with `SelfDual R e κ`, `SelfDual R e q`; `∏_B q_B ≠ 0`.

* `GD_textbook`: every `β > 0`, all numbers (`half = false`) or half filling (`half = true`), with `Z > 0`.
* `E_ge_half`: the lowest eigenvalue of `H` on the constrained space lies at half filling, `E(N) ≥ E(half)` for every `N`.
* `GD_ground`: the same inequality for the average over the ground vectors at half filling, for every length `τ` of the interval of times.
-/

open GD Matrix Finset Filter Topology MeasureTheory

noncomputable section

namespace PG

section Conj
variable {m Bl I : Type} [Fintype m] [DecidableEq m] [Fintype I]

theorem XXm_conj {U : Matrix m m ℝ} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) (E : Bl → ℝ) (g : I → ℝ) (ψ : Bl → I → Matrix m m ℝ)
    (Q H : Matrix m m ℝ) (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) (B B' : Bl) :
    XXm E g (fun B i => U * ψ B i * Uᵀ) (fun X => trace (U * Q * Uᵀ * X)) (U * H * Uᵀ) β w B B'
      = XXm E g ψ (fun X => trace (Q * X)) H β w B B' := by
  have e : ∀ i : Fin 4 → I, ![U * ψ B (i 0) * Uᵀ, U * ψ B (i 1) * Uᵀ, U * ψ B' (i 2) * Uᵀ, U * ψ B' (i 3) * Uᵀ]
      = fun j => U * (![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)] j) * Uᵀ := fun i => by
    funext j; fin_cases j <;> rfl
  unfold XXm
  simp only [e, TO_conj h h']

theorem XXm_smul (c : ℝ) (E : Bl → ℝ) (g : I → ℝ) (ψ : Bl → I → Matrix m m ℝ) (tr : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (β : ℝ)
    (w : I → I → ℝ → ℝ → ℝ) (B B' : Bl) : XXm E g ψ (fun X => c * tr X) H β w B B' = c * XXm E g ψ tr H β w B B' := by
  unfold XXm
  have e2 : ∀ (i : Fin 4 → I), (∫ t in cube β 4, g (i 0) * g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (g (i 2) * g (i 3) * w (i 2) (i 3) (t 2) (t 3))
      * TO (fun X => c * tr X) H β t ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)])
      = c * ∫ t in cube β 4, g (i 0) * g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (g (i 2) * g (i 3) * w (i 2) (i 3) (t 2) (t 3))
      * TO tr H β t ![ψ B (i 0), ψ B (i 1), ψ B' (i 2), ψ B' (i 3)] := fun i => by
    rw [← integral_const_mul]; congr 1; funext t; rw [TO_smul]; ring
  simp only [e2, ← mul_sum]; ring

theorem TKm_smul {d : ℕ} {n : Fin d → ℕ} [∀ μ, NeZero (n μ)] (c : ℝ) (E : Blk n → ℝ) (g : I → ℝ) (ψ : Blk n → I → Matrix m m ℝ)
    (tr : Matrix m m ℝ → ℝ) (H : Matrix m m ℝ) (β : ℝ) (w : I → I → ℝ → ℝ → ℝ) (h : Bnd n → ℝ) :
    TKm E g ψ (fun X => c * tr X) H β w h = c * TKm E g ψ tr H β w h := by
  unfold TKm; rw [mul_sum]; refine sum_congr rfl fun b _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun b' _ => ?_
  simp only [XXm_smul]; ring

theorem trace_conj_exp {U : Matrix m m ℝ} (h : U * Uᵀ = 1) (h' : Uᵀ * U = 1) (Q H : Matrix m m ℝ) (x : ℝ) :
    trace (U * Q * Uᵀ * NormedSpace.exp (x • (U * H * Uᵀ))) = trace (Q * NormedSpace.exp (x • H)) := by
  have k : ∀ X, Uᵀ * (U * X) = X := fun X => by rw [← mul_assoc, h', one_mul]
  rw [exp_conj' h]
  have e2 : U * Q * Uᵀ * (U * NormedSpace.exp (x • H) * Uᵀ) = U * (Q * NormedSpace.exp (x • H) * Uᵀ) := by simp only [mul_assoc, k]
  rw [e2, trace_mul_comm, mul_assoc, h', mul_one]

end Conj

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)] {A σ : Type} [Fintype A] [LinearOrder A] [Fintype σ] [LinearOrder σ]

theorem TKc_eq (S : Sys (Blk n) (Bnd n) A (σ ×ₗ Bool)) (κ : Bil A) (β : ℝ) (w : σ ×ₗ Bool → σ ×ₗ Bool → ℝ → ℝ → ℝ) (h : Bnd n → ℝ) :
    TKc S κ β w h = TKm S.eps S.g (fun B i => Sys.op (S.psi B i)) (fun X => trace (Sys.op S.top * X)) (Sys.op (S.Ham κ)) β w h := rfl

/-- `P_*`: the constraint, for `half = true` times the projection onto half filling of all modes. -/
def Qlit (q : Bil A) (half : Bool) : FM n A := if half then Clit q * cardP (Fintype.card (Blk n × A) / 2) else Clit q

section Main
variable [NeZero d] [Nonempty σ] {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {e : A → ℝ} (e_sq : ∀ a, e a * e a = 1) {κ q : Bil A}
  (hκ : SelfDual R e κ) (hq : SelfDual R e q) {ω : σ → A → ℝ} (hω : ∀ s b, ∑ a, ω s a * e a * R a b = ω s b)
  {J : σ → ℝ} (hJ : ∀ s, 0 ≤ J s)

include hR e_sq hκ hq hω hJ in
/-- Gaussian domination for `Hlit`, product form (no hypothesis on symmetry or on the number of particles). -/
theorem GD_product (half : Bool) {β : ℝ} (hβ : 0 < β) {w : σ ×ₗ Bool → σ ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Weight β w) (h : Bnd n → ℝ) :
    TKm epsB (fun i => J (ofLex i).1) (ψlit ω) (fun X => trace (Qlit q half * X)) (Hlit κ ω J) β w h
      ≤ (1 / 2 : ℝ) * wnm (fun i : σ ×ₗ Bool => J (ofLex i).1) β w * (∑ b, h b ^ 2) * trace (Qlit (n := n) q half * NormedSpace.exp (-β • Hlit κ ω J)) := by
  obtain ⟨U, h1, h2, hH, hψ, hC, hCP⟩ := mirror_form (n := n) e e_sq ω J hJ hR hκ hω
  obtain ⟨c, hc⟩ := hw.bdd
  have h0 := (theorem_GD_star (n := n) e e_sq κ q half ω J hJ hβ w hw.anti hc hw.cont h).2
  have eQ : U * Sys.op (PStar n e q half) * Uᵀ = Qlit q half := by
    cases half
    · exact hC q hq
    · exact hCP q hq _ (Nat.div_le_self _ _)
  have eZ : (model n e e_sq ω J hJ (PStar n e q half)).Zc κ β = trace (Qlit (n := n) q half * NormedSpace.exp (-β • Hlit κ ω J)) := by
    rw [← eQ, ← hH, trace_conj_exp h1 h2]; rfl
  have eT : TKc (model n e e_sq ω J hJ (PStar n e q half)) κ β w h
      = TKm epsB (fun i => J (ofLex i).1) (ψlit ω) (fun X => trace (Qlit q half * X)) (Hlit κ ω J) β w h := by
    rw [TKc_eq]
    have hψ' : (ψlit ω : Blk n → σ ×ₗ Bool → FM n A) = fun B i => U * Sys.op ((model n e e_sq ω J hJ 1).psi B i) * Uᵀ := by
      funext B i; exact (hψ B i).symm
    rw [← eQ, ← hH, hψ']
    unfold TKm
    simp only [XXm_conj h1 h2]
    rfl
  rw [eZ, eT] at h0
  exact h0

include hR e_sq hκ hq hω hJ in
/-- `Tr C P_(r) e^{-βH} ≤ Tr C P_(half) e^{-βH}`. -/
theorem number_textbook {β : ℝ} (hβ : 0 < β) {r : ℕ} (hr : r ≤ Fintype.card (Blk n × A)) :
    trace (Clit (n := n) q * cardP r * NormedSpace.exp (-β • Hlit κ ω J)) ≤ trace (Qlit (n := n) q true * NormedSpace.exp (-β • Hlit κ ω J)) := by
  obtain ⟨U, h1, h2, hH, _, _, hCP⟩ := mirror_form (n := n) e e_sq ω J hJ hR hκ hω
  have h0 := number_le_half (n := n) e e_sq κ q ω J hJ hβ hr
  have e1 := hCP q hq r hr
  have e2 : U * Sys.op (PStar n e q true) * Uᵀ = Qlit q true := hCP q hq _ (Nat.div_le_self _ _)
  rw [← e1, ← e2, ← hH, trace_conj_exp h1 h2, trace_conj_exp h1 h2]
  exact h0

end Main

/-! ## Conditions on one block -/

/-- Conditions on the operators of ONE block, as identities in every algebra with the canonical relations. -/
structure Good (κ q : Bil A) (ω : σ → A → ℝ) : Prop where
  κ_symm : ∀ (m : Type) [Fintype m] [DecidableEq m] (c : A → Matrix m m ℝ), CAR c (fun a => (c a)ᵀ) → (evB c (fun a => (c a)ᵀ) κ).IsSymm
  q_symm : ∀ (m : Type) [Fintype m] [DecidableEq m] (c : A → Matrix m m ℝ), CAR c (fun a => (c a)ᵀ) → (evB c (fun a => (c a)ᵀ) q).IsSymm
  κ_num : ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → Commute (∑ a, d a * c a) (evB c d κ)
  q_num : ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → Commute (∑ a, d a * c a) (evB c d q)
  q_idem : ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → evB c d q * evB c d q = evB c d q
  q_κ : ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → Commute (evB c d q) (evB c d κ)
  q_orb : ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → ∀ s, Commute (evB c d q) (orb ω c s) ∧ Commute (evB c d q) (orb ω d s)

section Cond

theorem cs_eq (B : Blk n) : (cs B : A → FM n A) = fun a => (cc B a)ᵀ := by funext a; exact (cM_transpose _).symm

theorem car_block' (B : Blk n) : CAR (cc B : A → FM n A) (fun a => (cc B a)ᵀ) := by rw [← cs_eq]; exact car_block B

/-- One operator of a block. -/
def g1 (B : Blk n) (o : A × Bool) : FM n A := if o.2 then cs B o.1 else cc B o.1

theorem g1_anti {B B' : Blk n} (h : B ≠ B') (o o' : A × Bool) : (g1 B o : FM n A) * g1 B' o' = - (g1 B' o' * g1 B o) := by
  obtain ⟨a, t⟩ := o; obtain ⟨a', t'⟩ := o'
  have hne : (toLex (B, a) : Blk n ×ₗ A) ≠ toLex (B', a') := fun h' => h (congrArg (fun z => (ofLex z).1) h')
  apply eq_neg_of_add_eq_zero_left
  unfold g1 cc cs
  cases t <;> cases t' <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · exact CAR_M.cc _ _
  · rw [CAR_M.cd, ite_eq_right hne]
  · rw [add_comm, CAR_M.cd, ite_eq_right hne.symm]
  · exact CAR_M.dd _ _

theorem evB_commute {B : Blk n} {T : FM n A} (hT : ∀ o o', Commute (g1 B o * g1 B o') T) (Y : Bil A) : Commute (evB (cc B) (cs B) Y) T := by
  induction Y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact Algebra.commutes r T
  | grade1 i => unfold evB; rw [FreeAlgebra.lift_ι_apply]; exact hT i.1 i.2
  | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add]; exact ha.add_left hb

/-- An even operator commutes with every single operator of another block. -/
theorem evB_commute_g1 {B B' : Blk n} (h : B ≠ B') (Y : Bil A) (o : A × Bool) : Commute (evB (cc B) (cs B) Y : FM n A) (g1 B' o) :=
  evB_commute (fun o1 o2 => by
    show g1 B o1 * g1 B o2 * g1 B' o = g1 B' o * (g1 B o1 * g1 B o2)
    rw [mul_assoc, g1_anti h, mul_neg, ← mul_assoc, g1_anti h, neg_mul, neg_neg, mul_assoc]) Y

theorem evB_commute_evB {B B' : Blk n} (h : B ≠ B') (Y Y' : Bil A) :
    Commute (evB (cc B) (cs B) Y : FM n A) (evB (cc B') (cs B') Y') :=
  (evB_commute (fun o1 o2 => ((evB_commute_g1 h Y o1).mul_right (evB_commute_g1 h Y o2)).symm) Y').symm

theorem evB_commute_orb {B B' : Blk n} (h : B ≠ B') (Y : Bil A) (ω : σ → A → ℝ) (s : σ) :
    Commute (evB (cc B) (cs B) Y : FM n A) (orb ω (cc B') s) ∧ Commute (evB (cc B) (cs B) Y : FM n A) (orb ω (cs B') s) := by
  unfold orb
  exact ⟨Commute.sum_right _ _ _ fun a _ => (evB_commute_g1 h Y (a, false)).smul_right _,
    Commute.sum_right _ _ _ fun a _ => (evB_commute_g1 h Y (a, true)).smul_right _⟩

/-- The number of particles. -/
def numM : FM n A := diagonal fun ξ => (ξ.card : ℝ)

theorem numM_eq : (numM : FM n A) = ∑ B : Blk n, ∑ a, cs B a * cc B a := by
  unfold numM; rw [← sum_dM_cM, ← Equiv.sum_comp (toLex : Blk n × A ≃ Blk n ×ₗ A), Fintype.sum_prod_type]; rfl

theorem numM_cs (B : Blk n) (a : A) : (numM : FM n A) * cs B a = cs B a * numM + cs B a := by
  have h : ∀ y : Blk n ×ₗ A, dM y * cM y * dM (toLex (B, a)) = dM (toLex (B, a)) * (dM y * cM y) + if y = toLex (B, a) then dM y else 0 := by
    intro y
    have h1 : cM y * dM (toLex (B, a)) = (if y = toLex (B, a) then 1 else 0) - dM (toLex (B, a)) * cM y := eq_sub_of_add_eq (CAR_M.cd _ _)
    have h2 : dM y * dM (toLex (B, a)) = - (dM (toLex (B, a)) * dM y) := eq_neg_of_add_eq_zero_left (CAR_M.dd _ _)
    rw [mul_assoc, h1, mul_sub, ← mul_assoc, h2, neg_mul, sub_neg_eq_add, mul_assoc, add_comm]
    congr 1
    split_ifs <;> simp
  unfold numM cs
  rw [← sum_dM_cM, sum_mul, mul_sum]
  simp only [h, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

theorem numM_symm : (numM : FM n A).IsSymm := by unfold numM; exact isSymm_diagonal _

theorem numM_cc (B : Blk n) (a : A) : (numM : FM n A) * cc B a = cc B a * numM - cc B a := by
  have h := congrArg transpose (numM_cs (n := n) (A := A) B a)
  have e : (cs B a : FM n A)ᵀ = cc B a := by rw [cs_eq]; exact transpose_transpose _
  rw [transpose_mul, transpose_add, transpose_mul, e, numM_symm.eq] at h
  rw [h]; abel

theorem numM_hop (ω : σ → A → ℝ) (B B' : Blk n) (s : σ) : Commute (numM : FM n A) (orb ω (cs B) s * orb ω (cc B') s) := by
  have h1 : (numM : FM n A) * orb ω (cs B) s = orb ω (cs B) s * numM + orb ω (cs B) s := by
    unfold orb; rw [mul_sum, sum_mul, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [mul_smul_comm, numM_cs, smul_mul_assoc, smul_add]
  have h2 : (numM : FM n A) * orb ω (cc B') s = orb ω (cc B') s * numM - orb ω (cc B') s := by
    unfold orb; rw [mul_sum, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by rw [mul_smul_comm, numM_cc, smul_mul_assoc, smul_sub]
  show numM * (orb ω (cs B) s * orb ω (cc B') s) = orb ω (cs B) s * orb ω (cc B') s * numM
  rw [← mul_assoc, h1, add_mul, mul_assoc, h2, mul_sub, sub_add_cancel, mul_assoc]

theorem numM_evB {Y : Bil A} (hY : ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → Commute (∑ a, d a * c a) (evB c d Y)) (B : Blk n) :
    Commute (numM : FM n A) (evB (cc B) (cs B) Y) := by
  rw [numM_eq]
  refine Commute.sum_left _ _ _ fun B' _ => ?_
  by_cases h : B = B'
  · subst h; exact hY _ _ _ (car_block B)
  · exact Commute.sum_left _ _ _ fun a _ => ((evB_commute_g1 h Y (a, true)).mul_right (evB_commute_g1 h Y (a, false))).symm

theorem cardP_commute {X : FM n A} (h : Commute (numM : FM n A) X) (r : ℕ) : Commute (cardP r : FM n A) X := by
  show cardP r * X = X * cardP r
  ext ξ η
  have h1 : (numM * X : FM n A) ξ η = (X * numM : FM n A) ξ η := by rw [h.eq]
  unfold numM at h1
  rw [diagonal_mul, mul_diagonal] at h1
  unfold cardP
  rw [diagonal_mul, mul_diagonal]
  by_cases hx : X ξ η = 0
  · rw [hx]; ring
  · have h2 : (ξ.card : ℝ) = η.card := mul_right_cancel₀ hx (by rw [h1, mul_comm])
    have h3 : ξ.card = η.card := by exact_mod_cast h2
    rw [h3, mul_comm]

variable {κ q : Bil A} {ω : σ → A → ℝ} (G : Good κ q ω) (J : σ → ℝ)
include G

theorem Hlit_symm : (Hlit κ ω J : FM n A).IsSymm := by
  have ho : ∀ (B : Blk n) s, (orb ω (cs B) s : FM n A)ᵀ = orb ω (cc B) s := fun B s => by
    unfold orb; rw [transpose_sum]
    exact sum_congr rfl fun a _ => by rw [transpose_smul, cs_eq]; simp
  have ho' : ∀ (B : Blk n) s, (orb ω (cc B) s : FM n A)ᵀ = orb ω (cs B) s := fun B s => by rw [← ho, transpose_transpose]
  unfold Hlit Matrix.IsSymm
  rw [transpose_sub, transpose_sum, transpose_sum]
  congr 1
  · refine sum_congr rfl fun B _ => ?_
    have := G.κ_symm _ _ (car_block' (n := n) B)
    rw [← cs_eq] at this; exact this
  · refine sum_congr rfl fun b _ => ?_
    rw [transpose_smul, transpose_sum]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [transpose_smul, transpose_add, transpose_mul, transpose_mul, ho, ho', ho, ho', add_comm]

theorem Clit_symm_idem : (Clit q : FM n A).IsSymm ∧ (Clit q * Clit q : FM n A) = Clit q := by
  have key : ∀ l : List (Blk n), l.Nodup → ((l.map fun B => (evB (cc B) (cs B) q : FM n A)).prod).IsSymm ∧
      (l.map fun B => (evB (cc B) (cs B) q : FM n A)).prod * (l.map fun B => (evB (cc B) (cs B) q : FM n A)).prod
        = (l.map fun B => (evB (cc B) (cs B) q : FM n A)).prod := by
    intro l
    induction l with
    | nil => intro _; simp [Matrix.isSymm_one]
    | cons B l ih =>
      intro hl
      obtain ⟨hB, hl'⟩ := List.nodup_cons.1 hl
      obtain ⟨i1, i2⟩ := ih hl'
      rw [List.map_cons, List.prod_cons]
      set P := (l.map fun B => (evB (cc B) (cs B) q : FM n A)).prod
      have hc : Commute (evB (cc B) (cs B) q : FM n A) P := Commute.list_prod_right _ _ fun y hy => by
        obtain ⟨B', hB', rfl⟩ := List.mem_map.1 hy
        exact evB_commute_evB (fun h => hB (by rw [h]; exact hB')) q q
      have hs := G.q_symm _ _ (car_block' (n := n) B)
      rw [← cs_eq] at hs
      constructor
      · rw [Matrix.IsSymm, transpose_mul, i1.eq, hs.eq, hc.eq]
      · rw [mul_assoc, ← mul_assoc P, ← hc.eq, mul_assoc _ P, i2, ← mul_assoc, G.q_idem _ _ _ (car_block B)]
  exact key _ (nodup_toList _)

theorem Clit_commute_Hlit : Commute (Clit q : FM n A) (Hlit κ ω J) := by
  unfold Clit
  refine Commute.list_prod_left _ _ fun y hy => ?_
  obtain ⟨B, _, rfl⟩ := List.mem_map.1 hy
  have ho : ∀ B' s, Commute (evB (cc B) (cs B) q : FM n A) (orb ω (cc B') s) ∧ Commute (evB (cc B) (cs B) q : FM n A) (orb ω (cs B') s) := by
    intro B' s
    by_cases h : B = B'
    · subst h; exact G.q_orb _ _ _ (car_block B) s
    · exact evB_commute_orb h q ω s
  unfold Hlit
  refine Commute.sub_right (Commute.sum_right _ _ _ fun B' _ => ?_) (Commute.sum_right _ _ _ fun b _ =>
    Commute.smul_right (Commute.sum_right _ _ _ fun s _ => Commute.smul_right
      (((ho _ s).2.mul_right (ho _ s).1).add_right ((ho _ s).2.mul_right (ho _ s).1)) _) _)
  by_cases h : B = B'
  · subst h; exact G.q_κ _ _ _ (car_block B)
  · exact evB_commute_evB h q κ

theorem numM_Hlit : Commute (numM : FM n A) (Hlit κ ω J) := by
  unfold Hlit
  exact Commute.sub_right (Commute.sum_right _ _ _ fun B' _ => numM_evB G.κ_num B') (Commute.sum_right _ _ _ fun b _ =>
    Commute.smul_right (Commute.sum_right _ _ _ fun s _ => Commute.smul_right ((numM_hop ω _ _ s).add_right (numM_hop ω _ _ s)) _) _)

theorem numM_Clit : Commute (numM : FM n A) (Clit q) := by
  unfold Clit
  refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨B, _, rfl⟩ := List.mem_map.1 hy
  exact numM_evB G.q_num B

theorem Qlit_symm_idem (half : Bool) : (Qlit q half : FM n A).IsSymm ∧ (Qlit q half * Qlit q half : FM n A) = Qlit q half ∧
    Commute (Qlit q half : FM n A) (Hlit κ ω J) := by
  obtain ⟨h1, h2⟩ := Clit_symm_idem (n := n) G
  cases half
  · exact ⟨h1, h2, Clit_commute_Hlit G J⟩
  · have hc := cardP_commute (numM_Clit (n := n) G) (Fintype.card (Blk n × A) / 2)
    have hP : (cardP (Fintype.card (Blk n × A) / 2) : FM n A).IsSymm := isSymm_diagonal _
    have hP2 : (cardP (Fintype.card (Blk n × A) / 2) * cardP (Fintype.card (Blk n × A) / 2) : FM n A) = cardP (Fintype.card (Blk n × A) / 2) := by
      unfold cardP; rw [diagonal_mul_diagonal]; congr 1; funext ξ; split_ifs <;> simp
    refine ⟨?_, ?_, ?_⟩
    · show (Clit q * cardP _ : FM n A)ᵀ = Clit q * cardP _
      rw [transpose_mul, h1.eq, hP.eq, hc.eq]
    · show (Clit q * cardP _ * (Clit q * cardP _) : FM n A) = Clit q * cardP _
      rw [mul_assoc, ← mul_assoc (cardP _), hc.eq, mul_assoc _ (cardP _), hP2, ← mul_assoc, h2]
    · exact (Clit_commute_Hlit G J).mul_left (cardP_commute (numM_Hlit G J) _)

end Cond

/-! ## The theorems of the papers -/

section Final
variable [NeZero d] [Nonempty σ] {R : Matrix A A ℝ} (hR : R * Rᵀ = 1) {e : A → ℝ} (e_sq : ∀ a, e a * e a = 1) {κ q : Bil A}
  (hκ : SelfDual R e κ) (hq : SelfDual R e q) {ω : σ → A → ℝ} (hω : ∀ s b, ∑ a, ω s a * e a * R a b = ω s b)
  {J : σ → ℝ} (hJ : ∀ s, 0 ≤ J s) (G : Good κ q ω) (hne : (Clit q : FM n A) ≠ 0)
include hR e_sq hκ hq hω hJ G hne

omit [Nonempty σ] [NeZero d] hR e_sq hκ hq hω hJ in
theorem Z_full_pos (β : ℝ) : 0 < trace (Clit (n := n) q * NormedSpace.exp (-β • Hlit κ ω J)) :=
  trace_proj_exp_pos (Clit_symm_idem G).1 (Clit_symm_idem G).2 hne ((Hlit_symm G J).smul (-β))

/-- `Tr C e^{-βH} ≤ (number of sectors) Tr C P_(half) e^{-βH}`. -/
theorem Z_full_le {β : ℝ} (hβ : 0 < β) : trace (Clit (n := n) q * NormedSpace.exp (-β • Hlit κ ω J))
    ≤ ((Fintype.card (Blk n × A) + 1 : ℕ) : ℝ) * trace (Qlit (n := n) q true * NormedSpace.exp (-β • Hlit κ ω J)) := by
  have h1 : (∑ r ∈ range (Fintype.card (Blk n × A) + 1), cardP r : FM n A) = 1 := by
    ext ξ η
    rw [Matrix.sum_apply, one_apply]
    by_cases h : ξ = η
    · subst h
      have hc : ξ.card ∈ range (Fintype.card (Blk n × A) + 1) :=
        mem_range.2 (Nat.lt_succ_of_le ((card_le_univ ξ).trans (le_of_eq (Fintype.card_congr ofLex))))
      simp only [cardP, diagonal_apply_eq, sum_ite_eq, ite_true]
      rw [ite_eq_left hc]
    · simp [cardP, diagonal_apply, h]
  have h2 : trace (Clit (n := n) q * NormedSpace.exp (-β • Hlit κ ω J))
      = ∑ r ∈ range (Fintype.card (Blk n × A) + 1), trace (Clit (n := n) q * cardP r * NormedSpace.exp (-β • Hlit κ ω J)) := by
    rw [← trace_sum, ← sum_mul, ← mul_sum, h1, mul_one]
  rw [h2]
  refine (sum_le_card_nsmul _ _ _ fun r hr => number_textbook hR e_sq hκ hq hω hJ hβ (Nat.lt_succ_iff.1 (mem_range.1 hr))).trans (le_of_eq ?_)
  rw [card_range, nsmul_eq_mul]

/-- **`Z > 0`** at every `β > 0`, for all numbers of particles and at half filling. -/
theorem Z_pos (half : Bool) {β : ℝ} (hβ : 0 < β) : 0 < trace (Qlit (n := n) q half * NormedSpace.exp (-β • Hlit κ ω J)) := by
  have h1 := Z_full_pos (n := n) (J := J) G hne β
  cases half
  · exact h1
  · have h2 := Z_full_le (n := n) hR e_sq hκ hq hω hJ G hne hβ
    exact pos_of_mul_pos_right (h1.trans_le h2) (Nat.cast_nonneg _)

/-- **Gaussian domination, positive temperature.**  `⟨T K_h²⟩ ≤ (1/2) |w|² ∑ h_b²`, `⟨X⟩ = Tr P_* X.. e^{-βH} / Tr P_* e^{-βH}`. -/
theorem GD_textbook (half : Bool) {β : ℝ} (hβ : 0 < β) {w : σ ×ₗ Bool → σ ×ₗ Bool → ℝ → ℝ → ℝ} (hw : Weight β w) (h : Bnd n → ℝ) :
    TKm epsB (fun i => J (ofLex i).1) (ψlit ω)
        (fun X => (trace (Qlit (n := n) q half * NormedSpace.exp (-β • Hlit κ ω J)))⁻¹ * trace (Qlit q half * X)) (Hlit κ ω J) β w h
      ≤ (1 / 2 : ℝ) * wnm (fun i : σ ×ₗ Bool => J (ofLex i).1) β w * ∑ b, h b ^ 2 := by
  have hZ := Z_pos (n := n) hR e_sq hκ hq hω hJ G hne half hβ
  have h1 := GD_product hR e_sq hκ hq hω hJ half hβ hw h
  rw [TKm_smul, inv_mul_le_iff₀ hZ]
  exact h1.trans (le_of_eq (mul_comm _ _))

/-- **`E(N) ≥ E(half filling)`.**  There is an eigenvector `u` of `H` with the constraint and at half filling of all modes whose eigenvalue `E0` is a lower bound of
`H` on all vectors with the constraint, whatever their number of particles. -/
theorem E_ge_half : ∃ (E0 : ℝ) (u : Finset (Blk n ×ₗ A) → ℝ), u ≠ 0 ∧ (Clit q : FM n A) *ᵥ u = u ∧
    (∀ ξ, ξ.card ≠ Fintype.card (Blk n × A) / 2 → u ξ = 0) ∧ (Hlit κ ω J : FM n A) *ᵥ u = E0 • u ∧
    ∀ v, (Clit q : FM n A) *ᵥ v = v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Hlit κ ω J : FM n A) *ᵥ v) := by
  obtain ⟨c1, c2⟩ := Clit_symm_idem (n := n) G
  obtain ⟨q1, q2, q3⟩ := Qlit_symm_idem (n := n) G J true
  obtain ⟨E0, u, h0, h1, h2, h3⟩ := lowest_of_traces (Hlit_symm (n := n) G J) c1 c2 hne q1 q2 q3.eq _
    (fun β hβ => Z_full_le (n := n) hR e_sq hκ hq hω hJ G hne hβ)
  have hc := cardP_commute (numM_Clit (n := n) G) (Fintype.card (Blk n × A) / 2)
  have eQ : (Qlit q true : FM n A) = Clit q * cardP (Fintype.card (Blk n × A) / 2) := rfl
  refine ⟨E0, u, h0, ?_, fun ξ hξ => ?_, h2, h3⟩
  · rw [← h1, mulVec_mulVec, eQ, ← mul_assoc, c2]
  · rw [← h1, eQ, ← hc.eq, ← mulVec_mulVec]
    unfold cardP; rw [mulVec_diagonal, ite_eq_right hξ, zero_mul]

/-- The same for every eigenvalue: an eigenvector of `H` with the constraint and any number of particles has eigenvalue at least `E0`. -/
theorem eigenvalue_ge_half : ∃ (E0 : ℝ) (u : Finset (Blk n ×ₗ A) → ℝ), u ≠ 0 ∧ (Clit q : FM n A) *ᵥ u = u ∧
    (∀ ξ, ξ.card ≠ Fintype.card (Blk n × A) / 2 → u ξ = 0) ∧ (Hlit κ ω J : FM n A) *ᵥ u = E0 • u ∧
    ∀ (E : ℝ) (v : Finset (Blk n ×ₗ A) → ℝ), v ≠ 0 → (Clit q : FM n A) *ᵥ v = v → (Hlit κ ω J : FM n A) *ᵥ v = E • v → E0 ≤ E := by
  obtain ⟨E0, u, h0, h1, h2, h3, h4⟩ := E_ge_half (n := n) hR e_sq hκ hq hω hJ G hne
  refine ⟨E0, u, h0, h1, h2, h3, fun E v hv hv1 hv2 => ?_⟩
  have h5 := h4 v hv1
  rw [hv2, dotProduct_smul, smul_eq_mul] at h5
  have h6 : 0 < v ⬝ᵥ v := lt_of_le_of_ne (sum_nonneg fun j _ => mul_self_nonneg _) fun h => hv (dotProduct_self_eq_zero.1 h.symm)
  exact le_of_mul_le_mul_right h5 h6

/-- **Gaussian domination in the ground state at half filling.**  `E0` is the lowest eigenvalue of `H` with the constraint, `P0` the projection onto the ground
vectors at half filling, `P0 ≠ 0`.  For every length `τ` and every weight on `(0,τ]²`:
`⟨T K_h²⟩_0 ≤ (1/2) |w|² ∑ h_b²` with `⟨X⟩_0 = Tr P0 X / Tr P0` and `H - E0` in the exponentials. -/
theorem GD_ground : ∃ (E0 : ℝ) (P0 : FM n A), P0.IsSymm ∧ P0 * P0 = P0 ∧ 0 < trace P0 ∧
    (∀ v, P0 *ᵥ v = v ↔ (Clit q : FM n A) *ᵥ v = v ∧ (∀ ξ, ξ.card ≠ Fintype.card (Blk n × A) / 2 → v ξ = 0) ∧ (Hlit κ ω J : FM n A) *ᵥ v = E0 • v) ∧
    (∀ v, (Clit q : FM n A) *ᵥ v = v → E0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ ((Hlit κ ω J : FM n A) *ᵥ v)) ∧
    ∀ τ : ℝ, 0 < τ → ∀ w : σ ×ₗ Bool → σ ×ₗ Bool → ℝ → ℝ → ℝ, Weight τ w → ∀ h : Bnd n → ℝ,
      TKm epsB (fun i => J (ofLex i).1) (ψlit ω) (fun X => (trace P0)⁻¹ * trace (P0 * X)) (Hlit κ ω J - E0 • 1) τ w h
        ≤ (1 / 2 : ℝ) * wnm (fun i : σ ×ₗ Bool => J (ofLex i).1) τ w * ∑ b, h b ^ 2 := by
  obtain ⟨c1, c2⟩ := Clit_symm_idem (n := n) G
  obtain ⟨q1, q2, q3⟩ := Qlit_symm_idem (n := n) G J true
  have hc := cardP_commute (numM_Clit (n := n) G) (Fintype.card (Blk n × A) / 2)
  have eQ : (Qlit q true : FM n A) = Clit q * cardP (Fintype.card (Blk n × A) / 2) := rfl
  have hfix : ∀ v, (Qlit q true : FM n A) *ᵥ v = v ↔ (Clit q : FM n A) *ᵥ v = v ∧ (∀ ξ, ξ.card ≠ Fintype.card (Blk n × A) / 2 → v ξ = 0) := by
    intro v
    constructor
    · intro h1
      refine ⟨?_, fun ξ hξ => ?_⟩
      · rw [← h1, mulVec_mulVec, eQ, ← mul_assoc, c2]
      · rw [← h1, eQ, ← hc.eq, ← mulVec_mulVec]
        unfold cardP; rw [mulVec_diagonal, ite_eq_right hξ, zero_mul]
    · rintro ⟨h1, h2⟩
      have h3 : (cardP (Fintype.card (Blk n × A) / 2) : FM n A) *ᵥ v = v := by
        funext ξ
        unfold cardP; rw [mulVec_diagonal]
        by_cases hξ : ξ.card = Fintype.card (Blk n × A) / 2
        · rw [ite_eq_left hξ, one_mul]
        · rw [ite_eq_right hξ, h2 ξ hξ, mul_zero]
      rw [eQ, ← mulVec_mulVec, h3, h1]
  obtain ⟨E0, u, h0, h1, h2, h3, h4⟩ := E_ge_half (n := n) hR e_sq hκ hq hω hJ G hne
  obtain ⟨P0, p1, p2, p3, p4⟩ := ground_limit (Hlit_symm (n := n) G J) q1 q2 q3.eq E0 (fun v hv => h4 v ((hfix v).1 hv).1)
  have hP0 : P0 ≠ 0 := by
    intro h
    have := (p3 u).2 ⟨(hfix u).2 ⟨h1, h2⟩, h3⟩
    rw [h, zero_mulVec] at this
    exact h0 this.symm
  have htr := trace_proj_pos p1 p2 hP0
  refine ⟨E0, P0, p1, p2, htr, fun v => ?_, h4, fun τ hτ w hw h => ?_⟩
  · rw [p3 v, hfix v, and_assoc]
  · have h5 := ground_GD (n := n) epsB (fun i : σ ×ₗ Bool => J (ofLex i).1) (ψlit ω) E0
      (fun β hβ w hw h => GD_product hR e_sq hκ hq hω hJ true hβ hw h) p4 hτ hw h
    rw [TKm_smul, inv_mul_le_iff₀ htr]
    exact h5.trans (le_of_eq (mul_comm _ _))

end Final

end PG
