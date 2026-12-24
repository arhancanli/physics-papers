import GDWords

/-!
# Finite Gaussian domination for blocks

`Sys` is the data of Section 4.1 of the paper: blocks, bonds from an even to an odd block, signs `s_b`, modes `A` with signs
`e_a`, and time steps `k` with a mode, a type, a weight `g_k ≥ 0` and an even operator `G_k` of one block.
`Mir` is one pair of planes: the reflection and the gauge of Lemma 4.3.  `finite_gaussian_domination` is the bound (4.7).
-/

open Finset Matrix
open scoped Kronecker

noncomputable section

namespace GD

/-! ## Time slots inside a step -/

/-- The slots of one step: insertions, the crossing letters, the evolution of the halves. -/
inductive Slot (D : Type) where
  | first : Slot D
  | letter : D → Slot D
  | last : Slot D

namespace Slot
variable {D : Type}

/-- Embedding that defines the order `first < letter d < last`. -/
def toW : Slot D → ℕ ×ₗ WithBot D
  | first => toLex (0, ⊥)
  | letter d => toLex (1, (d : WithBot D))
  | last => toLex (2, ⊥)

theorem toW_inj : Function.Injective (toW : Slot D → _) := by
  intro x y h
  cases x <;> cases y <;> simp_all [toW]

/-- Embedding that shows finiteness. -/
def toO : Slot D → Option (Option D)
  | first => none
  | letter d => some (some d)
  | last => some none

theorem toO_inj : Function.Injective (toO : Slot D → _) := by
  intro x y h
  cases x <;> cases y <;> simp_all [toO]

instance [LinearOrder D] : LinearOrder (Slot D) := LinearOrder.lift' toW toW_inj
instance [Fintype D] : Fintype (Slot D) := Fintype.ofInjective toO toO_inj

variable [LinearOrder D]
theorem lt_iff (x y : Slot D) : x < y ↔ toW x < toW y := Iff.rfl
theorem first_lt_letter (d : D) : first < letter d := by
  rw [lt_iff]; exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))
theorem first_lt_last : (first : Slot D) < last := by
  rw [lt_iff]; exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))
theorem letter_lt_last (d : D) : letter d < last := by
  rw [lt_iff]; exact Prod.Lex.toLex_lt_toLex.2 (Or.inl (by norm_num))
theorem letter_lt_letter {d d' : D} : letter d < letter d' ↔ d < d' := by
  rw [lt_iff]; simp [toW, Prod.Lex.toLex_lt_toLex]
theorem first_le (x : Slot D) : first ≤ x := by
  cases x
  · exact le_rfl
  · exact (first_lt_letter _).le
  · exact first_lt_last.le

end Slot

theorem letters_unique {α : Type} [Fintype α] [LinearOrder α] (l : List α) (h : l.Pairwise (· < ·))
    (hm : ∀ x, x ∈ l) : letters α = l :=
  List.SortedLT.eq_of_mem_iff (letters_pairwise.sortedLT) (h.sortedLT) fun x => by
    simp [hm x, mem_letters x]

theorem letters_slot {D : Type} [Fintype D] [LinearOrder D] :
    letters (Slot D) = Slot.first :: ((letters D).map Slot.letter ++ [Slot.last]) := by
  refine letters_unique _ ?_ ?_
  · rw [List.pairwise_cons, List.pairwise_append, List.pairwise_map]
    refine ⟨?_, ?_, List.pairwise_singleton _ _, ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx; exact Slot.first_lt_letter d
      · rw [List.mem_singleton.1 hx]; exact Slot.first_lt_last
    · exact (letters_pairwise (Λ := D)).imp fun h => Slot.letter_lt_letter.2 h
    · intro x hx y hy
      obtain ⟨d, _, rfl⟩ := List.mem_map.1 hx
      rw [List.mem_singleton.1 hy]; exact Slot.letter_lt_last d
  · intro x
    cases x
    · simp
    · simp [mem_letters]
    · simp

theorem letters_lex {K W : Type} [Fintype K] [LinearOrder K] [Fintype W] [LinearOrder W] :
    letters (K ×ₗ W) = (letters K).flatMap fun k => (letters W).map fun y => toLex (k, y) := by
  refine letters_unique _ ?_ ?_
  · rw [List.pairwise_flatMap]
    refine ⟨fun k _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (letters_pairwise (Λ := W))
      intro y y' h
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, h⟩)
    · refine (letters_pairwise (Λ := K)).imp fun {k k'} h x hx y hy => ?_
      obtain ⟨y1, _, rfl⟩ := List.mem_map.1 hx
      obtain ⟨y2, _, rfl⟩ := List.mem_map.1 hy
      exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)
  · intro x
    refine List.mem_flatMap.2 ⟨(ofLex x).1, mem_letters _, List.mem_map.2 ⟨(ofLex x).2, mem_letters _, ?_⟩⟩
    rfl

/-! ## The system of blocks -/

/-- Polynomials in products of two fermion operators of one block: all even operators of the block. -/
abbrev Bil (A : Type) := FreeAlgebra ℝ ((A × Bool) × (A × Bool))

/-- The data of Section 4.1.  `ev B`: the block `B` is even; the bond `b` joins the even block `p b` to the odd block `q b`;
`(o, o') = ((a,t),(a',t'))` in `Bil` stands for the product of the two operators, `t = true` for `c⁺`. -/
structure Sys (Bl Bd A K : Type) where
  ev : Bl → Bool
  p : Bd → Bl
  q : Bd → Bl
  hp : ∀ b, ev (p b) = true
  hq : ∀ b, ev (q b) = false
  s : Bd → ℝ
  e : A → ℝ
  e_sq : ∀ a, e a * e a = 1
  a : K → A
  ty : K → Bool
  g : K → ℝ
  g_nonneg : ∀ k, 0 ≤ g k
  G : K → Bil A

/-- `-1` for two operators of the same type: `β(c⁺_a c⁺_b) = - e_a e_b c_a c_b`, `β(c⁺_a c_b) = e_a e_b c_a c⁺_b`. -/
def bs (t t' : Bool) : ℝ := if t = t' then -1 else 1

namespace Sys
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] (S : Sys Bl Bd A K)

/-- The operator `c⁺_{B,a}` (`t = true`) or `c_{B,a}`. -/
def gn (B : Bl) (o : A × Bool) : Poly (Bl × A) := FreeAlgebra.ι ℝ ((B, o.1), o.2)

/-- `G_B` on an even block, `(β G)_B` on an odd block. -/
def plc (B : Bl) : Bil A →ₐ[ℝ] Poly (Bl × A) := FreeAlgebra.lift ℝ fun i =>
  if S.ev B then gn B i.1 * gn B i.2
    else (bs i.1.2 i.2.2 * (S.e i.1.1 * S.e i.2.1)) • (gn B (i.1.1, !i.1.2) * gn B (i.2.1, !i.2.2))

/-- The letter `ψ_B(k)`, formula (4.1). -/
def psi (B : Bl) (k : K) : Poly (Bl × A) :=
  if S.ev B then gn B (S.a k, S.ty k)
    else if S.ty k then S.e (S.a k) • gn B (S.a k, false) else - (S.e (S.a k) • gn B (S.a k, true))

/-- `𝒢_k = ∏_B (β^{|B|} G_k)_B`. -/
def Gk (k : K) : Poly (Bl × A) := ((univ : Finset Bl).toList.map fun B => S.plc B (S.G k)).prod

/-- `V_k = ∏_b (1 + g_k s_b ψ_B(k) ψ_{B'}(k))`. -/
def Vk (k : K) : Poly (Bl × A) :=
  ((univ : Finset Bd).toList.map fun b => 1 + (S.g k * S.s b) • (S.psi (S.p b) k * S.psi (S.q b) k)).prod

/-- The time-ordered product with the insertions `J k` at the steps. -/
def path (J : K → Poly (Bl × A)) : Poly (Bl × A) := ((letters K).map fun k => J k * S.Vk k * S.Gk k).prod

/-- The trace over the Fock space of all modes. -/
def Tr (J : K → Poly (Bl × A)) : ℝ :=
  LinearMap.trace ℝ (Fock (Bl ×ₗ A)) (GD.ev (fun i => an (toLex i)) (fun i => cr (toLex i)) (S.path J))

/-- `Z = Tr ∏ V_k 𝒢_k`. -/
def Z : ℝ := S.Tr fun _ => 1

/-- The two letters `ψ_B(k)`, `ψ_B(l)`. -/
def wd (B : Bl) (k l x : K) : Poly (Bl × A) := if x = k then S.psi B k else if x = l then S.psi B l else 1

/-- `ε_B`. -/
def eps (B : Bl) : ℝ := if S.ev B then 1 else -1

/-- `g_k g_l w(k,l)` for `k` before `l` in the product. -/
def cf (w : K → K → ℝ) (k l : K) : ℝ := if k < l then S.g k * S.g l * w k l else 0

/-- `𝒯[X_B X_{B'}]`, `X_B = ε_B ∑ g_k g_l w(k,l) ψ_B(k) ψ_B(l)`; `es (pairParity k l) k' l'` is the sign of the time order. -/
def XX (w : K → K → ℝ) (B B' : Bl) : ℝ := ∑ k, ∑ l, ∑ k', ∑ l',
  (S.eps B * S.cf w k l) * (S.eps B' * S.cf w k' l') *
    (es (Electrons.pairParity k l) k' l' * S.Tr fun x => S.wd B k l x * S.wd B' k' l' x)

/-- `|w|² = ∑ g_k g_l w(k,l)²`. -/
def wn (w : K → K → ℝ) : ℝ := ∑ k, ∑ l, S.g k * S.g l * w k l ^ 2

/-- `𝒯[K_b K_{b'}]`, `K_b = X_{p b} - X_{q b}`. -/
def KK (w : K → K → ℝ) (b b' : Bd) : ℝ :=
  S.XX w (S.p b) (S.p b') - S.XX w (S.p b) (S.q b') - S.XX w (S.q b) (S.p b') + S.XX w (S.q b) (S.q b')

end Sys

/-- One pair of planes: reflection `r` of the blocks, reflection `R` of the bonds, gauge `η` (Lemma 4.3; the gauge is `1` on the left). -/
structure Mir {Bl Bd A K : Type} (S : Sys Bl Bd A K) where
  left : Bl → Bool
  r : Bl → Bl
  rr : ∀ B, r (r B) = B
  left_r : ∀ B, left (r B) = !left B
  ev_r : ∀ B, S.ev (r B) = !S.ev B
  R : Reflection Bd
  s_neg : ∀ b, R.s b = -1
  side_left : ∀ b, R.side b = -1 → left (S.p b) = true ∧ left (S.q b) = true
  side_zero : ∀ b, R.side b = 0 → S.q b = r (S.p b)
  θp : ∀ b, R.side b = -1 → S.p (R.θ b) = r (S.q b)
  θq : ∀ b, R.side b = -1 → S.q (R.θ b) = r (S.p b)
  η : Bl → ℝ
  η_sq : ∀ B, η B * η B = 1
  gauge_left : ∀ b, R.side b = -1 → S.s (R.θ b) * (η (S.p b) * η (S.q b)) = S.s b
  gauge_p : ∀ b, R.side b = 0 → left (S.p b) = true → S.s b * η (S.p b) = 1
  gauge_q : ∀ b, R.side b = 0 → left (S.q b) = true → S.s b * η (S.q b) = -1

/-- The modes `(B, a)` with `B` in the left half. -/
structure HMode {Bl : Type} (left : Bl → Bool) (A : Type) where
  val : Bl ×ₗ A
  prop : left (ofLex val).1 = true

theorem HMode.val_inj {Bl A : Type} (left : Bl → Bool) :
    Function.Injective (HMode.val : HMode left A → Bl ×ₗ A) := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ h; cases h; rfl

instance {Bl A : Type} [LinearOrder Bl] [LinearOrder A] (left : Bl → Bool) : LinearOrder (HMode left A) :=
  LinearOrder.lift' HMode.val (HMode.val_inj left)
instance {Bl A : Type} [Fintype Bl] [Fintype A] (left : Bl → Bool) : Fintype (HMode left A) :=
  Fintype.ofInjective (fun y : HMode left A => ofLex y.val) fun _ _ h => HMode.val_inj left (ofLex.injective h)

/-- An operator of a half: `(y, true)` is `c⁺_y`, `(y, false)` is `c_y`. -/
def om {L : Type} [Fintype L] [LinearOrder L] (y : L) (t : Bool) : Matrix (Finset L) (Finset L) ℝ :=
  if t then dM y else cM y

theorem PM_om {L : Type} [Fintype L] [LinearOrder L] (y : L) (t : Bool) : PM * om y t = - (om y t * PM) := by
  unfold om; split_ifs
  · exact PM_d _
  · exact PM_c _

namespace Mir
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] {S : Sys Bl Bd A K} (M : Mir S)

/-- The modes of the left half. -/
abbrev L : Type := HMode M.left A

/-- Matrices on the Fock space of the left half. -/
abbrev Mat : Type := Matrix (Finset M.L) (Finset M.L) ℝ

/-- Left half and its mirror image are all modes. -/
def φ : M.L ⊕ M.L ≃ Bl ×ₗ A where
  toFun
    | .inl y => y.1
    | .inr y => toLex (M.r (ofLex y.1).1, (ofLex y.1).2)
  invFun i := if h : M.left (ofLex i).1 = true then .inl ⟨i, h⟩
    else .inr ⟨toLex (M.r (ofLex i).1, (ofLex i).2), by
      show M.left (M.r (ofLex i).1) = true
      rw [M.left_r]; simpa using h⟩
  left_inv := by
    rintro (y | y)
    · simp [y.2]
    · have h1 := y.2
      have h2 : ¬ M.left (M.r (ofLex y.1).1) = true := by rw [M.left_r, h1]; simp
      simp [h2, M.rr]
  right_inv := by
    intro i
    by_cases h : M.left (ofLex i).1 = true
    · simp [h]
    · simp [h, M.rr]

/-- The signs of the mirror representation (4.8): `χ(rB) ε_B e_a`. -/
def e' (y : M.L) : ℝ := M.η (ofLex y.1).1 * S.eps (ofLex y.1).1 * S.e (ofLex y.1).2

omit [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K] in
theorem eps_sq (S : Sys Bl Bd A K) (B : Bl) : S.eps B * S.eps B = 1 := by
  unfold Sys.eps; split_ifs <;> norm_num

omit [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K] in
theorem eps_r (B : Bl) : S.eps (M.r B) = - S.eps B := by
  unfold Sys.eps; rw [M.ev_r]; cases S.ev B <;> simp

omit [Fintype Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [Fintype K] [LinearOrder K] in
theorem e'_sq (y : M.L) : M.e' y * M.e' y = 1 := by
  unfold e'
  have h1 := M.η_sq (ofLex y.1).1
  have h2 := eps_sq S (ofLex y.1).1
  have h3 := S.e_sq (ofLex y.1).2
  calc _ = (M.η (ofLex y.1).1 * M.η (ofLex y.1).1) * (S.eps (ofLex y.1).1 * S.eps (ofLex y.1).1)
        * (S.e (ofLex y.1).2 * S.e (ofLex y.1).2) := by ring
    _ = 1 := by rw [h1, h2, h3]; norm_num

/-- Annihilation operators in the mirror representation. -/
def mcN (i : Bl × A) : Matrix (Finset M.L × Finset M.L) (Finset M.L × Finset M.L) ℝ :=
  mc cM dM PM M.e' (M.φ.symm (toLex i))
/-- Creation operators in the mirror representation. -/
def mdN (i : Bl × A) : Matrix (Finset M.L × Finset M.L) (Finset M.L × Finset M.L) ℝ :=
  md cM dM PM M.e' (M.φ.symm (toLex i))

theorem carN : CAR M.mcN M.mdN := by
  have h := mirror_CAR (CAR_M (L := M.L)) PM_sq PM_c PM_d M.e'_sq
  exact ⟨fun x y => h.cc _ _, fun x y => h.dd _ _, fun x y => by
    unfold mcN mdN; rw [h.cd]; simp [M.φ.symm.injective.eq_iff]⟩

/-- Evaluation in the mirror representation. -/
def im : Poly (Bl × A) →ₐ[ℝ] Matrix (Finset M.L × Finset M.L) (Finset M.L × Finset M.L) ℝ := GD.ev M.mcN M.mdN

/-- **Lemma 4.4 for traces**: the trace over the Fock space of all modes is the trace in the mirror representation. -/
theorem trace_im (F : Poly (Bl × A)) :
    LinearMap.trace ℝ (Fock (Bl ×ₗ A)) (GD.ev (fun i => an (toLex i)) (fun i => cr (toLex i)) F) = trace (M.im F) := by
  have h1 : CAR (fun i : Bl × A => (an (toLex i) : Module.End ℝ (Fock (Bl ×ₗ A)))) (fun i => cr (toLex i)) :=
    ⟨fun x y => fock_CAR.cc _ _, fun x y => fock_CAR.dd _ _, fun x y => by
      rw [fock_CAR.cd]; simp⟩
  have h2 := car_trace_unique (LinearMap.trace ℝ (Fock (Bl ×ₗ A))) (LinearMap.trace_mul_comm ℝ)
    (Matrix.traceLinearMap (Finset M.L × Finset M.L) ℝ ℝ) (fun a b => trace_mul_comm a b) h1 M.carN F
  simp only [Matrix.traceLinearMap_apply, trace_one, LinearMap.trace_one, Module.finrank_fintype_fun_eq_card,
    Fintype.card_finset, Fintype.card_prod, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  rw [← Fintype.card_congr M.φ, Fintype.card_sum, pow_add] at h2
  exact mul_right_cancel₀ (mul_ne_zero (pow_ne_zero _ (two_ne_zero' ℝ)) (pow_ne_zero _ (two_ne_zero' ℝ))) h2

/-- Operators of the left half: `0` if the block is not in the left half. -/
def hg (B : Bl) (o : A × Bool) : M.Mat := if h : M.left B = true then om (⟨toLex (B, o.1), h⟩ : M.L) o.2 else 0

theorem PM_hg (B : Bl) (o : A × Bool) : PM * M.hg B o = - (M.hg B o * PM) := by
  unfold hg; split_ifs
  · exact PM_om _ _
  · simp

theorem im_gn_left {B : Bl} (h : M.left B = true) (o : A × Bool) : M.im (Sys.gn B o) = M.hg B o ⊗ₖ 1 := by
  obtain ⟨a, t⟩ := o
  have h1 : M.φ.symm (toLex (B, a)) = .inl ⟨toLex (B, a), h⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  cases t
  · simp [im, GD.ev, Sys.gn, mcN, h1, mc, hg, h, om]
  · simp [im, GD.ev, Sys.gn, mdN, h1, md, hg, h, om]

theorem im_gn_right {B : Bl} (h : M.left B = true) (a : A) (t : Bool) :
    M.im (Sys.gn (M.r B) (a, t)) = (M.η B * S.eps B * S.e a) •
      (PM ⊗ₖ (if t then PM * M.hg B (a, false) else M.hg B (a, true) * PM)) := by
  have h1 : M.φ.symm (toLex (M.r B, a)) = .inr ⟨toLex (B, a), h⟩ := by
    rw [Equiv.symm_apply_eq]; rfl
  cases t
  · simp [im, GD.ev, Sys.gn, mcN, h1, mc, hg, h, om, e']
  · simp [im, GD.ev, Sys.gn, mdN, h1, md, hg, h, om, e']

/-- The letter `ψ_B(k)` in the left half. -/
def hpsi (B : Bl) (k : K) : M.Mat :=
  if S.ev B then M.hg B (S.a k, S.ty k)
    else if S.ty k then S.e (S.a k) • M.hg B (S.a k, false) else - (S.e (S.a k) • M.hg B (S.a k, true))

theorem PM_hpsi (B : Bl) (k : K) : PM * M.hpsi B k = - (M.hpsi B k * PM) := by
  unfold hpsi; split_ifs
  · exact M.PM_hg _ _
  · rw [mul_smul_comm, M.PM_hg, smul_mul_assoc, smul_neg]
  · rw [mul_neg, mul_smul_comm, M.PM_hg, neg_mul, smul_mul_assoc, smul_neg]

theorem im_psi_left {B : Bl} (h : M.left B = true) (k : K) : M.im (S.psi B k) = M.hpsi B k ⊗ₖ 1 := by
  unfold Sys.psi hpsi; split_ifs
  · exact M.im_gn_left h _
  · rw [map_smul, M.im_gn_left h, smul_kronecker]
  · rw [map_neg, map_smul, M.im_gn_left h, ← smul_kronecker]
    ext i j; simp [kroneckerMap_apply]

theorem kron_neg_right {n : Type} (X Y : Matrix n n ℝ) : X ⊗ₖ (-Y) = - (X ⊗ₖ Y) := by
  ext i j; simp [kroneckerMap_apply]
theorem kron_neg_left {n : Type} (X Y : Matrix n n ℝ) : (-X) ⊗ₖ Y = - (X ⊗ₖ Y) := by
  ext i j; simp [kroneckerMap_apply]

theorem im_psi_right {B : Bl} (h : M.left B = true) (k : K) :
    M.im (S.psi (M.r B) k) = M.η B • (PM ⊗ₖ (M.hpsi B k * PM)) := by
  have he := S.e_sq (S.a k)
  unfold Sys.psi hpsi
  rw [M.ev_r]
  cases hB : S.ev B
  · -- `B` odd, its mirror image even
    simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
    rw [M.im_gn_right h]
    have hε : S.eps B = -1 := by simp [Sys.eps, hB]
    cases S.ty k
    · simp only [Bool.false_eq_true, ite_false, hε, neg_mul, smul_mul_assoc, kron_neg_right, kronecker_smul]
      rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
    · simp only [ite_true, hε, M.PM_hg, smul_mul_assoc, kron_neg_right, kronecker_smul]
      rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring
  · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
    have hε : S.eps B = 1 := by simp [Sys.eps, hB]
    cases S.ty k
    · simp only [Bool.false_eq_true, ite_false]
      rw [map_neg, map_smul, M.im_gn_right h]
      simp only [ite_true, hε, M.PM_hg, kron_neg_right]
      rw [smul_neg, smul_neg, neg_neg, smul_smul]; congr 1; linear_combination M.η B * he
    · simp only [ite_true]
      rw [map_smul, M.im_gn_right h]
      simp only [Bool.false_eq_true, ite_false, hε]
      rw [smul_smul]; congr 1; linear_combination M.η B * he

/-- The even operator of a block in the left half. -/
def hplc (B : Bl) : Bil A →ₐ[ℝ] M.Mat := FreeAlgebra.lift ℝ fun i =>
  if S.ev B then M.hg B i.1 * M.hg B i.2
    else (bs i.1.2 i.2.2 * (S.e i.1.1 * S.e i.2.1)) • (M.hg B (i.1.1, !i.1.2) * M.hg B (i.2.1, !i.2.2))

theorem PM_hplc (B : Bl) (Y : Bil A) : PM * M.hplc B Y = M.hplc B Y * PM := by
  have h2 : ∀ o o', PM * (M.hg B o * M.hg B o') = M.hg B o * M.hg B o' * PM := by
    intro o o'
    rw [← mul_assoc, M.PM_hg, neg_mul, mul_assoc, M.PM_hg, mul_neg, neg_neg, mul_assoc]
  induction Y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | grade1 i =>
    simp only [hplc, FreeAlgebra.lift_ι_apply]
    split_ifs
    · exact h2 _ _
    · rw [mul_smul_comm, h2, smul_mul_assoc]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

theorem im_plc_left {B : Bl} (h : M.left B = true) (Y : Bil A) : M.im (S.plc B Y) = M.hplc B Y ⊗ₖ 1 := by
  induction Y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]
  | grade1 i =>
    simp only [Sys.plc, hplc, FreeAlgebra.lift_ι_apply]
    split_ifs
    · rw [map_mul, M.im_gn_left h, M.im_gn_left h, ← mul_kronecker_mul, mul_one]
    · rw [map_smul, map_mul, M.im_gn_left h, M.im_gn_left h, ← mul_kronecker_mul, mul_one, smul_kronecker]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, ← mul_kronecker_mul, mul_one]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_kronecker]

/-- Product of two operators of the mirror block. -/
theorem im_gn_gn_right {B : Bl} (h : M.left B = true) (a a' : A) (t t' : Bool) :
    M.im (Sys.gn (M.r B) (a, t) * Sys.gn (M.r B) (a', t'))
      = (bs t t' * (S.e a * S.e a')) • (1 ⊗ₖ (M.hg B (a, !t) * M.hg B (a', !t'))) := by
  rw [map_mul, M.im_gn_right h, M.im_gn_right h, smul_mul_smul_comm, ← mul_kronecker_mul, PM_sq]
  have h1 : M.η B * S.eps B * S.e a * (M.η B * S.eps B * S.e a') = S.e a * S.e a' := by
    calc _ = (M.η B * M.η B) * (S.eps B * S.eps B) * (S.e a * S.e a') := by ring
      _ = _ := by rw [M.η_sq, eps_sq]; ring
  rw [h1]
  have hP : (PM : M.Mat) * PM = 1 := PM_sq
  cases t <;> cases t' <;>
    simp only [bs, ite_true, Bool.false_eq_true, ite_false, Bool.not_true, Bool.not_false, neg_mul, one_mul, reduceCtorEq]
  · -- c c ↦ d P d P
    have : M.hg B (a, true) * PM * (M.hg B (a', true) * PM) = - (M.hg B (a, true) * M.hg B (a', true)) := by
      calc _ = M.hg B (a, true) * (PM * M.hg B (a', true)) * PM := by simp only [mul_assoc]
        _ = - (M.hg B (a, true) * M.hg B (a', true) * (PM * PM)) := by
            rw [M.PM_hg]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = _ := by rw [hP, mul_one]
    rw [this, kron_neg_right, smul_neg, neg_smul]
  · -- c c⁺ ↦ d P P c
    have : M.hg B (a, true) * PM * (PM * M.hg B (a', false)) = M.hg B (a, true) * M.hg B (a', false) := by
      calc _ = M.hg B (a, true) * (PM * PM) * M.hg B (a', false) := by simp only [mul_assoc]
        _ = _ := by rw [hP, mul_one]
    rw [this]
  · -- c⁺ c ↦ P c d P
    have : PM * M.hg B (a, false) * (M.hg B (a', true) * PM) = M.hg B (a, false) * M.hg B (a', true) := by
      calc _ = PM * M.hg B (a, false) * M.hg B (a', true) * PM := by simp only [mul_assoc]
        _ = - (M.hg B (a, false) * (PM * M.hg B (a', true)) * PM) := by
            rw [M.PM_hg]; simp only [neg_mul, mul_assoc]
        _ = M.hg B (a, false) * M.hg B (a', true) * (PM * PM) := by
            rw [M.PM_hg]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
        _ = _ := by rw [hP, mul_one]
    rw [this]
  · -- c⁺ c⁺ ↦ P c P c
    have : PM * M.hg B (a, false) * (PM * M.hg B (a', false)) = - (M.hg B (a, false) * M.hg B (a', false)) := by
      calc _ = PM * M.hg B (a, false) * PM * M.hg B (a', false) := by simp only [mul_assoc]
        _ = - (M.hg B (a, false) * (PM * PM) * M.hg B (a', false)) := by
            rw [M.PM_hg]; simp only [neg_mul, mul_assoc]
        _ = _ := by rw [hP, mul_one]
    rw [this, kron_neg_right, smul_neg, neg_smul]

theorem im_plc_right {B : Bl} (h : M.left B = true) (Y : Bil A) :
    M.im (S.plc (M.r B) Y) = 1 ⊗ₖ M.hplc B Y := by
  induction Y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]
  | grade1 i =>
    obtain ⟨⟨a, t⟩, ⟨a', t'⟩⟩ := i
    simp only [Sys.plc, hplc, FreeAlgebra.lift_ι_apply, M.ev_r]
    cases hB : S.ev B
    · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      rw [M.im_gn_gn_right h, kronecker_smul]
    · simp only [Bool.not_true, ite_true, Bool.false_eq_true, ite_false]
      rw [map_smul, M.im_gn_gn_right h, smul_smul]
      have h1 : bs t t' * (S.e a * S.e a') * (bs (!t) (!t') * (S.e a * S.e a')) = 1 := by
        have h2 : bs t t' * bs (!t) (!t') = 1 := by cases t <;> cases t' <;> simp [bs]
        calc _ = (bs t t' * bs (!t) (!t')) * (S.e a * S.e a) * (S.e a' * S.e a') := by ring
          _ = 1 := by rw [h2, S.e_sq, S.e_sq]; norm_num
      rw [h1, one_smul, Bool.not_not, Bool.not_not]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, ← mul_kronecker_mul, mul_one]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, kronecker_add]

end Mir

end GD
