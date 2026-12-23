import PGBlocks

/-! # Discrete time: rearrangement of a step, and the half model with even matrices in both halves -/

open Finset Matrix GD
open scoped Kronecker

noncomputable section

namespace PG

namespace Mir
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] {S : Sys Bl Bd A K} (M : Mir S)

/-! ### Relations in the mirror representation -/

theorem im_gn (B : Bl) (a : A) (t : Bool) :
    M.im (Sys.gn B (a, t)) = if t then M.mdN (B, a) else M.mcN (B, a) := by
  cases t <;> simp [im, GD.ev, Sys.gn]

theorem anti_gn {B B' : Bl} (h : B ≠ B') (o o' : A × Bool) :
    M.im (Sys.gn B o) * M.im (Sys.gn B' o') = - (M.im (Sys.gn B' o') * M.im (Sys.gn B o)) := by
  obtain ⟨a, t⟩ := o
  obtain ⟨a', t'⟩ := o'
  have hne : ((B, a) : Bl × A) ≠ (B', a') := fun h' => h (Prod.mk.inj h').1
  apply eq_neg_of_add_eq_zero_left
  rw [im_gn, im_gn]
  cases t <;> cases t' <;> simp only [ite_true, Bool.false_eq_true, ite_false]
  · exact M.carN.cc _ _
  · rw [M.carN.cd, ite_eq_right hne]
  · rw [add_comm, M.carN.cd, ite_eq_right hne.symm]
  · exact M.carN.dd _ _

/-- Letters of the same type anticommute, for any two modes and any two blocks. -/
theorem anti_psi1 (t : Bool) (B B' : Bl) (a a' : A) :
    M.im (S.psi1 B a t) * M.im (S.psi1 B' a' t) = - (M.im (S.psi1 B' a' t) * M.im (S.psi1 B a t)) := by
  have key : ∀ t1 t2 : Bool, (B = B' → t1 = t2) →
      M.im (Sys.gn B (a, t1)) * M.im (Sys.gn B' (a', t2)) = - (M.im (Sys.gn B' (a', t2)) * M.im (Sys.gn B (a, t1))) := by
    intro t1 t2 h12
    by_cases hB : B = B'
    · have := h12 hB; subst this
      apply eq_neg_of_add_eq_zero_left
      rw [im_gn, im_gn]
      cases t1 <;> simp only [ite_true, Bool.false_eq_true, ite_false]
      · exact M.carN.cc _ _
      · exact M.carN.dd _ _
    · exact M.anti_gn hB _ _
  have form : ∀ (C : Bl) (x : A), ∃ r : ℝ, S.psi1 C x t = r • Sys.gn C (x, if S.ev C then t else !t) := by
    intro C x
    unfold Sys.psi1
    cases h : S.ev C <;> cases t
    · exact ⟨-S.e x, by simp⟩
    · exact ⟨S.e x, by simp⟩
    · exact ⟨1, by simp⟩
    · exact ⟨1, by simp⟩
  obtain ⟨r, h⟩ := form B a
  obtain ⟨r', h'⟩ := form B' a'
  rw [h, h', map_smul, map_smul, smul_mul_smul_comm, smul_mul_smul_comm, key _ _ (fun hB => by rw [hB]), smul_neg, mul_comm r]

/-- Letters of the same step anticommute. -/
theorem anti_psi (k : K) (B B' : Bl) :
    M.im (S.psi B k) * M.im (S.psi B' k) = - (M.im (S.psi B' k) * M.im (S.psi B k)) := by
  unfold Sys.psi
  simp only [map_sum, map_smul, sum_mul, mul_sum, smul_mul_smul_comm, ← sum_neg_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun a' _ => ?_
  rw [M.anti_psi1 (S.ty k) B B' a a', smul_neg, mul_comm (S.ω k a)]

theorem commute_bond (k : K) (b b' : Bd) :
    Commute (M.im (1 + (S.g k * S.s b) • (S.psi (S.p b) k * S.psi (S.q b) k)))
      (M.im (1 + (S.g k * S.s b') • (S.psi (S.p b') k * S.psi (S.q b') k))) := by
  have h := M.anti_psi k
  simp only [map_add, map_one, map_smul, map_mul]
  have h1 := commute_of_anti (h (S.p b) (S.p b')) (h (S.q b) (S.p b')) (h (S.p b) (S.q b')) (h (S.q b) (S.q b'))
  exact ((Commute.one_left _).add_left (Commute.smul_left ((Commute.one_right _).add_right
    (Commute.smul_right h1 _)) _))

theorem commute_plc_left (B : Bl) (T : Matrix (Finset M.L × Finset M.L) (Finset M.L × Finset M.L) ℝ)
    (hT : ∀ o o', Commute (M.im (Sys.gn B o * Sys.gn B o')) T) (Y : Bil A) : Commute (M.im (S.plc B Y)) T := by
  induction Y using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes, AlgHom.commutes]; exact Algebra.commutes r T
  | grade1 i =>
    simp only [Sys.plc, FreeAlgebra.lift_ι_apply]
    split_ifs
    · exact hT _ _
    · rw [map_smul]; exact Commute.smul_left (hT _ _) _
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_left hb
  | add a b ha hb => rw [map_add, map_add]; exact ha.add_left hb

theorem commute_plc {B B' : Bl} (h : B ≠ B') (Y Y' : Bil A) :
    Commute (M.im (S.plc B Y)) (M.im (S.plc B' Y')) := by
  refine M.commute_plc_left B _ (fun o o' => ?_) Y
  refine (M.commute_plc_left B' _ (fun o1 o1' => ?_) Y').symm
  rw [map_mul, map_mul]
  exact (commute_of_anti (M.anti_gn h _ _) (M.anti_gn h _ _) (M.anti_gn h _ _) (M.anti_gn h _ _)).symm

/-- Relations between letters of the same step in the left half. -/
theorem anti_hpsi (k : K) (B B' : Bl) : M.hpsi B k * M.hpsi B' k = - (M.hpsi B' k * M.hpsi B k) := by
  have hz : ∀ B : Bl, M.left B ≠ true → M.hpsi B k = 0 := by
    intro B hB; unfold hpsi hpsi1 hg; simp [hB]
  by_cases h : M.left B = true
  · by_cases h' : M.left B' = true
    · apply kron_one_inj
      have := M.anti_psi k B B'
      rw [M.im_psi_left h, M.im_psi_left h', ← mul_kronecker_mul, ← mul_kronecker_mul, mul_one] at this
      rw [this, kron_neg_left]
    · rw [hz B' h']; simp
  · rw [hz B h]; simp

theorem hpsi_sq (k : K) (B : Bl) : M.hpsi B k * M.hpsi B k = 0 := by
  have h := M.anti_hpsi k B B
  have : M.hpsi B k * M.hpsi B k = (1 / 2 : ℝ) • (M.hpsi B k * M.hpsi B k + M.hpsi B k * M.hpsi B k) := by module
  rw [this]; nth_rewrite 1 [h]; simp

/-! ### Rearrangement of a step -/

/-- The crossing bonds. -/
abbrev D : Type := {b : Bd // M.R.side b = 0}

/-- The left end of a crossing bond. -/
def lend (b : Bd) : Bl := if M.left (S.p b) = true then S.p b else S.q b

theorem lend_left {b : Bd} (h : M.R.side b = 0) : M.left (M.lend b) = true := by
  unfold lend; split_ifs with h1
  · exact h1
  · rw [M.side_zero b h, M.left_r]; simpa using h1

/-- `F(p b) - F(q b) = ε (F(B) - F(rB))`, `B` the left end of the crossing bond `b`. -/
theorem ends {b : Bd} (h : M.R.side b = 0) (F : Bl → ℝ) :
    F (S.p b) - F (S.q b) = S.eps (M.lend b) * (F (M.lend b) - F (M.r (M.lend b))) := by
  unfold lend; split_ifs with h1
  · rw [← M.side_zero b h]; simp [Sys.eps, S.hp]
  · have : M.r (S.q b) = S.p b := by rw [M.side_zero b h, M.rr]
    rw [this]; simp [Sys.eps, S.hq]

/-- The crossing letter `Ψ_b(k) = ψ_B(k) P`. -/
def Psi (d : M.D) (k : K) : M.Mat := M.hpsi (M.lend d.1) k * PM

/-- Blocks of the left half. -/
def leftB : List Bl := (univ.filter fun B => M.left B = true).toList
/-- Bonds inside the left half. -/
def leftb : List Bd := (univ.filter fun b => M.R.side b = -1).toList

/-- `∏_B (β^{|B|} G_k)_B` over the left half. -/
def hG (k : K) : M.Mat := (M.leftB.map fun B => M.hplc B (S.G k)).prod
/-- One uncrossed contact. -/
def hv (k : K) (b : Bd) : M.Mat := 1 + (S.g k * S.s b) • (M.hpsi (S.p b) k * M.hpsi (S.q b) k)
/-- The contacts inside the left half. -/
def hV (k : K) : M.Mat := (M.leftb.map (M.hv k)).prod

theorem prod_kron_left {ι n : Type} [Fintype n] [DecidableEq n] (l : List ι) (f : ι → Matrix n n ℝ) :
    (l.map fun x => f x ⊗ₖ (1 : Matrix n n ℝ)).prod = (l.map f).prod ⊗ₖ 1 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, ← mul_kronecker_mul, mul_one]

theorem prod_kron_right {ι n : Type} [Fintype n] [DecidableEq n] (l : List ι) (f : ι → Matrix n n ℝ) :
    (l.map fun x => (1 : Matrix n n ℝ) ⊗ₖ f x).prod = 1 ⊗ₖ (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, ← mul_kronecker_mul, mul_one]

theorem im_Gk (k : K) : M.im (S.Gk k) = M.hG k ⊗ₖ M.hG k := by
  have hr : Function.Injective M.r := fun x y h => by rw [← M.rr x, h, M.rr]
  have nd1 : M.leftB.Nodup := nodup_toList _
  have mem1 : ∀ B, B ∈ M.leftB ↔ M.left B = true := fun B => by simp [leftB]
  have perm : (univ : Finset Bl).toList.Perm (M.leftB ++ M.leftB.map M.r) := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).2 fun B => ?_
    · refine List.nodup_append.2 ⟨nd1, nd1.map hr, ?_⟩
      rintro x hx y hy rfl
      obtain ⟨z, hz, h1⟩ := List.mem_map.1 hy
      have h2 := (mem1 z).1 hz
      have h3 := (mem1 _).1 hx
      rw [← h1, M.left_r, h2] at h3; simp at h3
    · simp only [mem_toList, mem_univ, true_iff, List.mem_append]
      by_cases h : M.left B = true
      · exact Or.inl ((mem1 B).2 h)
      · refine Or.inr (List.mem_map.2 ⟨M.r B, (mem1 _).2 ?_, M.rr B⟩)
        rw [M.left_r]; simpa using h
  unfold Sys.Gk
  rw [map_list_prod, List.map_map]
  have hc : ((univ : Finset Bl).toList.map (M.im ∘ fun B => S.plc B (S.G k))).Pairwise Commute := by
    rw [List.pairwise_map]
    exact (nodup_toList (univ : Finset Bl)).imp fun {B B'} h => M.commute_plc h _ _
  rw [(perm.map _).prod_eq' hc, List.map_append, List.prod_append, List.map_map]
  have e1 : (M.leftB.map (M.im ∘ fun B => S.plc B (S.G k)))
      = M.leftB.map fun B => M.hplc B (S.G k) ⊗ₖ (1 : M.Mat) :=
    List.map_congr_left fun B hB => M.im_plc_left ((mem1 B).1 hB) _
  have e2 : (M.leftB.map ((M.im ∘ fun B => S.plc B (S.G k)) ∘ M.r))
      = M.leftB.map fun B => (1 : M.Mat) ⊗ₖ M.hplc B (S.G k) :=
    List.map_congr_left fun B hB => M.im_plc_right ((mem1 B).1 hB) _
  rw [e1, e2, prod_kron_left, prod_kron_right, ← mul_kronecker_mul, mul_one, one_mul]; rfl

theorem im_Vk (k : K) : M.im (S.Vk k)
    = ((letters M.D).map fun d => 1 + S.g k • (M.Psi d k ⊗ₖ M.Psi d k)).prod * (M.hV k ⊗ₖ M.hV k) := by
  have hθ : Function.Injective M.R.θ := fun x y h => by rw [← M.R.invol x, h, M.R.invol]
  have nd1 : M.leftb.Nodup := nodup_toList _
  have mem1 : ∀ b, b ∈ M.leftb ↔ M.R.side b = -1 := fun b => by simp [leftb]
  have memθ : ∀ b, b ∈ M.leftb.map M.R.θ ↔ M.R.side b = 1 := by
    intro b
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := List.mem_map.1 h
      rw [M.R.side_θ, (mem1 z).1 hz]; decide
    · intro h
      exact List.mem_map.2 ⟨M.R.θ b, (mem1 _).2 (by rw [M.R.side_θ, h]), M.R.invol b⟩
  have mem0 : ∀ b, b ∈ (letters M.D).map Subtype.val ↔ M.R.side b = 0 := by
    intro b
    constructor
    · intro h; obtain ⟨z, _, rfl⟩ := List.mem_map.1 h; exact z.2
    · intro h; exact List.mem_map.2 ⟨⟨b, h⟩, mem_letters _, rfl⟩
  have perm : (univ : Finset Bd).toList.Perm
      ((letters M.D).map Subtype.val ++ (M.leftb ++ M.leftb.map M.R.θ)) := by
    refine (List.perm_ext_iff_of_nodup (nodup_toList _) ?_).2 fun b => ?_
    · refine List.nodup_append.2 ⟨letters_nodup.map Subtype.val_injective,
        List.nodup_append.2 ⟨nd1, nd1.map hθ, ?_⟩, ?_⟩
      · rintro x hx y hy rfl
        have h1 := (mem1 _).1 hx; have h2 := (memθ _).1 hy
        rw [h1] at h2; exact absurd h2 (by decide)
      · rintro x hx y hy rfl
        have h1 := (mem0 _).1 hx
        rcases List.mem_append.1 hy with hy | hy
        · have h2 := (mem1 _).1 hy; rw [h1] at h2; exact absurd h2 (by decide)
        · have h2 := (memθ _).1 hy; rw [h1] at h2; exact absurd h2 (by decide)
    · simp only [mem_toList, mem_univ, true_iff, List.mem_append, mem0, mem1, memθ]
      have tri : ∀ x : SignType, x = 0 ∨ x = -1 ∨ x = 1 := by decide
      exact tri _
  unfold Sys.Vk
  rw [map_list_prod, List.map_map]
  set f : Bd → Matrix (Finset M.L × Finset M.L) (Finset M.L × Finset M.L) ℝ :=
    M.im ∘ fun b => 1 + (S.g k * S.s b) • (S.psi (S.p b) k * S.psi (S.q b) k) with hf
  have hc : ((univ : Finset Bd).toList.map f).Pairwise Commute := by
    rw [List.pairwise_map]
    exact (nodup_toList (univ : Finset Bd)).imp fun {b b'} _ => M.commute_bond k b b'
  rw [(perm.map _).prod_eq' hc, List.map_append, List.prod_append, List.map_append, List.prod_append,
    List.map_map, List.map_map]
  have fval : ∀ b, f b = 1 + (S.g k * S.s b) • (M.im (S.psi (S.p b) k) * M.im (S.psi (S.q b) k)) := by
    intro b; simp only [hf, Function.comp_apply, map_add, map_one, map_smul, map_mul]
  have e0 : (letters M.D).map (f ∘ Subtype.val)
      = (letters M.D).map fun d => 1 + S.g k • (M.Psi d k ⊗ₖ M.Psi d k) := by
    refine List.map_congr_left fun d _ => ?_
    obtain ⟨b, hb⟩ := d
    rw [Function.comp_apply, fval]
    unfold Psi lend
    dsimp only
    split_ifs with h1
    · have h2 := M.gauge_p b hb h1
      rw [M.im_psi_left h1, M.side_zero b hb, M.im_psi_right h1, mul_smul_comm, ← mul_kronecker_mul, one_mul,
        smul_smul, mul_assoc, h2, mul_one]
    · have h3 : M.left (S.q b) = true := by rw [M.side_zero b hb, M.left_r]; simpa using h1
      have h4 : S.p b = M.r (S.q b) := by rw [M.side_zero b hb, M.rr]
      have h2 := M.gauge_q b hb h3
      rw [h4, M.im_psi_right h3, M.im_psi_left h3, smul_mul_assoc, ← mul_kronecker_mul, mul_one, M.PM_hpsi,
        kron_neg_left, smul_smul, mul_assoc, h2]
      simp
  have e1 : M.leftb.map f = M.leftb.map fun b => M.hv k b ⊗ₖ (1 : M.Mat) := by
    refine List.map_congr_left fun b hb => ?_
    obtain ⟨h1, h2⟩ := M.side_left b ((mem1 b).1 hb)
    rw [fval, M.im_psi_left h1, M.im_psi_left h2, ← mul_kronecker_mul, mul_one, hv, add_kronecker,
      one_kronecker_one, smul_kronecker]
  have e2 : M.leftb.map (f ∘ M.R.θ) = M.leftb.map fun b => (1 : M.Mat) ⊗ₖ M.hv k b := by
    refine List.map_congr_left fun b hb => ?_
    have hs := (mem1 b).1 hb
    obtain ⟨h1, h2⟩ := M.side_left b hs
    have hg := M.gauge_left b hs
    rw [Function.comp_apply, fval, M.θp b hs, M.θq b hs, M.im_psi_right h1, M.im_psi_right h2,
      smul_mul_smul_comm, ← mul_kronecker_mul, PM_sq]
    have h3 : M.hpsi (S.q b) k * PM * (M.hpsi (S.p b) k * PM) = M.hpsi (S.p b) k * M.hpsi (S.q b) k := by
      calc _ = M.hpsi (S.q b) k * (PM * M.hpsi (S.p b) k) * PM := by simp only [mul_assoc]
        _ = - (M.hpsi (S.q b) k * M.hpsi (S.p b) k * (PM * PM)) := by
            rw [M.PM_hpsi]; simp only [mul_neg, neg_mul, mul_assoc]
        _ = _ := by rw [PM_sq, mul_one, M.anti_hpsi k (S.q b), neg_neg]
    rw [h3, hv, kronecker_add, one_kronecker_one, kronecker_smul, smul_smul]
    congr 2
    rw [← hg]; ring
  rw [e0, e1, e2, prod_kron_left, prod_kron_right, ← mul_kronecker_mul, mul_one, one_mul]; rfl

end Mir

/-- A pair of planes together with even matrices `y k` of the left half, inserted in both halves before step `k`. -/
structure MirY {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
    [Fintype K] [LinearOrder K] (S : Sys Bl Bd A K) extends Mir S where
  y : K → toMir.Mat
  y_par : ∀ k, PM * y k = y k * PM

namespace MirY
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] {S : Sys Bl Bd A K} (M : MirY S)

/-- The trace in the mirror representation with `y k ⊗ y k` inserted before step `k`. -/
def Tr (J : K → Poly (Bl × A)) : ℝ :=
  trace ((letters K).map fun k => (M.y k ⊗ₖ M.y k) * M.im (J k * S.Vk k * S.Gk k)).prod

/-- `𝒯[X_B X_{B'}]` for this trace. -/
def XX (w : K → K → ℝ) (B B' : Bl) : ℝ := S.XXof M.Tr w B B'
/-- `𝒯[K_b K_{b'}]` for this trace. -/
def KK (w : K → K → ℝ) (b b' : Bd) : ℝ :=
  M.XX w (S.p b) (S.p b') - M.XX w (S.p b) (S.q b') - M.XX w (S.q b) (S.p b') + M.XX w (S.q b) (S.q b')
/-- `Z` for this trace. -/
def Z : ℝ := M.Tr fun _ => 1

/-! ### The half model -/

/-- The half model of the pair of planes, with places `(k, b)`, `b` a crossing bond, and two auxiliary slots per step. -/
def hm : Half (K ×ₗ Slot M.D) (Finset M.L) where
  E x := match (ofLex x).2 with
    | .last => M.hV (ofLex x).1 * M.hG (ofLex x).1
    | .first => M.y (ofLex x).1
    | _ => 1
  C x := match (ofLex x).2 with
    | .letter d => M.Psi d (ofLex x).1
    | _ => 0
  P := PM
  m x := match (ofLex x).2 with
    | .letter _ => S.g (ofLex x).1
    | _ => 0
  m_nonneg x := by
    rcases (ofLex x).2 with _ | d | _
    · exact le_rfl
    · exact S.g_nonneg _
    · exact le_rfl
  P_sq := PM_sq
  C_sq x := by
    rcases (ofLex x).2 with _ | d | _
    · exact mul_zero _
    · show M.Psi d _ * M.Psi d _ = 0
      unfold Mir.Psi
      rw [mul_assoc, ← mul_assoc PM, M.PM_hpsi, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, M.hpsi_sq]; simp
    · exact mul_zero _
  PC x := by
    rcases (ofLex x).2 with _ | d | _
    · simp
    · show PM * M.Psi d _ = - (M.Psi d _ * PM)
      unfold Mir.Psi; rw [← mul_assoc, M.PM_hpsi, neg_mul]
    · simp
  PE x := by
    rcases (ofLex x).2 with _ | d | _
    · exact M.y_par _
    · simp
    · show Commute PM (M.hV _ * M.hG _)
      refine Commute.mul_right ?_ ?_
      · refine Commute.list_prod_right _ _ fun y hy => ?_
        obtain ⟨b, _, rfl⟩ := List.mem_map.1 hy
        refine (Commute.one_right _).add_right (Commute.smul_right ?_ _)
        show PM * (M.hpsi (S.p b) _ * M.hpsi (S.q b) _) = _
        rw [← mul_assoc, M.PM_hpsi, neg_mul, mul_assoc, M.PM_hpsi, mul_neg, neg_neg, mul_assoc]
      · refine Commute.list_prod_right _ _ fun y hy => ?_
        obtain ⟨B, _, rfl⟩ := List.mem_map.1 hy
        exact M.PM_hplc B _

/-- An insertion in the first slot of each step. -/
def atF (X : K → M.Mat) (x : K ×ₗ Slot M.D) : M.Mat := match (ofLex x).2 with
  | .first => X (ofLex x).1
  | _ => 1

/-- The trace of a time-ordered product in the form (4.14). -/
theorem Tr_eq (J : K → Poly (Bl × A)) (X X' : K → M.Mat) (hJ : ∀ k, M.im (J k) = X k ⊗ₖ X' k) :
    M.Tr J = Tr2 M.hm.m M.hm.C (fun x => M.hm.E x * M.atF X x) (fun x => M.hm.E x * M.atF X' x) := by
  unfold MirY.Tr Tr2
  congr 1
  rw [letters_lex, List.map_flatMap, prod_flatMap']
  congr 1
  refine List.map_congr_left fun k _ => ?_
  rw [map_mul, map_mul, hJ, M.im_Vk, M.im_Gk, letters_slot]
  simp only [List.map_cons, List.map_append, List.map_map, List.map_nil, List.prod_cons, List.prod_append,
    List.prod_nil, mul_one]
  have e1 : M.hm.E (toLex (k, Slot.first)) * M.atF X (toLex (k, Slot.first)) = M.y k * X k := rfl
  have e1' : M.hm.E (toLex (k, Slot.first)) * M.atF X' (toLex (k, Slot.first)) = M.y k * X' k := rfl
  have e2 : (1 : Matrix (Finset M.L × Finset M.L) (Finset M.L × Finset M.L) ℝ) + M.hm.m (toLex (k, Slot.first)) •
      (M.hm.C (toLex (k, Slot.first)) ⊗ₖ M.hm.C (toLex (k, Slot.first))) = 1 := by
    show 1 + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
  have e3 : ∀ Y : K → M.Mat, M.hm.E (toLex (k, Slot.last)) * M.atF Y (toLex (k, Slot.last)) = M.hV k * M.hG k :=
    fun Y => mul_one _
  have e4 : (1 : Matrix (Finset M.L × Finset M.L) (Finset M.L × Finset M.L) ℝ) + M.hm.m (toLex (k, Slot.last)) •
      (M.hm.C (toLex (k, Slot.last)) ⊗ₖ M.hm.C (toLex (k, Slot.last))) = 1 := by
    show 1 + (0 : ℝ) • _ = _
    rw [zero_smul, add_zero]
  rw [e1, e1', e2, e3, e3, e4, mul_one, mul_one, mul_kronecker_mul (M.hV k)]
  have e5 : (letters M.D).map ((fun x => (M.hm.E x * M.atF X x) ⊗ₖ (M.hm.E x * M.atF X' x) *
      (1 + M.hm.m x • (M.hm.C x ⊗ₖ M.hm.C x))) ∘ (fun y => toLex (k, y)) ∘ Slot.letter)
      = (letters M.D).map fun d => 1 + S.g k • (M.Psi d k ⊗ₖ M.Psi d k) := by
    refine List.map_congr_left fun d _ => ?_
    show ((1 : M.Mat) * 1) ⊗ₖ ((1 : M.Mat) * 1) * (1 + S.g k • (M.Psi d k ⊗ₖ M.Psi d k)) = _
    rw [mul_one, one_kronecker_one, one_mul]
  rw [e5, mul_kronecker_mul (M.y k)]; simp only [mul_assoc]

end MirY

end PG
