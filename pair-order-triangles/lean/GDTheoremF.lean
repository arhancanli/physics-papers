import GDFinite

/-! # words of blocks, and the discrete-time bound -/

open Finset Matrix
open scoped Kronecker

noncomputable section

namespace GD

theorem pull_smul {α R : Type*} [Ring R] [Algebra ℝ R] (l : List α) (c : α → ℝ) (N : α → R) :
    (l.map fun x => c x • N x).prod = (l.map c).prod • (l.map N).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]

/-- The algebra of two crossing bonds. -/
theorem cross_algebra {Λ : Type*} [Fintype Λ] [LinearOrder Λ] (m : Λ → ℝ) (w w' : Λ → Λ → ℝ) (a : Fock Λ) (r : ℝ)
    (hr : ip m a (Am m w (Ap w' a)) = ip m a (Ap w' (Am m w a)) + r) :
    ip m (Am m w' (Am m w a)) a + ip m a (Am m w' (Am m w a)) - ip m (Am m w a) (Am m w' a)
        - ip m (Am m w' a) (Am m w a)
      = ip m a ((Am m w - Ap w) ((Am m w' - Ap w') a)) + r := by
  have comm2 : Am m w (Am m w' a) = Am m w' (Am m w a) :=
    congrArg (fun T : Module.End ℝ (Fock Λ) => T a) (Am_commute m w w').eq
  have k1 := ip_Am m w a (Am m w' a)
  have k2 := ip_Am m w a (Ap w' a)
  have k3 := ip_Am m w' a (Am m w a)
  have k4 := ip_Am m w' (Am m w a) a
  have k5 := congrArg (ip m a) comm2
  simp only [← ipB_apply, LinearMap.sub_apply, map_sub] at *
  linarith

namespace Mir
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] {S : Sys Bl Bd A K} (M : Mir S)

/-! ### Words -/

/-- The places. -/
abbrev Pl : Type := K ×ₗ Slot M.D

theorem slot_lt {k l : K} (h : k < l) (x y : Slot M.D) : (toLex (k, x) : M.Pl) < toLex (l, y) :=
  Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- The word `ψ_B(k) ψ_B(l)` in the left half. -/
def wW (B : Bl) {k l : K} (h : k < l) : Wd M.hm where
  u := toLex (k, .first)
  v := toLex (l, .first)
  h := M.slot_lt h _ _
  o₁ := M.hpsi B k
  o₂ := M.hpsi B l
  h₁ := M.PM_hpsi B k
  h₂ := M.PM_hpsi B l

/-- A block of the left half (`r = true`) or its mirror image. -/
def sd (r : Bool) (B : Bl) : Bl := if r then B else M.r B

/-- The word, step by step. -/
def hwd (B : Bl) (k l x : K) : M.Mat := if x = k then M.hpsi B k else if x = l then M.hpsi B l else 1

def iA (r : Bool) (B : Bl) (k l x : K) : M.Mat := if r then M.hwd B k l x else pP PM k l x
def iB (r : Bool) (B : Bl) (k l x : K) : M.Mat := if r then 1 else M.hwd B k l x * pP PM k l x

/-- The gauge factors of a word. -/
def cη (r : Bool) (B : Bl) (k l x : K) : ℝ := if r then 1 else if x = k ∨ x = l then M.η B else 1

theorem im_wd (r : Bool) {B : Bl} (hB : M.left B = true) (k l x : K) :
    M.im (M.cη r B k l x • S.wd (M.sd r B) k l x) = M.iA r B k l x ⊗ₖ M.iB r B k l x := by
  cases r
  · simp only [cη, sd, iA, iB, Bool.false_eq_true, ite_false, Sys.wd, hwd, pP]
    by_cases h1 : x = k
    · simp only [h1, ite_true, true_or]
      rw [map_smul, M.im_psi_right hB, smul_smul, M.η_sq, one_smul]
    · by_cases h2 : x = l
      · simp only [h1, h2, ite_true, or_true, ite_false]
        have h3 : ¬ l = k := fun h => h1 (h2.trans h)
        simp only [h3, ite_false]
        rw [map_smul, M.im_psi_right hB, smul_smul, M.η_sq, one_smul]
      · simp [h1, h2]
  · simp only [cη, sd, iA, iB, ite_true, one_smul, Sys.wd, hwd]
    split_ifs
    · exact M.im_psi_left hB _
    · exact M.im_psi_left hB _
    · simp

theorem prod_cη (r : Bool) (B : Bl) {k l : K} (h : k < l) : ∏ x, M.cη r B k l x = 1 := by
  cases r
  · have : ∀ x, M.cη false B k l x = (if x = k then M.η B else 1) * (if x = l then M.η B else 1) := by
      intro x
      simp only [cη, Bool.false_eq_true, ite_false]
      by_cases h1 : x = k
      · simp [h1, h.ne]
      · simp [h1]
    simp only [this, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true, M.η_sq]
  · simp [cη]

theorem toLex_first_inj {k l : K} : ((toLex (k, Slot.first) : M.Pl) = toLex (l, Slot.first)) ↔ k = l := by
  constructor
  · intro h; exact congrArg (fun x : M.Pl => (ofLex x).1) h
  · rintro rfl; rfl

theorem toLex_ne {k l : K} {s : Slot M.D} (hs : s ≠ .first) : (toLex (k, s) : M.Pl) ≠ toLex (l, .first) :=
  fun h => hs (congrArg (fun x : M.Pl => (ofLex x).2) h)

theorem pl_cases (y : M.Pl) : (∃ k, y = toLex (k, .first)) ∨ (∃ k s, s ≠ Slot.first ∧ y = toLex (k, s)) := by
  rcases h : (ofLex y).2 with _ | d | _
  · exact Or.inl ⟨(ofLex y).1, by rw [← h]; rfl⟩
  · exact Or.inr ⟨(ofLex y).1, .letter d, by simp, by rw [← h]; rfl⟩
  · exact Or.inr ⟨(ofLex y).1, .last, by simp, by rw [← h]; rfl⟩

theorem atF_first (X : K → M.Mat) (k : K) : M.atF X (toLex (k, .first)) = X k := rfl
theorem atF_ne (X : K → M.Mat) (k : K) {s : Slot M.D} (hs : s ≠ .first) : M.atF X (toLex (k, s)) = 1 := by
  cases s
  · exact absurd rfl hs
  · rfl
  · rfl

theorem atF_mul (X Y : K → M.Mat) (y : M.Pl) : M.atF (fun k => X k * Y k) y = M.atF X y * M.atF Y y := by
  rcases M.pl_cases y with ⟨k, rfl⟩ | ⟨k, s, hs, rfl⟩
  · rfl
  · rw [M.atF_ne _ _ hs, M.atF_ne _ _ hs, M.atF_ne _ _ hs, mul_one]

theorem mat_first (B : Bl) {k l : K} (h : k < l) (x : K) : (M.wW B h).mat (toLex (x, .first)) = M.hwd B k l x := by
  unfold Wd.mat wW hwd
  simp only [M.toLex_first_inj]

theorem mat_ne (B : Bl) {k l : K} (h : k < l) (x : K) {s : Slot M.D} (hs : s ≠ .first) :
    (M.wW B h).mat (toLex (x, s)) = 1 := by
  unfold Wd.mat wW
  simp only [M.toLex_ne hs, ite_false]

theorem pP_first {k l : K} (x : K) : pP (PM : M.Mat) (toLex (k, .first) : M.Pl) (toLex (l, .first)) (toLex (x, .first))
    = pP PM k l x := by
  unfold pP; simp only [M.toLex_first_inj]

theorem pP_ne {k l : K} (x : K) {s : Slot M.D} (hs : s ≠ .first) :
    pP (PM : M.Mat) (toLex (k, .first) : M.Pl) (toLex (l, .first)) (toLex (x, s)) = 1 := by
  unfold pP; simp only [M.toLex_ne hs, or_self, ite_false]

theorem atF_iA (r : Bool) (B : Bl) {k l : K} (h : k < l) (y : M.Pl) :
    M.atF (M.iA r B k l) y = iL r (M.wW B h) y := by
  rcases M.pl_cases y with ⟨x, rfl⟩ | ⟨x, s, hs, rfl⟩
  · rw [atF_first]; unfold iA iL
    rw [M.mat_first]; congr 1; exact (M.pP_first x).symm
  · rw [M.atF_ne _ _ hs]; unfold iL
    rw [M.mat_ne B h x hs]
    have := M.pP_ne (k := k) (l := l) x hs
    split_ifs
    · rfl
    · exact this.symm

theorem atF_iB (r : Bool) (B : Bl) {k l : K} (h : k < l) (y : M.Pl) :
    M.atF (M.iB r B k l) y = iR r (M.wW B h) y := by
  rcases M.pl_cases y with ⟨x, rfl⟩ | ⟨x, s, hs, rfl⟩
  · rw [atF_first]; unfold iB iR
    rw [M.mat_first]; congr 2; exact (M.pP_first x).symm
  · rw [M.atF_ne _ _ hs]; unfold iR
    rw [M.mat_ne B h x hs]
    have := M.pP_ne (k := k) (l := l) x hs
    split_ifs
    · rfl
    · rw [one_mul]; exact this.symm

omit [LinearOrder Bd] [Fintype Bd] in
theorem Tr_smul (c : K → ℝ) (J : K → Poly (Bl × A)) [Fintype Bd] :
    S.Tr (fun x => c x • J x) = (∏ x, c x) * S.Tr J := by
  unfold Sys.Tr Sys.path
  have : (fun k => c k • J k * S.Vk k * S.Gk k) = fun k => c k • (J k * S.Vk k * S.Gk k) := by
    funext k; simp only [smul_mul_assoc]
  rw [this, pull_smul, map_smul, map_smul, letters_prod, smul_eq_mul]

theorem le1_slot (a b : K) {s : Slot M.D} : le1 (toLex (a, .first) : M.Pl) (toLex (b, s)) = le1 a b := by
  unfold le1
  have : (toLex (a, Slot.first) : M.Pl) ≤ toLex (b, s) ↔ a ≤ b := by
    rw [Prod.Lex.toLex_le_toLex]
    constructor
    · rintro (h | h)
      · exact h.le
      · exact h.1.le
    · intro h
      rcases h.lt_or_eq with h | h
      · exact Or.inl h
      · exact Or.inr ⟨h, Slot.first_le s⟩
  simp only [this]

theorem es_slot {k l k' l' : K} (h : k < l) (h' : k' < l') (s : Slot M.D) :
    es (Electrons.pairParity (toLex (k, .first) : M.Pl) (toLex (l, .first))) (toLex (k', s)) (toLex (l', s))
      = es (Electrons.pairParity k l) k' l' := by
  rw [es_pair (M.slot_lt h _ _) (M.slot_lt h' _ _), es_pair h h']
  simp only [M.le1_slot]

omit [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K] in
theorem eps_sd (r : Bool) (B : Bl) : S.eps (M.sd r B) = sr r * S.eps B := by
  cases r
  · simp [sd, sr, M.eps_r]
  · simp [sd, sr]

/-- The dictionary (Lemma 4.5 (i)) for two words. -/
theorem term (r r' : Bool) {B B' : Bl} (hB : M.left B = true) (hB' : M.left B' = true) {k l k' l' : K}
    (h : k < l) (h' : k' < l') :
    es (Electrons.pairParity k l) k' l' * S.Tr (fun x => S.wd (M.sd r B) k l x * S.wd (M.sd r' B') k' l' x)
      = sr r * sr r' * T2H r r' (M.wW B h) (M.wW B' h') := by
  have e1 : S.Tr (fun x => S.wd (M.sd r B) k l x * S.wd (M.sd r' B') k' l' x)
      = Tr2 M.hm.m M.hm.C (fun x => M.hm.E x * (iL r (M.wW B h) x * iL r' (M.wW B' h') x))
        (fun x => M.hm.E x * (iR r (M.wW B h) x * iR r' (M.wW B' h') x)) := by
    have e2 := Tr_smul (S := S) (fun x => M.cη r B k l x * M.cη r' B' k' l' x)
      (fun x => S.wd (M.sd r B) k l x * S.wd (M.sd r' B') k' l' x)
    rw [prod_mul_distrib, M.prod_cη r B h, M.prod_cη r' B' h', one_mul, one_mul] at e2
    rw [← e2, M.Tr_eq _ (fun x => M.iA r B k l x * M.iA r' B' k' l' x) (fun x => M.iB r B k l x * M.iB r' B' k' l' x)]
    · have f1 : M.atF (fun x => M.iA r B k l x * M.iA r' B' k' l' x)
          = fun x => iL r (M.wW B h) x * iL r' (M.wW B' h') x := by
        funext y; rw [M.atF_mul (M.iA r B k l) (M.iA r' B' k' l'), M.atF_iA r B h, M.atF_iA r' B' h']
      have f2 : M.atF (fun x => M.iB r B k l x * M.iB r' B' k' l' x)
          = fun x => iR r (M.wW B h) x * iR r' (M.wW B' h') x := by
        funext y; rw [M.atF_mul (M.iB r B k l) (M.iB r' B' k' l'), M.atF_iB r B h, M.atF_iB r' B' h']
      rw [f1, f2]
    · intro x
      rw [← smul_mul_smul_comm, map_mul, M.im_wd r hB, M.im_wd r' hB', ← mul_kronecker_mul]
  rw [e1]
  unfold T2H
  have e3 : es (M.wW B h).par (M.wW B' h').u (M.wW B' h').v = es (Electrons.pairParity k l) k' l' :=
    M.es_slot h h' .first
  rw [e3]
  have s1 : ∀ r, sr r * sr r = 1 := fun r => by cases r <;> simp [sr]
  have key : ∀ T s s' e : ℝ, s * s = 1 → s' * s' = 1 → e * T = s * s' * (s * s' * e * T) := by
    intro T s s' e h1 h2
    linear_combination (- (e * T) * (s' * s')) * h1 - (e * T) * h2
  exact key _ _ _ _ (s1 r) (s1 r')

/-! ### Vectors of words -/

/-- Half amplitude of `ψ_B(k) ψ_B(l)`. -/
def A1r (B : Bl) (k l : K) : Fock M.Pl := if h : k < l then A1 (M.wW B h) else 0
/-- Half amplitude of two words. -/
def A2r (B : Bl) (k l : K) (B' : Bl) (k' l' : K) : Fock M.Pl :=
  if h : k < l then if h' : k' < l' then A2 (M.wW B h) (M.wW B' h') else 0 else 0

variable (w : K → K → ℝ)

/-- `a[X_B]`. -/
def XV (B : Bl) : Fock M.Pl := ∑ k, ∑ l, (S.eps B * S.cf w k l) • M.A1r B k l
/-- `a[X_B X_{B'}]`. -/
def XV2 (B B' : Bl) : Fock M.Pl :=
  ∑ k, ∑ l, ∑ k', ∑ l', ((S.eps B * S.cf w k l) * (S.eps B' * S.cf w k' l')) • M.A2r B k l B' k' l'

theorem XX_gen (r r' : Bool) {B B' : Bl} (hB : M.left B = true) (hB' : M.left B' = true) :
    S.XX w (M.sd r B) (M.sd r' B') = ∑ k, ∑ l, ∑ k', ∑ l', (S.eps B * S.cf w k l) * (S.eps B' * S.cf w k' l') *
      (if h : k < l then if h' : k' < l' then T2H r r' (M.wW B h) (M.wW B' h') else 0 else 0) := by
  unfold Sys.XX
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun k' _ => sum_congr rfl fun l' _ => ?_
  by_cases h : k < l
  · by_cases h' : k' < l'
    · rw [M.term r r' hB hB' h h', dite_eq_left h, dite_eq_left h', M.eps_sd, M.eps_sd]
      have s1 : ∀ r, sr r * sr r = 1 := fun r => by cases r <;> simp [sr]
      have key : ∀ T s s' x y x' y' : ℝ, s * s = 1 → s' * s' = 1 →
          s * x * y * (s' * x' * y') * (s * s' * T) = x * y * (x' * y') * T := by
        intro T s s' x y x' y' h1 h2
        linear_combination (x * y * x' * y' * T * (s' * s')) * h1 + (x * y * x' * y' * T) * h2
      exact key _ _ _ _ _ _ _ (s1 r) (s1 r')
    · simp [Sys.cf, h']
  · simp [Sys.cf, h]

theorem XX_ll {B B' : Bl} (hB : M.left B = true) (hB' : M.left B' = true) :
    S.XX w B B' = ip M.hm.m (M.XV2 w B B') (A0 M.hm) := by
  have h0 := M.XX_gen w true true hB hB'
  simp only [sd, ite_true] at h0
  rw [h0]; unfold XV2
  simp only [ip_sum_left, ip_smul_left]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun k' _ => sum_congr rfl fun l' _ => ?_
  congr 1
  unfold A2r; split_ifs
  · exact T2H_tt _ _
  · simp [ip]
  · simp [ip]

theorem XX_rr {B B' : Bl} (hB : M.left B = true) (hB' : M.left B' = true) :
    S.XX w (M.r B) (M.r B') = ip M.hm.m (A0 M.hm) (M.XV2 w B B') := by
  have h0 := M.XX_gen w false false hB hB'
  simp only [sd, Bool.false_eq_true, ite_false] at h0
  rw [h0]; unfold XV2
  simp only [ip_sum_right, ip_smul_right]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun k' _ => sum_congr rfl fun l' _ => ?_
  congr 1
  unfold A2r; split_ifs
  · exact T2H_ff _ _
  · simp [ip]
  · simp [ip]

theorem XX_lr {B B' : Bl} (hB : M.left B = true) (hB' : M.left B' = true) :
    S.XX w B (M.r B') = ip M.hm.m (M.XV w B) (M.XV w B') := by
  have h0 := M.XX_gen w true false hB hB'
  simp only [sd, ite_true, Bool.false_eq_true, ite_false] at h0
  rw [h0]
  conv_rhs => rw [XV, ip_sum2]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [XV, ip_sum2r, mul_sum]
  refine sum_congr rfl fun k' _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l' _ => ?_
  rw [mul_assoc]; congr 2
  unfold A1r
  by_cases h : k < l
  · by_cases h' : k' < l'
    · rw [dite_eq_left h, dite_eq_left h', dite_eq_left h, dite_eq_left h']; exact T2H_tf _ _
    · simp [h', ip]
  · simp [h, ip]

theorem XX_rl {B B' : Bl} (hB : M.left B = true) (hB' : M.left B' = true) :
    S.XX w (M.r B) B' = ip M.hm.m (M.XV w B') (M.XV w B) := by
  have h0 := M.XX_gen w false true hB hB'
  simp only [sd, ite_true, Bool.false_eq_true, ite_false] at h0
  rw [h0, ip_comm]
  conv_rhs => rw [XV, ip_sum2]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [XV, ip_sum2r, mul_sum]
  refine sum_congr rfl fun k' _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun l' _ => ?_
  rw [mul_assoc]; congr 2
  unfold A1r
  by_cases h : k < l
  · by_cases h' : k' < l'
    · rw [dite_eq_left h, dite_eq_left h', dite_eq_left h, dite_eq_left h', ip_comm]; exact T2H_ft _ _
    · simp [h', ip]
  · simp [h, ip]

theorem XV2_symm (B B' : Bl) : M.XV2 w B B' = M.XV2 w B' B := by
  have hs := fun ξ : Finset M.Pl => Electrons.sum4_swap (fun k l k' l' : K =>
    ((S.eps B * S.cf w k l) * (S.eps B' * S.cf w k' l')) * M.A2r B k l B' k' l' ξ)
  funext ξ
  unfold XV2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hs ξ]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun k' _ => sum_congr rfl fun l' _ => ?_
  have : M.A2r B k' l' B' k l = M.A2r B' k l B k' l' := by
    unfold A2r
    by_cases h : k < l
    · by_cases h' : k' < l'
      · simp only [h, h', dite_true]
        apply A2_comm
        have first_of : ∀ (B : Bl) {k l : K} (h : k < l) (x : M.Pl), (x = (M.wW B h).u ∨ x = (M.wW B h).v) →
            ∃ j, x = toLex (j, .first) := by
          rintro B k l h x (h1 | h1)
          · exact ⟨k, h1⟩
          · exact ⟨l, h1⟩
        intro x h1 h2
        obtain ⟨j, rfl⟩ := first_of _ _ _ h1
        rw [M.mat_first, M.mat_first]
        have g1 : j = k' ∨ j = l' := h1.imp (M.toLex_first_inj).1 (M.toLex_first_inj).1
        have g2 : j = k ∨ j = l := h2.imp (M.toLex_first_inj).1 (M.toLex_first_inj).1
        have v1 : M.hwd B k' l' j = M.hpsi B j := by
          unfold hwd; rcases g1 with rfl | rfl
          · simp
          · simp [h'.ne']
        have v2 : M.hwd B' k l j = M.hpsi B' j := by
          unfold hwd; rcases g2 with rfl | rfl
          · simp
          · simp [h.ne']
        rw [v1, v2]; exact M.anti_hpsi j B B'
      · simp [h']
    · simp [h]
  rw [this]; ring

include M in
theorem XX_symm (B B' : Bl) : S.XX w B B' = S.XX w B' B := by
  have hr : ∀ B : Bl, ∃ C, M.left C = true ∧ (B = C ∨ B = M.r C) := by
    intro B
    by_cases h : M.left B = true
    · exact ⟨B, h, Or.inl rfl⟩
    · exact ⟨M.r B, by rw [M.left_r]; simpa using h, Or.inr (M.rr B).symm⟩
  obtain ⟨C, hC, h1⟩ := hr B
  obtain ⟨C', hC', h2⟩ := hr B'
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
  · rw [M.XX_ll w hC hC', M.XX_ll w hC' hC, M.XV2_symm]
  · rw [M.XX_lr w hC hC', M.XX_rl w hC' hC]
  · rw [M.XX_rl w hC hC', M.XX_lr w hC' hC]
  · rw [M.XX_rr w hC hC', M.XX_rr w hC' hC, M.XV2_symm]

/-! ### Crossing words -/

/-- The kernel of the word on the places of the crossing bond `d`. -/
def wk (d : M.D) (x y : M.Pl) : ℝ :=
  if (ofLex x).2 = .letter d ∧ (ofLex y).2 = .letter d then w (ofLex x).1 (ofLex y).1 else 0

theorem hpsi_Psi (B : Bl) (d : M.D) (k : K) : M.hpsi B k * M.Psi d k = M.Psi d k * M.hpsi B k := by
  unfold Psi
  rw [mul_assoc, M.PM_hpsi, mul_neg, ← mul_assoc, ← mul_assoc, M.anti_hpsi k B, neg_mul]

/-- Positions between the first slot and the letter `d` of the step `k`. -/
theorem between_slots {k : K} {d : M.D} {x : M.Pl} (h1 : toLex (k, .first) ≤ x) (h2 : x ≤ toLex (k, .letter d)) :
    x = toLex (k, .first) ∨ ∃ d', x = toLex (k, .letter d') := by
  obtain ⟨⟨k', s⟩, rfl⟩ := toLex.surjective x
  rw [Prod.Lex.toLex_le_toLex] at h1 h2
  have hk : k = k' := by
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · exact absurd h1 h2.not_gt
      · exact h2.1.symm
    · exact h1.1
  subst hk
  have h3 : s ≤ .letter d := by
    rcases h2 with h2 | h2
    · exact absurd h2 (lt_irrefl _)
    · exact h2.2
  cases s
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact absurd h3 (Slot.letter_lt_last d).not_ge

theorem choose_comm (B : Bl) {k : K} {d : M.D} (ξ : Finset M.Pl) {x : M.Pl} (h1 : toLex (k, .first) ≤ x)
    (h2 : x ≤ toLex (k, .letter d)) :
    M.hpsi B k * choose M.hm.C ξ x = choose M.hm.C ξ x * M.hpsi B k := by
  unfold choose; split_ifs
  · rcases M.between_slots h1 h2 with rfl | ⟨d', rfl⟩
    · show M.hpsi B k * (0 : M.Mat) = 0 * _; simp
    · exact M.hpsi_Psi B d' k
  · simp

/-- A crossing word may be inserted at the places of its bond. -/
theorem cross_amp (d : M.D) {k l : K} (h : k < l) (J : M.Pl → M.Mat)
    (hJ1 : ∀ k (s : Slot M.D), s ≠ .first → J (toLex (k, s)) = 1) :
    amp (fun x => M.hm.E x * (J x * (M.wW (M.lend d.1) h).mat x)) M.hm.C
      = amp (fun x => M.hm.E x * (J x * pw M.hm.C PM (toLex (k, .letter d)) (toLex (l, .letter d)) x)) M.hm.C := by
  funext ξ
  unfold amp
  congr 1
  set u0 : M.Pl := toLex (k, .first)
  set u1 : M.Pl := toLex (k, .letter d)
  set v0 : M.Pl := toLex (l, .first)
  set v1 : M.Pl := toLex (l, .letter d)
  have hu : u0 < u1 := Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Slot.first_lt_letter d⟩)
  have hv : v0 < v1 := Prod.Lex.toLex_lt_toLex.2 (Or.inr ⟨rfl, Slot.first_lt_letter d⟩)
  have uv0 : u0 < v0 := M.slot_lt h _ _
  have uv1 : u1 < v1 := M.slot_lt h _ _
  have u1v0 : u1 < v0 := M.slot_lt h _ _
  have E1 : ∀ (j : K) (x : M.Pl), toLex (j, .first) < x → x ≤ toLex (j, .letter d) → M.hm.E x * J x = 1 := by
    intro j x h1 h2
    rcases M.between_slots h1.le h2 with rfl | ⟨d', rfl⟩
    · exact absurd h1 (lt_irrefl _)
    · rw [hJ1 j _ (by simp), mul_one]; rfl
  have m1 := move_insertion (M := fun x => M.hm.E x * J x)
    (c := fun x => (if x = v0 then M.hpsi (M.lend d.1) l else 1) * choose M.hm.C ξ x)
    (X := M.hpsi (M.lend d.1) k) hu (E1 k)
    (fun x h1 h2 => by
      have : x ≠ v0 := (h2.trans u1v0).ne
      simp only [this, ite_false, one_mul]
      exact M.choose_comm _ ξ h1 h2.le) (letters M.Pl) letters_pairwise (mem_letters _) (mem_letters _)
  have m2 := move_insertion (M := fun x => M.hm.E x * J x * (if x = u1 then M.hpsi (M.lend d.1) k else 1))
    (c := choose M.hm.C ξ) (X := M.hpsi (M.lend d.1) l) hv
    (fun x h1 h2 => by
      have : x ≠ u1 := (u1v0.trans h1).ne'
      simp only [this, ite_false, mul_one]; exact E1 l x h1 h2)
    (fun x h1 h2 => M.choose_comm _ ξ h1 h2.le) (letters M.Pl) letters_pairwise (mem_letters _) (mem_letters _)
  have r1 : (fun x => M.hm.E x * (J x * (M.wW (M.lend d.1) h).mat x) * choose M.hm.C ξ x)
      = fun x => M.hm.E x * J x * (if x = u0 then M.hpsi (M.lend d.1) k else 1) *
        ((if x = v0 then M.hpsi (M.lend d.1) l else 1) * choose M.hm.C ξ x) := by
    funext x
    have : (M.wW (M.lend d.1) h).mat x = (if x = u0 then M.hpsi (M.lend d.1) k else 1) *
        (if x = v0 then M.hpsi (M.lend d.1) l else 1) := by
      show (if x = u0 then M.hpsi (M.lend d.1) k else if x = v0 then M.hpsi (M.lend d.1) l else 1) = _
      by_cases h1 : x = u0
      · simp [h1, uv0.ne]
      · simp [h1]
    rw [this]; simp only [mul_assoc]
  have r2 : (fun x => M.hm.E x * (J x * pw M.hm.C PM u1 v1 x) * choose M.hm.C ξ x)
      = fun x => M.hm.E x * J x * (if x = u1 then M.hpsi (M.lend d.1) k else 1) *
        (if x = v1 then M.hpsi (M.lend d.1) l else 1) * choose M.hm.C ξ x := by
    funext x
    have hC : ∀ j, M.hm.C (toLex (j, .letter d)) * PM = M.hpsi (M.lend d.1) j := by
      intro j
      show M.hpsi (M.lend d.1) j * PM * PM = _
      rw [mul_assoc, PM_sq, mul_one]
    have : pw M.hm.C PM u1 v1 x = (if x = u1 then M.hpsi (M.lend d.1) k else 1) *
        (if x = v1 then M.hpsi (M.lend d.1) l else 1) := by
      unfold pw
      by_cases h1 : x = u1
      · simp only [h1, true_or, ite_true, uv1.ne, ite_false, mul_one]; exact hC k
      · by_cases h2 : x = v1
        · simp only [h2, uv1.ne', or_true, ite_true, ite_false, one_mul]; exact hC l
        · simp [h1, h2]
    rw [this]; simp only [mul_assoc]
  rw [r1, r2, m1, ← m2]; simp only [mul_assoc]

/-- Lemma 4.5 (ii) with the sum over the steps. -/
theorem cross_sum (hw : ∀ k l, w k l = - w l k) (d : M.D) (J : M.Pl → M.Mat) (ε : M.Pl → ℝ)
    (hε : ∀ x, ε x * ε x = 1) (hJ : ∀ x, PM * J x = ε x • (J x * PM))
    (hJ1 : ∀ k (s : Slot M.D), s ≠ .first → J (toLex (k, s)) = 1)
    (hes : ∀ k l, k < l → es ε (toLex (k, .letter d)) (toLex (l, .letter d))
      = es ε (toLex (k, .first)) (toLex (l, .first))) :
    ∑ k, ∑ l, S.cf w k l • (if h : k < l then es ε (toLex (k, .first)) (toLex (l, .first)) •
        amp (fun x => M.hm.E x * (J x * (M.wW (M.lend d.1) h).mat x)) M.hm.C else 0)
      = - Am M.hm.m (M.wk w d) (amp (fun x => M.hm.E x * J x) M.hm.C) := by
  have hwk : ∀ x y, M.wk w d x y = - M.wk w d y x := by
    intro x y; unfold wk
    by_cases h1 : (ofLex x).2 = .letter d <;> by_cases h2 : (ofLex y).2 = .letter d <;> simp [h1, h2]
    exact hw _ _
  rw [← letter_sum' (H := M.hm) J ε hε hJ (M.wk w d) hwk]
  let ι : K → M.Pl := fun k => toLex (k, .letter d)
  have hι : Function.Injective ι := fun k k' h => congrArg (fun x : M.Pl => (ofLex x).1) h
  have hr : ∀ x : M.Pl, x ∉ Set.range ι → (ofLex x).2 ≠ .letter d := by
    intro x hx h
    exact hx ⟨(ofLex x).1, by show toLex ((ofLex x).1, Slot.letter d) = x; rw [← h]; rfl⟩
  refine Fintype.sum_of_injective ι hι _ _ (fun x hx => ?_) fun k => ?_
  · refine sum_eq_zero fun y _ => ?_
    have : cfH M.hm (M.wk w d) x y = 0 := by simp [cfH, wk, hr x hx]
    rw [this, zero_smul]
  · refine Fintype.sum_of_injective ι hι _ _ (fun y hy => ?_) fun l => ?_
    · have : cfH M.hm (M.wk w d) (ι k) y = 0 := by simp [cfH, wk, hr y hy]
      rw [this, zero_smul]
    · by_cases h : k < l
      · have h1 : ι k < ι l := M.slot_lt h _ _
        have h2 : cfH M.hm (M.wk w d) (ι k) (ι l) = S.cf w k l := by
          unfold cfH Sys.cf
          rw [ite_eq_left h1, ite_eq_left h]
          show S.g k * S.g l * M.wk w d (ι k) (ι l) = _
          simp [wk, ι]
        rw [h2, dite_eq_left h, M.cross_amp d h J hJ1, hes k l h]; rfl
      · have h1 : ¬ ι k < ι l := by
          intro h1
          rcases Prod.Lex.toLex_lt_toLex.1 h1 with h2 | h2
          · exact h h2
          · exact absurd h2.2 (lt_irrefl _)
        rw [dite_eq_right h, smul_zero]
        unfold cfH; rw [ite_eq_right h1, zero_smul]

theorem XV_cross (hw : ∀ k l, w k l = - w l k) (d : M.D) :
    M.XV w (M.lend d.1) = (- S.eps (M.lend d.1)) • Am M.hm.m (M.wk w d) (A0 M.hm) := by
  have h := M.cross_sum w hw d (fun _ => 1) (fun _ => 1) (fun _ => by norm_num) (fun _ => by simp) (fun _ _ _ => rfl)
    (fun _ _ _ => by rw [es_const_one, es_const_one])
  simp only [es_const_one, one_smul, one_mul, mul_one] at h
  rw [neg_smul, ← smul_neg]
  have h0 : amp (fun x => M.hm.E x) M.hm.C = A0 M.hm := rfl
  rw [← h0, ← h, smul_sum]
  unfold XV A1r A1
  refine sum_congr rfl fun k _ => ?_
  rw [smul_sum]
  exact sum_congr rfl fun l _ => by rw [smul_smul]

theorem A2_cross (hw : ∀ k l, w k l = - w l k) (B : Bl) (d : M.D) (k l : K) :
    ∑ k', ∑ l', S.cf w k' l' • M.A2r B k l (M.lend d.1) k' l' = - Am M.hm.m (M.wk w d) (M.A1r B k l) := by
  by_cases h : k < l
  · have h1 := M.cross_sum w hw d (M.wW B h).mat (M.wW B h).par
      (fun x => by unfold Wd.par Electrons.pairParity; split_ifs <;> norm_num) (M.wW B h).mat_parity
      (fun k s hs => M.mat_ne B h k hs) (fun k' l' h' => by
        have e1 := M.es_slot h h' (.letter d)
        have e2 := M.es_slot h h' .first
        exact e1.trans e2.symm)
    unfold A1r
    rw [dite_eq_left h]
    unfold A1
    rw [← h1]
    refine sum_congr rfl fun k' _ => sum_congr rfl fun l' _ => ?_
    unfold A2r; rw [dite_eq_left h]; rfl
  · unfold A2r A1r; simp [h]

theorem XV2_cross (hw : ∀ k l, w k l = - w l k) (B : Bl) (d : M.D) :
    M.XV2 w B (M.lend d.1) = (- S.eps (M.lend d.1)) • Am M.hm.m (M.wk w d) (M.XV w B) := by
  unfold XV2 XV
  simp only [map_sum, map_smul, smul_sum]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  have h := M.A2_cross w hw B d k l
  have h' : Am M.hm.m (M.wk w d) (M.A1r B k l) = - ∑ k', ∑ l', S.cf w k' l' • M.A2r B k l (M.lend d.1) k' l' := by
    rw [h, neg_neg]
  rw [h', smul_neg, smul_neg, neg_smul, neg_neg, smul_sum, smul_sum]
  refine sum_congr rfl fun k' _ => ?_
  rw [smul_sum, smul_sum]
  refine sum_congr rfl fun l' _ => ?_
  rw [smul_smul, smul_smul]; congr 1; ring

theorem wnorm_wk (d : M.D) : wnorm M.hm.m (M.wk w d) = S.wn w := by
  let ι : K → M.Pl := fun k => toLex (k, .letter d)
  have hι : Function.Injective ι := fun k k' h => congrArg (fun x : M.Pl => (ofLex x).1) h
  have hr : ∀ x : M.Pl, x ∉ Set.range ι → (ofLex x).2 ≠ .letter d := by
    intro x hx h
    exact hx ⟨(ofLex x).1, by show toLex ((ofLex x).1, Slot.letter d) = x; rw [← h]; rfl⟩
  unfold wnorm Sys.wn
  refine (Fintype.sum_of_injective ι hι _ _ (fun x hx => ?_) fun k => ?_).symm
  · exact sum_eq_zero fun y _ => by simp [wk, hr x hx]
  · refine Fintype.sum_of_injective ι hι _ _ (fun y hy => ?_) fun l => ?_
    · simp [wk, hr y hy]
    · show _ = S.g k * S.g l * M.wk w d (ι k) (ι l) ^ 2
      simp [wk, ι]

/-! ### The mirror form -/

/-- `⟨a, D_b a⟩` for a crossing bond, `0` otherwise. -/
def dval (b : Bd) : ℝ := if h : M.R.side b = 0 then
  ip M.hm.m (A0 M.hm) (dGamma M.hm.m (wwT M.hm.m (M.wk w ⟨b, h⟩)) (A0 M.hm)) else 0

/-- The antisymmetric operator of a crossing bond. -/
def Kop (b : Bd) : Module.End ℝ (Fock M.Pl) := if h : M.R.side b = 0 then
  Am M.hm.m (M.wk w ⟨b, h⟩) - Ap (M.wk w ⟨b, h⟩) else 0

/-- **`Z = |a|²`.** -/
theorem Z_eq : S.Z = ip M.hm.m (A0 M.hm) (A0 M.hm) := by
  unfold Sys.Z
  have h1 : ∀ x, M.atF (fun _ => 1) x = 1 := fun x => by
    rcases M.pl_cases x with ⟨k, rfl⟩ | ⟨k, s, hs, rfl⟩
    · rfl
    · exact M.atF_ne _ _ hs
  rw [M.Tr_eq _ (fun _ => 1) (fun _ => 1) fun x => by simp, trace_identity]
  simp only [h1, mul_one]; rfl

theorem KK_alt (b b' : Bd) : S.KK w b b'
    = (S.XX w (S.p b) (S.p b') - S.XX w (S.p b) (S.q b')) - (S.XX w (S.q b) (S.p b') - S.XX w (S.q b) (S.q b')) := by
  unfold Sys.KK; ring

/-- Section 4.5: the six formulas. -/
def toForm (hw : ∀ k l, w k l = - w l k) :
    MirrorForm Bd 1 (S.KK w) (fun _ => (1 / 2 : ℝ) * S.wn w * S.Z) (M.dval w) where
  R := M.R
  E := Fock M.Pl
  ip := ipB M.hm.m
  symm := ip_comm M.hm.m
  nonneg := ip_self_nonneg M.hm.m M.hm.m_nonneg
  K := M.Kop w
  antisymm b hb x y := by
    unfold Kop; rw [dite_eq_left hb]
    have h1 := ip_Ap M.hm.m (M.wk w ⟨b, hb⟩) x y
    have h2 := ip_Am M.hm.m (M.wk w ⟨b, hb⟩) x y
    simp only [← ipB_apply, LinearMap.sub_apply, map_sub] at *
    linarith
  a := A0 M.hm
  α b := M.XV w (S.p b) - M.XV w (S.q b)
  α2 b b' := M.XV2 w (S.p b) (S.p b') - M.XV2 w (S.p b) (S.q b') - M.XV2 w (S.q b) (S.p b')
    + M.XV2 w (S.q b) (S.q b')
  δ _ := 0
  c' _ := (1 / 2 : ℝ) * S.wn w
  Zc _ := by rw [one_mul, M.Z_eq]; rfl
  c_θ _ := rfl
  G_ll b b' h h' := by
    obtain ⟨h1, h2⟩ := M.side_left b h
    obtain ⟨h3, h4⟩ := M.side_left b' h'
    unfold Sys.KK
    rw [M.XX_ll w h1 h3, M.XX_ll w h1 h4, M.XX_ll w h2 h3, M.XX_ll w h2 h4]
    simp only [← ipB_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, one_mul]
  G_rr b b' h h' := by
    obtain ⟨h1, h2⟩ := M.side_left b h
    obtain ⟨h3, h4⟩ := M.side_left b' h'
    unfold Sys.KK
    rw [M.θp b h, M.θq b h, M.θp b' h', M.θq b' h', M.s_neg, M.s_neg, M.XX_rr w h2 h4, M.XX_rr w h2 h3,
      M.XX_rr w h1 h4, M.XX_rr w h1 h3]
    simp only [← ipB_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; ring
  G_lr b b' h h' := by
    obtain ⟨h1, h2⟩ := M.side_left b h
    obtain ⟨h3, h4⟩ := M.side_left b' h'
    unfold Sys.KK
    rw [M.θp b' h', M.θq b' h', M.s_neg, M.XX_lr w h1 h4, M.XX_lr w h1 h3, M.XX_lr w h2 h4, M.XX_lr w h2 h3]
    simp only [← ipB_apply, map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply]; ring
  G_l0 b b' h h' := by
    obtain ⟨h1, h2⟩ := M.side_left b h
    have hB := M.lend_left h'
    have hκ := eps_sq S (M.lend b')
    have c1 := M.XV_cross w hw ⟨b', h'⟩
    have c2 := fun B => M.XV2_cross w hw B ⟨b', h'⟩
    dsimp only at c1 c2
    have k1 := ip_Am M.hm.m (M.wk w ⟨b', h'⟩) (M.XV w (S.p b)) (A0 M.hm)
    have k2 := ip_Am M.hm.m (M.wk w ⟨b', h'⟩) (M.XV w (S.q b)) (A0 M.hm)
    rw [KK_alt, M.ends h' (S.XX w (S.p b)), M.ends h' (S.XX w (S.q b)), M.XX_ll w h1 hB, M.XX_lr w h1 hB,
      M.XX_ll w h2 hB, M.XX_lr w h2 hB, c2, c2, c1]
    unfold Kop; rw [dite_eq_left h']
    simp only [← ipB_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at *
    rw [k1, k2]
    linear_combination (ipB M.hm.m (M.XV w (S.p b)) (Am M.hm.m (M.wk w ⟨b', h'⟩) (A0 M.hm))
      - ipB M.hm.m (M.XV w (S.q b)) (Am M.hm.m (M.wk w ⟨b', h'⟩) (A0 M.hm))
      - ipB M.hm.m (M.XV w (S.p b)) (Ap (M.wk w ⟨b', h'⟩) (A0 M.hm))
      + ipB M.hm.m (M.XV w (S.q b)) (Ap (M.wk w ⟨b', h'⟩) (A0 M.hm))) * hκ
  G_r0 b b' h h' := by
    obtain ⟨h1, h2⟩ := M.side_left b h
    have hB := M.lend_left h'
    have hκ := eps_sq S (M.lend b')
    have c1 := M.XV_cross w hw ⟨b', h'⟩
    have c2 := fun B => M.XV2_cross w hw B ⟨b', h'⟩
    dsimp only at c1 c2
    have k1 := ip_Am M.hm.m (M.wk w ⟨b', h'⟩) (A0 M.hm) (M.XV w (S.p b))
    have k2 := ip_Am M.hm.m (M.wk w ⟨b', h'⟩) (A0 M.hm) (M.XV w (S.q b))
    rw [KK_alt, M.θp b h, M.θq b h, M.ends h' (S.XX w (M.r (S.q b))), M.ends h' (S.XX w (M.r (S.p b))),
      M.XX_rl w h2 hB, M.XX_rr w h2 hB, M.XX_rl w h1 hB, M.XX_rr w h1 hB, c2, c2, c1, M.s_neg]
    unfold Kop; rw [dite_eq_left h']
    simp only [← ipB_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul] at *
    rw [k1, k2]
    linear_combination (ipB M.hm.m (A0 M.hm) (Am M.hm.m (M.wk w ⟨b', h'⟩) (M.XV w (S.q b)))
      - ipB M.hm.m (A0 M.hm) (Am M.hm.m (M.wk w ⟨b', h'⟩) (M.XV w (S.p b)))
      - ipB M.hm.m (A0 M.hm) (Ap (M.wk w ⟨b', h'⟩) (M.XV w (S.q b)))
      + ipB M.hm.m (A0 M.hm) (Ap (M.wk w ⟨b', h'⟩) (M.XV w (S.p b)))) * hκ
  G_00 b b' h h' := by
    have hB := M.lend_left h
    have hB' := M.lend_left h'
    have hκ := eps_sq S (M.lend b)
    have hκ' := eps_sq S (M.lend b')
    have c1 := M.XV_cross w hw ⟨b, h⟩
    have c1' := M.XV_cross w hw ⟨b', h'⟩
    have c2 := M.XV2_cross w hw (M.lend b) ⟨b', h'⟩
    dsimp only at c1 c1' c2
    rw [c1, map_smul, smul_smul] at c2
    have hwk : ∀ d : M.D, ∀ x y, M.wk w d x y = - M.wk w d y x := by
      intro d x y; unfold wk
      by_cases h1 : (ofLex x).2 = .letter d <;> by_cases h2 : (ofLex y).2 = .letter d <;> simp [h1, h2]
      exact hw _ _
    have hr : ip M.hm.m (A0 M.hm) (Am M.hm.m (M.wk w ⟨b, h⟩) (Ap (M.wk w ⟨b', h'⟩) (A0 M.hm)))
        = ip M.hm.m (A0 M.hm) (Ap (M.wk w ⟨b', h'⟩) (Am M.hm.m (M.wk w ⟨b, h⟩) (A0 M.hm)))
          + (if b = b' then (1 / 2 : ℝ) * S.wn w * S.Z - M.dval w b else 0) := by
      by_cases hbb : b = b'
      · subst hbb
        have h1 := congrArg (fun T : Module.End ℝ (Fock M.Pl) => ip M.hm.m (A0 M.hm) (T (A0 M.hm)))
          (commutator M.hm.m (M.wk w ⟨b, h⟩) (hwk _))
        have h2 := M.Z_eq
        have h3 : M.dval w b = ip M.hm.m (A0 M.hm) (dGamma M.hm.m (wwT M.hm.m (M.wk w ⟨b, h⟩)) (A0 M.hm)) := by
          unfold dval; rw [dite_eq_left h]
        rw [h3, M.wnorm_wk] at *
        simp only [← ipB_apply, LinearMap.sub_apply, map_sub, Module.End.mul_apply,
          LinearMap.smul_apply, map_smul, smul_eq_mul, Module.End.one_apply, ite_true] at *
        rw [h2]; linarith
      · let T : M.D → Finset M.Pl := fun d => univ.filter fun x => (ofLex x).2 = .letter d
        have hT : ∀ d x y, M.wk w d x y ≠ 0 → x ∈ T d ∧ y ∈ T d := by
          intro d x y hne
          unfold wk at hne
          by_cases h1 : (ofLex x).2 = .letter d ∧ (ofLex y).2 = .letter d
          · simp [T, h1.1, h1.2]
          · rw [ite_eq_right h1] at hne; exact absurd rfl hne
        have hdis : Disjoint (T ⟨b, h⟩) (T ⟨b', h'⟩) := by
          rw [disjoint_left]
          intro x h1 h2
          have g1 : (ofLex x).2 = .letter ⟨b, h⟩ := (mem_filter.1 h1).2
          have g2 : (ofLex x).2 = .letter ⟨b', h'⟩ := (mem_filter.1 h2).2
          rw [g1] at g2
          exact hbb (congrArg Subtype.val (Slot.letter.inj g2))
        have h1 := congrArg (fun T : Module.End ℝ (Fock M.Pl) => T (A0 M.hm))
          (Am_Ap_commute_of_disjoint M.hm.m _ _ hdis (M.wk w ⟨b, h⟩) (M.wk w ⟨b', h'⟩) (hwk _) (hwk _)
            (hT _) (hT _)).eq
        have h2 : Am M.hm.m (M.wk w ⟨b, h⟩) (Ap (M.wk w ⟨b', h'⟩) (A0 M.hm))
            = Ap (M.wk w ⟨b', h'⟩) (Am M.hm.m (M.wk w ⟨b, h⟩) (A0 M.hm)) := h1
        rw [h2, ite_eq_right hbb, add_zero]
    have alg := cross_algebra M.hm.m (M.wk w ⟨b, h⟩) (M.wk w ⟨b', h'⟩) (A0 M.hm) _ hr
    have hKK : S.KK w b b' = S.eps (M.lend b) * S.eps (M.lend b') *
        (S.XX w (M.lend b) (M.lend b') - S.XX w (M.lend b) (M.r (M.lend b'))
          - S.XX w (M.r (M.lend b)) (M.lend b') + S.XX w (M.r (M.lend b)) (M.r (M.lend b'))) := by
      have e1 := M.ends h fun C => S.XX w C (S.p b') - S.XX w C (S.q b')
      rw [KK_alt, e1, M.ends h' (S.XX w (M.lend b)), M.ends h' (S.XX w (M.r (M.lend b)))]; ring
    rw [one_mul, hKK, M.XX_ll w hB hB', M.XX_lr w hB hB', M.XX_rl w hB hB', M.XX_rr w hB hB', c2, c1, c1']
    unfold Kop; rw [dite_eq_left h, dite_eq_left h']
    simp only [← ipB_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at alg ⊢
    have h5 : (S.eps (M.lend b) * S.eps (M.lend b')) * (S.eps (M.lend b) * S.eps (M.lend b')) = 1 := by
      linear_combination (S.eps (M.lend b') * S.eps (M.lend b')) * hκ + hκ'
    rw [← sub_eq_iff_eq_add] at alg
    rw [← alg]
    linear_combination (ipB M.hm.m (Am M.hm.m (M.wk w ⟨b', h'⟩) (Am M.hm.m (M.wk w ⟨b, h⟩) (A0 M.hm))) (A0 M.hm)
      + ipB M.hm.m (A0 M.hm) (Am M.hm.m (M.wk w ⟨b', h'⟩) (Am M.hm.m (M.wk w ⟨b, h⟩) (A0 M.hm)))
      - ipB M.hm.m (Am M.hm.m (M.wk w ⟨b, h⟩) (A0 M.hm)) (Am M.hm.m (M.wk w ⟨b', h'⟩) (A0 M.hm))
      - ipB M.hm.m (Am M.hm.m (M.wk w ⟨b', h'⟩) (A0 M.hm)) (Am M.hm.m (M.wk w ⟨b, h⟩) (A0 M.hm))) * h5
  d_l b h := by
    have : M.dval w b = 0 := by unfold dval; rw [dite_eq_right (by rw [h]; decide)]
    rw [this]; simp
  d_r b h := by
    have : M.dval w (M.R.θ b) = 0 := by
      unfold dval; rw [dite_eq_right (by rw [M.R.side_θ, h]; decide)]
    rw [this, mul_zero]; exact (map_zero _).symm
  d_nonneg b h := by
    unfold dval; rw [dite_eq_left h]
    exact dGamma_wwT_nonneg M.hm.m M.hm.m_nonneg _ _

end Mir

/-- **Theorem 4.1 (finite Gaussian domination)** for a system of blocks with mirror planes.
`S.Z = Tr ∏ V_k 𝒢_k` and `S.KK w b b' = 𝒯[K_b K_{b'}]` are traces over the Fock space of all modes. -/
theorem finite_gaussian_domination {Bl Bd A K P : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd]
    [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K] [Nonempty P] (S : Sys Bl Bd A K) (M : P → Mir S)
    (hcov : ∀ b, ∃ p, (M p).R.side b = 0) (w : K → K → ℝ) (hw : ∀ k l, w k l = - w l k) (h : Bd → ℝ) :
    0 ≤ S.Z ∧ ∑ b, ∑ b', h b * h b' * S.KK w b b' ≤ (1 / 2 : ℝ) * S.wn w * (∑ b, h b ^ 2) * S.Z := by
  obtain ⟨p0⟩ := ‹Nonempty P›
  constructor
  · rw [(M p0).Z_eq]; exact ip_self_nonneg _ (M p0).hm.m_nonneg _
  · have hG : ∀ b b', S.KK w b b' = S.KK w b' b := by
      intro b b'
      unfold Sys.KK
      rw [(M p0).XX_symm w (S.p b) (S.p b'), (M p0).XX_symm w (S.p b) (S.q b'), (M p0).XX_symm w (S.q b) (S.p b'),
        (M p0).XX_symm w (S.q b) (S.q b')]; ring
    have h1 := gaussian_domination_const one_pos hG (d := fun p => (M p).dval w) (fun p => (M p).toForm w hw)
      (fun p b hb => by unfold Mir.dval; exact dite_eq_right hb) hcov h
    refine h1.trans (le_of_eq ?_)
    rw [← sum_mul]; ring

end GD
