import GDLimit
import GDElectron

/-!
# words of two odd operators in a half, and the constant subtraction

* `amp_string`, `Tr2_string`: strings of parities.
* `T2H_tt`, `T2H_tf`, `T2H_ft`, `T2H_ff`: the dictionary (Lemma 4.5 (i)) for one word on each side.
* `A2_comm`: words of anticommuting letters commute inside the time ordering.
* `letter_sum'`: a crossing word is minus the pair annihilation operator (Lemma 4.5 (ii)).
* `gaussian_domination_const`: the maximum argument when only the constant `c` is subtracted.
-/

open Finset Matrix
open scoped Kronecker

noncomputable section

namespace GD

/-! ## Only the constant is subtracted -/

/-- **Constant subtraction.**  The operators `D_b` may depend on the pair of planes and are only needed on the
bonds that cross it. -/
theorem gaussian_domination_const {B P : Type*} [Fintype B] [DecidableEq B] {Z : ℝ} (hZ : 0 < Z)
    {G : B → B → ℝ} {c : B → ℝ} {d : P → B → ℝ} (hG : ∀ b b', G b b' = G b' b)
    (M : ∀ p, MirrorForm B Z G c (d p)) (hd : ∀ p b, (M p).R.side b ≠ 0 → d p b = 0)
    (hcov : ∀ b, ∃ p, (M p).R.side b = 0) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * c b := by
  have rel : ∀ p (g : B → ℝ), qf G c 0 g = qf G c (d p) g - ∑ b, g b ^ 2 * d p b := by
    intro p g
    unfold qf
    simp only [Pi.zero_apply, sub_zero, mul_sub, sum_sub_distrib]; ring
  have hle : ∀ p (g : B → ℝ), qf G c 0 g ≤ qf G c (d p) g := by
    intro p g
    rw [rel p g]
    have : 0 ≤ ∑ b, g b ^ 2 * d p b := sum_nonneg fun b _ => by
      by_cases hb : (M p).R.side b = 0
      · exact mul_nonneg (sq_nonneg _) ((M p).d_nonneg b hb)
      · rw [hd p b hb, mul_zero]
    linarith
  have h1 : qf G c 0 h ≤ 0 := by
    refine max_argument_of_continuous (qf G c 0) ?_ ?_ (fun p => (M p).R.cross) (fun p => (M p).R.hl)
      (fun p => (M p).R.hr) (fun p => (M p).R.norm_identity) ?_
      (fun b => (hcov b).imp fun p hp => by simp [Reflection.cross, hp]) h
    · unfold qf gf; fun_prop
    · intro t h
      unfold qf gf
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
      congr 1
      · exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
      · exact sum_congr rfl fun b _ => by ring
    · intro p g
      have e1 : qf G c (d p) ((M p).R.hl g) = qf G c 0 ((M p).R.hl g) := by
        rw [rel p, sum_eq_zero, sub_zero]
        intro b _
        by_cases hb : (M p).R.side b = 0
        · simp [Reflection.hl, hb]
        · rw [hd p b hb, mul_zero]
      have e2 : qf G c (d p) ((M p).R.hr g) = qf G c 0 ((M p).R.hr g) := by
        rw [rel p, sum_eq_zero, sub_zero]
        intro b _
        by_cases hb : (M p).R.side b = 0
        · simp [Reflection.hr, hb]
        · rw [hd p b hb, mul_zero]
      have := (M p).reflection_ineq hZ hG g
      rw [e1, e2] at this
      exact (hle p g).trans this
  unfold qf gf at h1
  simp only [Pi.zero_apply, sub_zero] at h1
  linarith

/-! ## Strings `P ⊗ P` -/

section Strings
variable {Λ : Type} {n : Type*} [Fintype Λ] [LinearOrder Λ] [Fintype n] [DecidableEq n]
variable {C E F : Λ → Matrix n n ℝ} {P : Matrix n n ℝ} {ε δ : Λ → ℝ}

omit [Fintype Λ] in
theorem single_string' (hP : P * P = 1) {c : Λ → Matrix n n ℝ} {σ : Λ → ℝ}
    (hc : ∀ x, P * c x = σ x • (c x * P)) (hE : ∀ x, P * E x = ε x • (E x * P)) {v : Λ} (l : List Λ)
    (hl : l.Pairwise (· < ·)) (hvl : v ∈ l) :
    P * (l.map fun x => E x * (if x = v then P else 1) * c x).prod
      = (l.map fun x => if x < v then ε x * σ x else if x = v then ε x else 1).prod
        • (l.map fun x => E x * c x).prod := by
  induction l with
  | nil => simp at hvl
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hav : a = v
    · subst hav
      have t1 : (l.map fun x => E x * (if x = a then P else 1) * c x) = l.map fun x => E x * c x := by
        refine List.map_congr_left fun x hx => ?_
        simp [(ha x hx).ne']
      have t2 : (l.map fun x => if x < a then ε x * σ x else if x = a then ε x else 1).prod = 1 := by
        refine List.prod_eq_one fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        simp [(ha x hx).ne', (ha x hx).not_gt]
      simp only [List.map_cons, List.prod_cons, t1, t2, lt_irrefl, ite_true, ite_false, mul_one]
      generalize (l.map fun x => E x * c x).prod = T
      calc P * (E a * P * c a * T) = (P * E a) * (P * (c a * T)) := by simp only [mul_assoc]
        _ = ε a • (E a * ((P * P) * (c a * T))) := by rw [hE]; simp only [smul_mul_assoc, mul_assoc]
        _ = ε a • (E a * c a * T) := by rw [hP, one_mul, mul_assoc]
    · have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
      have hlt : a < v := ha v hvl'
      simp only [List.map_cons, List.prod_cons, hav, hlt, ite_true, ite_false, mul_one]
      have ih' := ih hl' hvl'
      generalize (l.map fun x => E x * (if x = v then P else 1) * c x).prod = T at *
      calc P * (E a * c a * T) = (P * E a) * (c a * T) := by simp only [mul_assoc]
        _ = ε a • (E a * ((P * c a) * T)) := by rw [hE]; simp only [smul_mul_assoc, mul_assoc]
        _ = (ε a * σ a) • (E a * c a * (P * T)) := by
            rw [hc]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = _ := by rw [ih', mul_smul_comm, smul_smul]

omit [Fintype Λ] in
theorem pair_string' (hP : P * P = 1) {c : Λ → Matrix n n ℝ} {σ : Λ → ℝ}
    (hc : ∀ x, P * c x = σ x • (c x * P)) (hE : ∀ x, P * E x = ε x • (E x * P)) {u v : Λ} (huv : u < v)
    (l : List Λ) (hl : l.Pairwise (· < ·)) (hul : u ∈ l) (hvl : v ∈ l) :
    (l.map fun x => E x * pP P u v x * c x).prod
      = (l.map fun x => (if u < x ∧ x ≤ v then ε x else 1) * (if u ≤ x ∧ x < v then σ x else 1)).prod
        • (l.map fun x => E x * c x).prod := by
  induction l with
  | nil => simp at hul
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hau : a = u
    · subst hau
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left huv.ne'
      have t1 : (l.map fun x => E x * pP P a v x * c x)
          = l.map fun x => E x * (if x = v then P else 1) * c x := by
        refine List.map_congr_left fun x hx => ?_
        simp [pP, (ha x hx).ne']
      have t3 : (l.map fun x => (if a < x ∧ x ≤ v then ε x else 1) * (if a ≤ x ∧ x < v then σ x else 1))
          = l.map fun x => (if x < v then ε x * σ x else if x = v then ε x else 1) := by
        refine List.map_congr_left fun x hx => ?_
        have h1 := ha x hx
        rcases lt_trichotomy x v with h2 | rfl | h2
        · simp [h1, h1.le, h2, h2.le]
        · simp [h1]
        · simp [h2.not_gt, h2.not_ge, h2.ne']
      have key := single_string' hP hc hE l hl' hvl'
      have c3 : pP P a v a = P := by simp [pP]
      simp only [List.map_cons, List.prod_cons, t1, t3, c3, lt_irrefl, false_and, ite_false, le_refl,
        huv, and_self, ite_true, one_mul]
      generalize (l.map fun x => E x * (if x = v then P else 1) * c x).prod = T at *
      calc E a * P * c a * T = E a * ((P * c a) * T) := by simp only [mul_assoc]
        _ = σ a • (E a * c a * (P * T)) := by rw [hc]; simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
        _ = _ := by rw [key, mul_smul_comm, smul_smul]
    · have hul' : u ∈ l := (List.mem_cons.1 hul).resolve_left (fun h => hau h.symm)
      have hlt : a < u := ha u hul'
      have hav : a ≠ v := (hlt.trans huv).ne
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
      have c2 : pP P u v a = 1 := by simp [pP, hau, hav]
      simp only [List.map_cons, List.prod_cons, c2, hlt.not_gt, hlt.not_ge, false_and, ite_false, mul_one,
        one_mul]
      rw [ih hl' hul' hvl', mul_smul_comm]

/-- Product of the parities over `u ≤ x < v`. -/
def es' (δ : Λ → ℝ) (u v : Λ) : ℝ := ∏ x ∈ univ.filter (fun x => u ≤ x ∧ x < v), δ x

/-- `±1` for letters in and out of the list. -/
def sl (ξ : Finset Λ) (x : Λ) : ℝ := if x ∈ ξ then -1 else 1

omit [Fintype Λ] in
theorem choose_parity (hC : ∀ x, P * C x = - (C x * P)) (ξ : Finset Λ) (x : Λ) :
    P * choose C ξ x = sl ξ x • (choose C ξ x * P) := by
  unfold choose sl; split_ifs
  · rw [hC]; simp
  · simp

/-- A string `P … P` between the slices `u` and `v` changes an amplitude by a sign. -/
theorem amp_string (hP : P * P = 1) (hC : ∀ x, P * C x = - (C x * P))
    (hE : ∀ x, P * E x = ε x • (E x * P)) (hF : ∀ x, P * F x = δ x • (F x * P)) {u v : Λ} (huv : u < v)
    (ξ : Finset Λ) : amp (fun x => E x * pP P u v x * F x) C ξ
      = es ε u v * es' δ u v * es' (sl ξ) u v * amp (fun x => E x * F x) C ξ := by
  have hc : ∀ x, P * (F x * choose C ξ x) = (δ x * sl ξ x) • (F x * choose C ξ x * P) := by
    intro x
    rw [← mul_assoc, hF, smul_mul_assoc, mul_assoc, choose_parity hC, mul_smul_comm, smul_smul, mul_assoc]
  have key := pair_string' hP hc hE huv (letters Λ) letters_pairwise (mem_letters u) (mem_letters v)
  unfold amp
  simp only [mul_assoc] at key ⊢
  rw [key, trace_smul, letters_prod, prod_mul_distrib, ← prod_filter, ← prod_filter, prod_mul_distrib,
    smul_eq_mul]
  simp only [es, es', mul_assoc]

/-- The string `P ⊗ P` between two slices is a sign. -/
theorem Tr2_string (hP : P * P = 1) (hC : ∀ x, P * C x = - (C x * P))
    {E' F' : Λ → Matrix n n ℝ} {ε' δ' : Λ → ℝ}
    (hE : ∀ x, P * E x = ε x • (E x * P)) (hF : ∀ x, P * F x = δ x • (F x * P))
    (hE' : ∀ x, P * E' x = ε' x • (E' x * P)) (hF' : ∀ x, P * F' x = δ' x • (F' x * P)) (m : Λ → ℝ)
    {u v : Λ} (huv : u < v) :
    Tr2 m C (fun x => E x * pP P u v x * F x) (fun x => E' x * pP P u v x * F' x)
      = (es ε u v * es' δ u v) * (es ε' u v * es' δ' u v)
        * Tr2 m C (fun x => E x * F x) (fun x => E' x * F' x) := by
  rw [trace_identity, trace_identity]
  unfold ip
  rw [mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [amp_string hP hC hE hF huv ξ, amp_string hP hC hE' hF' huv ξ]
  have h1 : es' (sl ξ) u v * es' (sl ξ) u v = 1 := by
    unfold es'; rw [← prod_mul_distrib]
    exact prod_eq_one fun x _ => by unfold sl; split_ifs <;> norm_num
  linear_combination (wt m ξ * (es ε u v * es' δ u v) * (es ε' u v * es' δ' u v)
    * amp (fun x => E x * F x) C ξ * amp (fun x => E' x * F' x) C ξ) * h1

theorem es'_one (u v : Λ) : es' (fun _ => 1) u v = 1 := by simp [es']

theorem es_const_one (u v : Λ) : es (fun _ => 1) u v = 1 := by simp [es]

/-- `-1` if `a ≤ b`, else `1`. -/
def le1 (a b : Λ) : ℝ := if a ≤ b then -1 else 1

omit [Fintype Λ] in
theorem le1_sq (a b : Λ) : le1 a b * le1 a b = 1 := by unfold le1; split_ifs <;> norm_num

omit [Fintype Λ] in
theorem pairParity_split {u v : Λ} (h : u < v) (x : Λ) :
    Electrons.pairParity u v x = (if x = u then -1 else 1) * (if x = v then -1 else 1) := by
  unfold Electrons.pairParity
  by_cases h2 : x = u
  · simp [h2, h.ne]
  · simp [h2]

theorem es_pair {u v : Λ} (h : u < v) {u' v' : Λ} (h' : u' < v') :
    es (Electrons.pairParity u v) u' v' = le1 u u' * le1 u v' * (le1 v u' * le1 v v') := by
  have h2 : ∀ z : Λ, ∏ x ∈ univ.filter (fun x => u' < x ∧ x ≤ v'), (if x = z then (-1 : ℝ) else 1)
      = le1 z u' * le1 z v' := by
    intro z
    rw [prod_ite_eq']
    simp only [mem_filter, mem_univ, true_and, le1]
    by_cases h3 : z ≤ u'
    · simp [h3, h3.trans h'.le, h3.not_gt]
    · simp [h3, not_le.1 h3]
  unfold es
  simp only [pairParity_split h, prod_mul_distrib, h2]

theorem es'_pair {u v : Λ} (h : u < v) {u' v' : Λ} (h' : u' < v') :
    es' (Electrons.pairParity u' v') u v = es (Electrons.pairParity u v) u' v' := by
  rw [es_pair h h']
  have h2 : ∀ z : Λ, ∏ x ∈ univ.filter (fun x => u ≤ x ∧ x < v), (if x = z then (-1 : ℝ) else 1)
      = le1 u z * le1 v z := by
    intro z
    rw [prod_ite_eq']
    simp only [mem_filter, mem_univ, true_and, le1]
    by_cases h3 : v ≤ z
    · simp [h3, h.le.trans h3, h3.not_gt]
    · simp [h3, not_le.1 h3]
  unfold es'
  simp only [pairParity_split h', prod_mul_distrib, h2]; ring

theorem es_self {u v : Λ} (h : u < v) : es (Electrons.pairParity u v) u v = -1 := by
  rw [es_pair h h]; simp [le1, h.le, h.not_ge]

theorem es_mul (f g : Λ → ℝ) (u v : Λ) : es (fun x => f x * g x) u v = es f u v * es g u v := prod_mul_distrib

theorem es_pair_sq (a b u v : Λ) :
    es (Electrons.pairParity a b) u v * es (Electrons.pairParity a b) u v = 1 := by
  unfold es; rw [← prod_mul_distrib]
  exact prod_eq_one fun x _ => by unfold Electrons.pairParity; split_ifs <;> norm_num

/-- `-1` if equal, else `1`. -/
def eq1 (a b : Λ) : ℝ := if a = b then -1 else 1

omit [Fintype Λ] in
theorem le1_swap (a b : Λ) : le1 a b * le1 b a = - eq1 a b := by
  unfold le1 eq1
  rcases lt_trichotomy a b with h | rfl | h
  · simp [h.le, h.not_ge, h.ne]
  · simp
  · simp [h.le, h.not_ge, h.ne']

/-- Exchange of two words: the two time-ordering signs differ by the sign of the common slices. -/
theorem es_swap {u v : Λ} (h : u < v) {u' v' : Λ} (h' : u' < v') :
    es (Electrons.pairParity u v) u' v' * es (Electrons.pairParity u' v') u v
      = eq1 u u' * eq1 u v' * (eq1 v u' * eq1 v v') := by
  rw [es_pair h h', es_pair h' h]
  have h1 := le1_swap u u'
  have h2 := le1_swap u v'
  have h3 := le1_swap v u'
  have h4 := le1_swap v v'
  calc _ = (le1 u u' * le1 u' u) * (le1 u v' * le1 v' u) * ((le1 v u' * le1 u' v) * (le1 v v' * le1 v' v)) := by ring
    _ = _ := by rw [h1, h2, h3, h4]; ring

/-- Moving an even step: an operator that commutes with the letters in between may be inserted at a later slice. -/
theorem move_insertion {M c : Λ → Matrix n n ℝ} {X : Matrix n n ℝ} {u v : Λ} (huv : u < v)
    (hM : ∀ x, u < x → x ≤ v → M x = 1) (hc : ∀ x, u ≤ x → x < v → X * c x = c x * X) (l : List Λ)
    (hl : l.Pairwise (· < ·)) (hul : u ∈ l) (hvl : v ∈ l) :
    (l.map fun x => M x * (if x = u then X else 1) * c x).prod
      = (l.map fun x => M x * (if x = v then X else 1) * c x).prod := by
  have sub : ∀ l : List Λ, l.Pairwise (· < ·) → v ∈ l → (∀ x ∈ l, u < x) →
      X * (l.map fun x => M x * c x).prod = (l.map fun x => M x * (if x = v then X else 1) * c x).prod := by
    intro l
    induction l with
    | nil => intro _ h _; simp at h
    | cons a l ih =>
      intro hl hvl hgt
      obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
      by_cases hav : a = v
      · subst hav
        have t1 : (l.map fun x => M x * (if x = a then X else 1) * c x) = l.map fun x => M x * c x := by
          refine List.map_congr_left fun x hx => ?_
          simp [(ha x hx).ne']
        simp only [List.map_cons, List.prod_cons, t1, ite_true, hM a huv le_rfl, one_mul]
        simp only [mul_assoc]
      · have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
        have hlt : a < v := ha v hvl'
        have hua : u < a := hgt a (by simp)
        have h1 := ih hl' hvl' (fun x hx => hgt x (by simp [hx]))
        simp only [List.map_cons, List.prod_cons, hav, ite_false, hM a hua hlt.le, one_mul]
        rw [← h1, ← mul_assoc, hc a hua.le hlt, mul_assoc]
  induction l with
  | nil => simp at hul
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hau : a = u
    · subst hau
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left huv.ne'
      have t1 : (l.map fun x => M x * (if x = a then X else 1) * c x) = l.map fun x => M x * c x := by
        refine List.map_congr_left fun x hx => ?_
        simp [(ha x hx).ne']
      simp only [List.map_cons, List.prod_cons, t1, ite_true, huv.ne, ite_false, mul_one]
      rw [← sub l hl' hvl' ha, mul_assoc (M a), hc a le_rfl huv]; simp only [mul_assoc]
    · have hul' : u ∈ l := (List.mem_cons.1 hul).resolve_left (fun h => hau h.symm)
      have hav : a ≠ v := ((ha u hul').trans huv).ne
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
      simp only [List.map_cons, List.prod_cons, hau, hav, ite_false]
      rw [ih hl' hul' hvl']

end Strings

/-! ## Words in a half -/

section Words
variable {Λ n : Type} [Fintype Λ] [LinearOrder Λ] [Fintype n] [DecidableEq n]

/-- A word: the odd operator `o₁` at the slice `u` and the odd operator `o₂` at the slice `v`, `u < v`. -/
structure Wd (H : Half Λ n) where
  u : Λ
  v : Λ
  h : u < v
  o₁ : Matrix n n ℝ
  o₂ : Matrix n n ℝ
  h₁ : H.P * o₁ = - (o₁ * H.P)
  h₂ : H.P * o₂ = - (o₂ * H.P)

variable {H : Half Λ n}

/-- The matrices of a word, slice by slice. -/
def Wd.mat (W : Wd H) (x : Λ) : Matrix n n ℝ := if x = W.u then W.o₁ else if x = W.v then W.o₂ else 1

/-- Parity of a word, slice by slice. -/
def Wd.par (W : Wd H) : Λ → ℝ := Electrons.pairParity W.u W.v

theorem Wd.mat_parity (W : Wd H) (x : Λ) : H.P * W.mat x = W.par x • (W.mat x * H.P) := by
  unfold Wd.mat Wd.par Electrons.pairParity
  by_cases h1 : x = W.u
  · simp [h1, W.h₁]
  · by_cases h2 : x = W.v
    · simp [h2, W.h.ne', W.h₂]
    · simp [h1, h2]

variable (H) in
/-- Half amplitude without insertion. -/
def A0 : Fock Λ := amp H.E H.C
/-- Half amplitude with one word. -/
def A1 (W : Wd H) : Fock Λ := amp (fun x => H.E x * W.mat x) H.C
/-- Half amplitude with two words, time ordered. -/
def A2 (W W' : Wd H) : Fock Λ := es W.par W'.u W'.v • amp (fun x => H.E x * (W.mat x * W'.mat x)) H.C

/-- First tensor factor of a word on the left (`r = true`) or of the mirror image on the right (`r = false`). -/
def iL (r : Bool) (W : Wd H) (x : Λ) : Matrix n n ℝ := if r then W.mat x else pP H.P W.u W.v x
/-- Second tensor factor. -/
def iR (r : Bool) (W : Wd H) (x : Λ) : Matrix n n ℝ := if r then 1 else W.mat x * pP H.P W.u W.v x

/-- The sign of the mirror image of a word (`ε_{rB} = - ε_B`). -/
def sr (r : Bool) : ℝ := if r then 1 else -1

/-- Time-ordered trace with two words. -/
def T2H (r r' : Bool) (W W' : Wd H) : ℝ :=
  sr r * sr r' * es W.par W'.u W'.v * Tr2 H.m H.C (fun x => H.E x * (iL r W x * iL r' W' x))
    (fun x => H.E x * (iR r W x * iR r' W' x))

theorem Half.PE' (H : Half Λ n) (x : Λ) : H.P * H.E x = (1 : ℝ) • (H.E x * H.P) := by
  rw [one_smul]; exact H.PE x

theorem par_mul' {P : Matrix n n ℝ} {E F : Λ → Matrix n n ℝ} {ε δ : Λ → ℝ}
    (hE : ∀ x, P * E x = ε x • (E x * P)) (hF : ∀ x, P * F x = δ x • (F x * P)) (x : Λ) :
    P * (E x * F x) = (ε x * δ x) • (E x * F x * P) := by
  rw [← mul_assoc, hE, smul_mul_assoc, mul_assoc, hF, mul_smul_comm, smul_smul, mul_assoc]

theorem par_pP' (P : Matrix n n ℝ) (u v x : Λ) : P * pP P u v x = (1 : ℝ) • (pP P u v x * P) := by
  unfold pP; split_ifs <;> simp

theorem par_one' (P : Matrix n n ℝ) (_ : Λ) : P * 1 = (1 : ℝ) • (1 * P) := by simp

theorem T2H_tt (W W' : Wd H) : T2H true true W W' = ip H.m (A2 W W') (A0 H) := by
  unfold T2H
  rw [trace_identity, A2, ip_comm H.m (_ • _), ip_smul_right, ip_comm]
  simp [iL, iR, sr, A0]

theorem T2H_tf (W W' : Wd H) : T2H true false W W' = ip H.m (A1 W) (A1 W') := by
  unfold T2H
  have key := Tr2_string (P := H.P) (C := H.C) (F := fun _ => 1) (F' := fun _ => 1) H.P_sq H.PC
    (par_mul' H.PE' W.mat_parity) (par_one' H.P) (par_mul' H.PE' W'.mat_parity) (par_one' H.P) H.m W'.h
  simp only [iL, iR, ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul, mul_assoc] at key ⊢
  rw [key, trace_identity]
  have e1 : es W'.par W'.u W'.v = -1 := es_self W'.h
  have e2 : es W.par W'.u W'.v * es W.par W'.u W'.v = 1 := es_pair_sq _ _ _ _
  simp only [e1, es'_one, sr, A1, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (ip H.m (amp (fun x => H.E x * W.mat x) H.C)
    (amp (fun x => H.E x * W'.mat x) H.C)) * e2

theorem T2H_ft (W W' : Wd H) : T2H false true W W' = ip H.m (A1 W') (A1 W) := by
  unfold T2H
  have key := Tr2_string (P := H.P) (C := H.C) (F := W'.mat) (F' := fun _ => 1) H.P_sq H.PC
    H.PE' W'.mat_parity (par_mul' H.PE' W.mat_parity) (par_one' H.P) H.m W.h
  simp only [iL, iR, ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul, mul_assoc] at key ⊢
  rw [key, trace_identity]
  have e1 : es W.par W.u W.v = -1 := es_self W.h
  have e2 : es W.par W'.u W'.v * es W.par W'.u W'.v = 1 := es_pair_sq _ _ _ _
  have e3 : es' W'.par W.u W.v = es W.par W'.u W'.v := es'_pair W.h W'.h
  simp only [e1, e3, es'_one, es_const_one, sr, A1, ite_true, Bool.false_eq_true, ite_false]
  linear_combination (ip H.m (amp (fun x => H.E x * W'.mat x) H.C)
    (amp (fun x => H.E x * W.mat x) H.C)) * e2

theorem T2H_ff (W W' : Wd H) : T2H false false W W' = ip H.m (A0 H) (A2 W W') := by
  unfold T2H
  have k1 := Tr2_string (P := H.P) (C := H.C) (F := fun _ => 1) (F' := fun _ => 1) H.P_sq H.PC
    (par_mul' H.PE' (par_pP' H.P W.u W.v)) (par_one' H.P)
    (par_mul' (par_mul' (par_mul' H.PE' W.mat_parity) (par_pP' H.P W.u W.v)) W'.mat_parity) (par_one' H.P)
    H.m W'.h
  have k2 := Tr2_string (P := H.P) (C := H.C) (F := fun _ => 1) (F' := W'.mat) H.P_sq H.PC
    H.PE' (par_one' H.P) (par_mul' H.PE' W.mat_parity) W'.mat_parity H.m W.h
  simp only [iL, iR, ite_true, Bool.false_eq_true, ite_false, mul_one, one_mul, mul_assoc] at k1 k2 ⊢
  rw [k1, k2, trace_identity]
  have e1 : es W.par W.u W.v = -1 := es_self W.h
  have e1' : es W'.par W'.u W'.v = -1 := es_self W'.h
  have e2 : es W.par W'.u W'.v * es W.par W'.u W'.v = 1 := es_pair_sq _ _ _ _
  have e3 : es' W'.par W.u W.v = es W.par W'.u W'.v := es'_pair W.h W'.h
  have e4 : es (fun x => W.par x * W'.par x) W'.u W'.v = es W.par W'.u W'.v * es W'.par W'.u W'.v :=
    es_mul _ _ _ _
  simp only [e1, e1', e3, e4, es'_one, es_const_one, sr, A0, A2, ite_true, Bool.false_eq_true, ite_false,
    ip_smul_right]
  linear_combination (es W.par W'.u W'.v * ip H.m (amp H.E H.C)
    (amp (fun x => H.E x * (W.mat x * W'.mat x)) H.C)) * e2

/-- Words whose letters anticommute at common slices commute inside the time ordering. -/
theorem A2_comm (W W' : Wd H)
    (hac : ∀ x, (x = W.u ∨ x = W.v) → (x = W'.u ∨ x = W'.v) → W.mat x * W'.mat x = - (W'.mat x * W.mat x)) :
    A2 W W' = A2 W' W := by
  let θ : Λ → ℝ := fun x => (if x = W.u then eq1 W.u W'.u * eq1 W.u W'.v else 1)
    * (if x = W.v then eq1 W.v W'.u * eq1 W.v W'.v else 1)
  have hne := W.h.ne
  have hne' := W'.h.ne
  have h1 : ∀ x, W.mat x * W'.mat x = θ x • (W'.mat x * W.mat x) := by
    intro x
    by_cases a1 : x = W.u
    · have a2 : x ≠ W.v := by rw [a1]; exact hne
      by_cases b1 : x = W'.u
      · have b2 : x ≠ W'.v := by rw [b1]; exact hne'
        have : θ x = -1 := by
          simp only [θ, eq1, a2, ite_false, mul_one]
          rw [ite_eq_left a1, ← a1, ite_eq_left b1, ite_eq_right b2]; norm_num
        rw [this, hac x (Or.inl a1) (Or.inl b1)]; simp
      · by_cases b2 : x = W'.v
        · have : θ x = -1 := by
            simp only [θ, eq1, a2, ite_false, mul_one]
            rw [ite_eq_left a1, ← a1, ite_eq_right b1, ite_eq_left b2]; norm_num
          rw [this, hac x (Or.inl a1) (Or.inr b2)]; simp
        · have : θ x = 1 := by
            simp only [θ, eq1, a2, ite_false, mul_one]
            rw [ite_eq_left a1, ← a1, ite_eq_right b1, ite_eq_right b2]; norm_num
          rw [this]; simp [Wd.mat, b1, b2]
    · by_cases a2 : x = W.v
      · by_cases b1 : x = W'.u
        · have b2 : x ≠ W'.v := by rw [b1]; exact hne'
          have : θ x = -1 := by
            simp only [θ, eq1, a1, ite_false, one_mul]
            rw [ite_eq_left a2, ← a2, ite_eq_left b1, ite_eq_right b2]; norm_num
          rw [this, hac x (Or.inr a2) (Or.inl b1)]; simp
        · by_cases b2 : x = W'.v
          · have : θ x = -1 := by
              simp only [θ, eq1, a1, ite_false, one_mul]
              rw [ite_eq_left a2, ← a2, ite_eq_right b1, ite_eq_left b2]; norm_num
            rw [this, hac x (Or.inr a2) (Or.inr b2)]; simp
          · have : θ x = 1 := by
              simp only [θ, eq1, a1, ite_false, one_mul]
              rw [ite_eq_left a2, ← a2, ite_eq_right b1, ite_eq_right b2]; norm_num
            rw [this]; simp [Wd.mat, b1, b2]
      · have : θ x = 1 := by simp [θ, a1, a2]
        rw [this]; simp [Wd.mat, a1, a2]
  have h2 : ∏ x, θ x = eq1 W.u W'.u * eq1 W.u W'.v * (eq1 W.v W'.u * eq1 W.v W'.v) := by
    simp only [θ, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  have h3 : ∀ ξ, amp (fun x => H.E x * (W.mat x * W'.mat x)) H.C ξ
      = (∏ x, θ x) * amp (fun x => H.E x * (W'.mat x * W.mat x)) H.C ξ := by
    intro ξ
    have pull : ∀ (l : List Λ) (N : Λ → Matrix n n ℝ), (l.map fun x => θ x • N x).prod
        = (l.map θ).prod • (l.map N).prod := by
      intro l N
      induction l with
      | nil => simp
      | cons a l ih => simp only [List.map_cons, List.prod_cons, ih, smul_mul_smul_comm]
    unfold amp
    have : (fun x => H.E x * (W.mat x * W'.mat x) * choose H.C ξ x)
        = fun x => θ x • (H.E x * (W'.mat x * W.mat x) * choose H.C ξ x) := by
      funext x; rw [h1]; simp only [mul_smul_comm, smul_mul_assoc]
    rw [this, pull, trace_smul, letters_prod, smul_eq_mul]
  have h4 : es W.par W'.u W'.v * es W'.par W.u W.v = ∏ x, θ x := by rw [h2]; exact es_swap W.h W'.h
  have h5 : es W.par W'.u W'.v * es W.par W'.u W'.v = 1 := es_pair_sq _ _ _ _
  have h6 : (∏ x, θ x) = es W.par W'.u W'.v * es W'.par W.u W.v := h4.symm
  funext ξ
  simp only [A2, Pi.smul_apply, smul_eq_mul]
  rw [h3 ξ, h6]
  linear_combination (es W'.par W.u W.v * amp (fun x => H.E x * (W'.mat x * W.mat x)) H.C ξ) * h5

/-- Coefficient of the pair of letters `u < v`. -/
def cfH (H : Half Λ n) (w : Λ → Λ → ℝ) (u v : Λ) : ℝ := if u < v then H.m u * H.m v * w u v else 0

/-- Lemma 4.5 (ii): a crossing word inserted in the presence of `J` gives minus the pair annihilation operator. -/
theorem letter_sum' (J : Λ → Matrix n n ℝ) (ε : Λ → ℝ) (hε : ∀ x, ε x * ε x = 1)
    (hJ : ∀ x, H.P * J x = ε x • (J x * H.P)) (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) :
    ∑ u, ∑ v, cfH H w u v • (es ε u v • amp (fun x => H.E x * (J x * pw H.C H.P u v x)) H.C)
      = - Am H.m w (amp (fun x => H.E x * J x) H.C) := by
  let I : Ins H := ⟨Unit, fun _ => 1, fun _ => J, fun _ => ε, fun _ => hε, fun _ => hJ⟩
  have h1 := I.vec_mulWord w hw
  have h2 : I.vec = amp (fun x => H.E x * J x) H.C := by
    show (∑ k : Unit, (1 : ℝ) • amp (fun x => H.E x * J x) H.C) = _
    simp
  have h3 : (I.mulWord w).vec = ∑ u, ∑ v, (if u < v then 1 * (H.m u * H.m v * w u v) * es ε u v else 0) •
      amp (fun x => H.E x * (J x * pw H.C H.P u v x)) H.C := by
    show (∑ k : Unit × Λ × Λ, _) = _
    simp only [Fintype.sum_prod_type, univ_unique, sum_singleton]
    rfl
  rw [h2, h3] at h1
  rw [← h1]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  unfold cfH; split_ifs
  · rw [smul_smul, one_mul]
  · simp

end Words

end GD
