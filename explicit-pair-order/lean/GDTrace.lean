import GDTheorem

/-!
# the discrete-time trace identity and Gaussian domination for traces of real matrices

A time slice is attached to every letter `x`: the total factor of the slice is
`(E x ⊗ E' x) (1 + m x C x ⊗ C x)`, where `E x` is the evolution of a half (with insertions) in that slice.
-/

open Finset Matrix
open scoped Kronecker

noncomputable section

namespace GD

/-- Expansion of an ordered product of sums over the subsets of the list. -/
theorem list_prod_add {ι R : Type*} [DecidableEq ι] [Semiring R] (X Y : ι → R) (l : List ι)
    (hl : l.Nodup) : (l.map fun x => X x + Y x).prod
      = ∑ ξ ∈ l.toFinset.powerset, (l.map fun x => if x ∈ ξ then Y x else X x).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.nodup_cons.1 hl
    have ha' : a ∉ l.toFinset := by simpa using ha
    rw [List.map_cons, List.prod_cons, ih hl', List.toFinset_cons, sum_powerset_insert ha', add_mul,
      mul_sum, mul_sum]
    congr 1
    · refine sum_congr rfl fun ξ hξ => ?_
      have : a ∉ ξ := fun h => ha' (mem_powerset.1 hξ h)
      simp [this]
    · refine sum_congr rfl fun ξ hξ => ?_
      have e : (l.map fun x => if x ∈ insert a ξ then Y x else X x)
          = l.map fun x => if x ∈ ξ then Y x else X x := by
        refine List.map_congr_left fun x hx => ?_
        have : x ≠ a := fun h => ha (h ▸ hx)
        simp [this]
      rw [List.map_cons, List.prod_cons, e]; simp

section Trace
variable {Λ n : Type*} [Fintype Λ] [LinearOrder Λ] [Fintype n] [DecidableEq n]

/-- All letters in the order of the operator product. -/
def letters (Λ : Type*) [Fintype Λ] [LinearOrder Λ] : List Λ := (univ : Finset Λ).sort (· ≤ ·)

theorem letters_nodup : (letters Λ).Nodup := sort_nodup _ _
theorem letters_pairwise : (letters Λ).Pairwise (· < ·) :=
  (Finset.sortedLT_sort (univ : Finset Λ)).pairwise
theorem mem_letters (x : Λ) : x ∈ letters Λ := (mem_sort _).2 (mem_univ x)
theorem letters_toFinset : (letters Λ).toFinset = univ := sort_toFinset _ _
theorem letters_prod (f : Λ → ℝ) : ((letters Λ).map f).prod = ∏ x, f x := by
  rw [← List.prod_toFinset f letters_nodup, letters_toFinset]

/-- `C x` if the letter `x` is in the list, `1` otherwise. -/
def choose (C : Λ → Matrix n n ℝ) (ξ : Finset Λ) (x : Λ) : Matrix n n ℝ := if x ∈ ξ then C x else 1

/-- The amplitude of a half: `a(ξ) = Tr T[∏ E_x C_x^{[x ∈ ξ]}]`. -/
def amp (E C : Λ → Matrix n n ℝ) : Fock Λ :=
  fun ξ => trace ((letters Λ).map fun x => E x * choose C ξ x).prod

/-- The trace of the time-ordered product of two halves `E`, `E'` coupled by `∑ m_x C_x ⊗ C_x`. -/
def Tr2 (m : Λ → ℝ) (C E E' : Λ → Matrix n n ℝ) : ℝ :=
  trace ((letters Λ).map fun x => (E x ⊗ₖ E' x) * (1 + m x • (C x ⊗ₖ C x))).prod

omit [Fintype Λ] in
theorem kron_list (m : Λ → ℝ) (C E E' : Λ → Matrix n n ℝ) (ξ : Finset Λ) (l : List Λ) :
    (l.map fun x => if x ∈ ξ then m x • ((E x * C x) ⊗ₖ (E' x * C x)) else E x ⊗ₖ E' x).prod
      = (l.map fun x => if x ∈ ξ then m x else 1).prod •
        ((l.map fun x => E x * choose C ξ x).prod ⊗ₖ (l.map fun x => E' x * choose C ξ x).prod) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [ih]
    by_cases h : a ∈ ξ
    · simp only [h, ite_true, choose]
      rw [smul_mul_smul_comm, ← mul_kronecker_mul]
    · simp only [h, ite_false, choose, mul_one, one_mul, mul_smul_comm]
      rw [← mul_kronecker_mul]

/-- **Trace identity.**  The trace of the time-ordered product of two mirror halves is the inner product of the
two half amplitudes in `L²` of lists of letters. -/
theorem trace_identity (m : Λ → ℝ) (C E E' : Λ → Matrix n n ℝ) :
    Tr2 m C E E' = ip m (amp E C) (amp E' C) := by
  unfold Tr2
  have h1 : (fun x => (E x ⊗ₖ E' x) * (1 + m x • (C x ⊗ₖ C x)))
      = fun x => E x ⊗ₖ E' x + m x • ((E x * C x) ⊗ₖ (E' x * C x)) := by
    funext x; rw [mul_add, mul_one, mul_smul_comm, mul_kronecker_mul]
  rw [h1, list_prod_add _ _ _ letters_nodup, letters_toFinset, powerset_univ, trace_sum]
  unfold ip
  refine sum_congr rfl fun ξ _ => ?_
  rw [kron_list, trace_smul, trace_kronecker, letters_prod, smul_eq_mul, prod_ite_mem, univ_inter]
  unfold amp wt; ring

/-- For two equal halves the trace is a sum of squares (formula (4.16)). -/
theorem trace_identity_sq (m : Λ → ℝ) (C E : Λ → Matrix n n ℝ) :
    Tr2 m C E E = ∑ ξ : Finset Λ, (∏ x ∈ ξ, m x) * amp E C ξ ^ 2 := by
  rw [trace_identity]; unfold ip wt; exact sum_congr rfl fun ξ _ => by ring

/-! ## Insertion of a pair word -/

/-- `C_x P` at the two slices `u`, `v`. -/
def pw (C : Λ → Matrix n n ℝ) (P : Matrix n n ℝ) (u v x : Λ) : Matrix n n ℝ :=
  if x = u ∨ x = v then C x * P else 1

variable {C E : Λ → Matrix n n ℝ} {P : Matrix n n ℝ} {ε : Λ → ℝ}

omit [Fintype Λ] in
theorem single_insertion (hP : P * P = 1) (hC : ∀ x, P * C x = - (C x * P))
    (hE : ∀ x, P * E x = ε x • (E x * P)) {ξ : Finset Λ} {v : Λ} (hv : v ∉ ξ) (l : List Λ)
    (hl : l.Pairwise (· < ·)) (hvl : v ∈ l) :
    P * (l.map fun x => E x * (if x = v then C x * P else 1) * choose C ξ x).prod
      = (l.map fun x => if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then - ε x else 1).prod
        • (l.map fun x => E x * choose C (insert v ξ) x).prod := by
  induction l with
  | nil => simp at hvl
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hav : a = v
    · subst hav
      have t1 : (l.map fun x => E x * (if x = a then C x * P else 1) * choose C ξ x)
          = l.map fun x => E x * choose C (insert a ξ) x := by
        refine List.map_congr_left fun x hx => ?_
        have := (ha x hx).ne'
        simp [this, choose]
      have t2 : (l.map fun x => if x < a then ε x * (if x ∈ ξ then -1 else 1)
          else if x = a then - ε x else 1).prod = 1 := by
        refine List.prod_eq_one fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        simp [(ha x hx).ne', (ha x hx).not_gt]
      simp only [List.map_cons, List.prod_cons, t1, t2, lt_irrefl, ite_true, ite_false, mul_one]
      have c1 : choose C ξ a = 1 := by simp [choose, hv]
      have c2 : choose C (insert a ξ) a = C a := by simp [choose]
      rw [c1, c2]
      generalize (l.map fun x => E x * choose C (insert a ξ) x).prod = T
      calc P * (E a * (C a * P) * 1 * T) = (P * E a) * (C a * P * T) := by simp only [mul_assoc, one_mul]
        _ = ε a • (E a * ((P * C a) * (P * T))) := by rw [hE]; simp only [smul_mul_assoc, mul_assoc]
        _ = - ε a • (E a * (C a * ((P * P) * T))) := by
            rw [hC]; simp only [neg_mul, mul_neg, mul_assoc, smul_neg, neg_smul]
        _ = - ε a • (E a * C a * T) := by rw [hP, one_mul, mul_assoc]
    · have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
      have hlt : a < v := ha v hvl'
      simp only [List.map_cons, List.prod_cons, hav, hlt, ite_true, ite_false, mul_one]
      have c2 : choose C (insert v ξ) a = choose C ξ a := by simp [choose, hav]
      rw [c2]
      have hc : P * choose C ξ a = (if a ∈ ξ then (-1 : ℝ) else 1) • (choose C ξ a * P) := by
        unfold choose; split_ifs
        · rw [hC]; simp
        · simp
      have ih' := ih hl' hvl'
      generalize (l.map fun x => E x * (if x = v then C x * P else 1) * choose C ξ x).prod = T at *
      calc P * (E a * choose C ξ a * T) = (P * E a) * (choose C ξ a * T) := by simp only [mul_assoc]
        _ = ε a • (E a * ((P * choose C ξ a) * T)) := by rw [hE]; simp only [smul_mul_assoc, mul_assoc]
        _ = (ε a * if a ∈ ξ then (-1 : ℝ) else 1) • (E a * choose C ξ a * (P * T)) := by
            rw [hc]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = _ := by rw [ih', mul_smul_comm, smul_smul]

omit [Fintype Λ] in
theorem pair_insertion (hP : P * P = 1) (hC : ∀ x, P * C x = - (C x * P))
    (hE : ∀ x, P * E x = ε x • (E x * P)) {ξ : Finset Λ} {u v : Λ} (huv : u < v) (hu : u ∉ ξ)
    (hv : v ∉ ξ) (l : List Λ) (hl : l.Pairwise (· < ·)) (hul : u ∈ l) (hvl : v ∈ l) :
    (l.map fun x => E x * pw C P u v x * choose C ξ x).prod
      = (l.map fun x => if u < x then (if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then - ε x else 1) else 1).prod
        • (l.map fun x => E x * choose C (insert u (insert v ξ)) x).prod := by
  induction l with
  | nil => simp at hul
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hau : a = u
    · subst hau
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left huv.ne'
      have t1 : (l.map fun x => E x * pw C P a v x * choose C ξ x)
          = l.map fun x => E x * (if x = v then C x * P else 1) * choose C ξ x := by
        refine List.map_congr_left fun x hx => ?_
        simp [pw, (ha x hx).ne']
      have t2 : (l.map fun x => E x * choose C (insert a (insert v ξ)) x)
          = l.map fun x => E x * choose C (insert v ξ) x := by
        refine List.map_congr_left fun x hx => ?_
        simp [choose, (ha x hx).ne']
      have t3 : (l.map fun x => if a < x then (if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then - ε x else 1) else 1)
          = l.map fun x => (if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then - ε x else 1) := by
        refine List.map_congr_left fun x hx => ?_
        simp [ha x hx]
      have key := single_insertion hP hC hE hv l hl' hvl'
      have c1 : choose C ξ a = 1 := by simp [choose, hu]
      have c2 : choose C (insert a (insert v ξ)) a = C a := by simp [choose]
      have c3 : pw C P a v a = C a * P := by simp [pw]
      simp only [List.map_cons, List.prod_cons, t1, t2, t3, c1, c2, c3, lt_irrefl, ite_false, mul_one,
        one_mul]
      rw [← mul_smul_comm, ← key]; simp only [mul_assoc]
    · have hul' : u ∈ l := (List.mem_cons.1 hul).resolve_left (fun h => hau h.symm)
      have hlt : a < u := ha u hul'
      have hav : a ≠ v := (hlt.trans huv).ne
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
      have c1 : choose C (insert u (insert v ξ)) a = choose C ξ a := by simp [choose, hau, hav]
      have c2 : pw C P u v a = 1 := by simp [pw, hau, hav]
      simp only [List.map_cons, List.prod_cons, c1, c2, hlt.not_gt, ite_false, mul_one, one_mul]
      rw [ih hl' hul' hvl', mul_smul_comm]

/-- The sign of moving a fermion operator from slice `v` to slice `u` through insertions of parity `ε`. -/
def es (ε : Λ → ℝ) (u v : Λ) : ℝ := ∏ x ∈ univ.filter (fun x => u < x ∧ x ≤ v), ε x

theorem sign_prod (ε : Λ → ℝ) (ξ : Finset Λ) {u v : Λ} (huv : u < v) :
    ∏ x, (if u < x then (if x < v then ε x * (if x ∈ ξ then -1 else 1)
      else if x = v then - ε x else 1) else 1) = - (es ε u v * (-1) ^ between u v ξ) := by
  have h1 : ∀ x, (if u < x then (if x < v then ε x * (if x ∈ ξ then -1 else 1)
      else if x = v then - ε x else 1) else 1)
      = (if u < x ∧ x ≤ v then ε x else 1) * (if x ∈ ξ ∧ u < x ∧ x < v then -1 else 1)
        * (if x = v then -1 else 1) := by
    intro x
    by_cases h2 : u < x
    · rcases lt_trichotomy x v with h | rfl | h
      · by_cases h3 : x ∈ ξ <;> simp [h2, h, h.le, h.ne, h3]
      · simp [h2]
      · simp [h2, h.not_gt, h.ne', h.not_ge]
    · have : x ≠ v := fun h => h2 (h ▸ huv)
      simp [h2, this]
  simp only [h1, prod_mul_distrib]
  rw [← prod_filter, ← prod_filter, prod_const, prod_ite_eq' univ v]
  have h2 : (univ.filter fun x => x ∈ ξ ∧ u < x ∧ x < v).card = between u v ξ := by
    unfold between; congr 1; ext x; simp
  rw [h2]; simp [es]

/-- A crossing pair word inserted in a half: the result is minus one term of the pair annihilation operator. -/
theorem amp_pw (hP : P * P = 1) (hCC : ∀ x, C x * C x = 0) (hC : ∀ x, P * C x = - (C x * P))
    (hE : ∀ x, P * E x = ε x • (E x * P)) {u v : Λ} (huv : u < v) (ξ : Finset Λ) :
    amp (fun x => E x * pw C P u v x) C ξ
      = if u ∉ ξ ∧ v ∉ ξ then
          - (es ε u v * (-1) ^ between u v ξ) * amp E C (insert u (insert v ξ)) else 0 := by
  split_ifs with h
  · unfold amp
    rw [pair_insertion hP hC hE huv h.1 h.2 _ letters_pairwise (mem_letters u) (mem_letters v),
      trace_smul, letters_prod, sign_prod ε ξ huv, smul_eq_mul]
  · have hz : ∀ w ∈ ξ, (w = u ∨ w = v) → amp (fun x => E x * pw C P u v x) C ξ = 0 := by
      intro w hw hwuv
      unfold amp
      have : (0 : Matrix n n ℝ) ∈ (letters Λ).map fun x => E x * pw C P u v x * choose C ξ x := by
        refine List.mem_map.2 ⟨w, mem_letters w, ?_⟩
        simp only [pw, choose, hwuv, hw, ite_true]
        rw [mul_assoc, mul_assoc, hC, mul_neg, ← mul_assoc (C w), hCC, zero_mul, neg_zero, mul_zero]
      rw [List.prod_eq_zero this, trace_zero]
    by_cases hu : u ∈ ξ
    · exact hz u hu (Or.inl rfl)
    · exact hz v (by by_contra hv; exact h ⟨hu, hv⟩) (Or.inr rfl)

end Trace

/-! ## Halves, insertions, and their traces -/

/-- The matrices of a half: evolution `E x` (even), letters `C x` (odd, square zero), parity `P`, weights `m x`. -/
structure Half (Λ n : Type) [Fintype Λ] [LinearOrder Λ] [Fintype n] [DecidableEq n] where
  E : Λ → Matrix n n ℝ
  C : Λ → Matrix n n ℝ
  P : Matrix n n ℝ
  m : Λ → ℝ
  m_nonneg : ∀ x, 0 ≤ m x
  P_sq : P * P = 1
  C_sq : ∀ x, C x * C x = 0
  PC : ∀ x, P * C x = - (C x * P)
  PE : ∀ x, P * E x = E x * P

/-- An insertion into a half: a finite real combination of time-ordered words; in the word `k` the matrix `J k x`,
of parity `ε k x = ±1`, is inserted in the slice `x`. -/
structure Ins {Λ n : Type} [Fintype Λ] [LinearOrder Λ] [Fintype n] [DecidableEq n] (H : Half Λ n) where
  ι : Type
  [fin : Fintype ι]
  coef : ι → ℝ
  J : ι → Λ → Matrix n n ℝ
  ε : ι → Λ → ℝ
  ε_sq : ∀ k x, ε k x * ε k x = 1
  parity : ∀ k x, H.P * J k x = ε k x • (J k x * H.P)

attribute [instance] Ins.fin

namespace Ins
variable {Λ n : Type} [Fintype Λ] [LinearOrder Λ] [Fintype n] [DecidableEq n] {H : Half Λ n}

/-- No insertion. -/
def unit (H : Half Λ n) : Ins H where
  ι := Unit
  coef _ := 1
  J _ _ := 1
  ε _ _ := 1
  ε_sq _ _ := by norm_num
  parity _ _ := by simp

/-- The trace of the time-ordered product with `I` inserted in the left half and `I'` in the right half. -/
def tr (I I' : Ins H) : ℝ :=
  ∑ k, ∑ k', I.coef k * I'.coef k' * Tr2 H.m H.C (fun x => H.E x * I.J k x) (fun x => H.E x * I'.J k' x)

/-- The half amplitude with the insertion `I`. -/
def vec (I : Ins H) : Fock Λ := ∑ k, I.coef k • amp (fun x => H.E x * I.J k x) H.C

theorem tr_eq (I I' : Ins H) : I.tr I' = ip H.m I.vec I'.vec := by
  unfold tr vec
  rw [ip_sum_left]
  refine sum_congr rfl fun k _ => ?_
  rw [ip_sum_right]
  refine sum_congr rfl fun k' _ => ?_
  rw [trace_identity, ip_smul_right, ip_comm H.m (I.coef k • _), ip_smul_right,
    ip_comm H.m (amp (fun x => H.E x * I'.J k' x) H.C)]; ring

/-- The time-ordered product of the insertion `I` and the crossing pair word
`∑_{u<v} m_u m_v w(u,v) T[(C_u P)(C_v P)]`; `es` is the sign of the time ordering. -/
def mulWord (I : Ins H) (w : Λ → Λ → ℝ) : Ins H where
  ι := I.ι × Λ × Λ
  coef k := if k.2.1 < k.2.2 then
    I.coef k.1 * (H.m k.2.1 * H.m k.2.2 * w k.2.1 k.2.2) * es (I.ε k.1) k.2.1 k.2.2 else 0
  J k x := I.J k.1 x * pw H.C H.P k.2.1 k.2.2 x
  ε k x := I.ε k.1 x * if x = k.2.1 ∨ x = k.2.2 then -1 else 1
  ε_sq k x := by
    have := I.ε_sq k.1 x
    split_ifs
    · linear_combination this
    · linear_combination this
  parity k x := by
    unfold pw
    split_ifs
    · rw [← mul_assoc, I.parity, smul_mul_assoc, mul_assoc, ← mul_assoc H.P, H.PC]
      simp only [neg_mul, mul_neg, smul_neg, neg_smul, mul_one, mul_assoc]
    · rw [mul_one, mul_one, I.parity]

/-- The crossing pair word alone. -/
def word (H : Half Λ n) (w : Λ → Λ → ℝ) : Ins H := (unit H).mulWord w

theorem vec_mulWord (I : Ins H) (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) :
    (I.mulWord w).vec = - Am H.m w I.vec := by
  have h1 : (I.mulWord w).vec = ∑ k, I.coef k • - pairAnnihilate H.m w (amp (fun x => H.E x * I.J k x) H.C) := by
    unfold vec
    have : ∀ F : I.ι × Λ × Λ → Fock Λ, ∑ k, F k = ∑ k, ∑ u, ∑ v, F (k, u, v) := by
      intro F; rw [Fintype.sum_prod_type]
      exact sum_congr rfl fun k _ => Fintype.sum_prod_type _
    rw [show (∑ k, (I.mulWord w).coef k • amp (fun x => H.E x * (I.mulWord w).J k x) H.C)
      = ∑ k, ∑ u, ∑ v, (I.mulWord w).coef (k, u, v) •
        amp (fun x => H.E x * (I.mulWord w).J (k, u, v) x) H.C from this _]
    refine sum_congr rfl fun k _ => ?_
    funext ξ
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, pairAnnihilate, mulWord]
    rw [← sum_neg_distrib, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_neg_distrib, mul_sum]
    refine sum_congr rfl fun v _ => ?_
    by_cases huv : u < v
    · have hE : ∀ x, H.P * (H.E x * I.J k x) = I.ε k x • (H.E x * I.J k x * H.P) := by
        intro x
        rw [← mul_assoc, H.PE, mul_assoc, I.parity, mul_smul_comm, mul_assoc]
      have key := amp_pw H.P_sq H.C_sq H.PC hE huv ξ
      have hes : es (I.ε k) u v * es (I.ε k) u v = 1 := by
        unfold es; rw [← prod_mul_distrib]; exact prod_eq_one fun x _ => I.ε_sq k x
      simp only [huv, ite_true, true_and, ← mul_assoc]
      rw [key]
      split_ifs with h2
      · linear_combination (- I.coef k * (H.m u * H.m v * w u v) * (-1) ^ between u v ξ
          * amp (fun x => H.E x * I.J k x) H.C (insert u (insert v ξ))) * hes
      · simp
    · simp [huv]
  rw [h1]
  have h2 : ∀ f : Fock Λ, pairAnnihilate H.m w f = Am H.m w f := fun f => by
    funext ξ; exact (Am_apply H.m w hw f ξ).symm
  simp only [h2, vec, map_sum, map_smul, smul_neg, sum_neg_distrib]

theorem vec_word (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) :
    (word H w).vec = - Am H.m w (unit H).vec := vec_mulWord _ w hw

/-- **Gaussian domination when every bond crosses the same pair of planes** (no hypothesis beyond the form (4.14)).
`X` is the pair word in the left half, `X'` its mirror image; `⟨T (X - X')²⟩ ≤ (1/2)|w|²`, multiplied by `Z`. -/
theorem crossing_gaussian_domination (H : Half Λ n) (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) :
    ((word H w).mulWord w).tr (unit H) + (unit H).tr ((word H w).mulWord w)
        - 2 * (word H w).tr (word H w)
      ≤ (1 / 2 : ℝ) * wnorm H.m w * (unit H).tr (unit H) := by
  simp only [tr_eq, vec_mulWord _ w hw, vec_word w hw]
  set a := (unit H).vec
  have h1 := congrArg (fun T : Module.End ℝ (Fock Λ) => ip H.m a (T a)) (commutator H.m w hw)
  have h2 := dGamma_wwT_nonneg H.m H.m_nonneg w a
  have h3 := ip_self_nonneg H.m H.m_nonneg ((Ap w - Am H.m w) a)
  have h4 := ip_antisymm H.m w a ((Ap w - Am H.m w) a)
  have h5 := ip_Ap H.m w a (Am H.m w a)
  have h6 := ip_Am H.m w a (Am H.m w a)
  have h7 := ip_Ap H.m w a (Ap w a)
  have h8 := ip_Ap H.m w (Ap w a) a
  have h9 := ip_comm H.m (Am H.m w (Am H.m w a)) a
  have h10 := ip_comm H.m (Ap w (Ap w a)) a
  have h11 := ip_comm H.m (Ap w a) (Am H.m w a)
  simp only [← ipB_apply, LinearMap.sub_apply, map_sub, map_neg, LinearMap.neg_apply, neg_neg,
    Module.End.mul_apply, LinearMap.smul_apply, map_smul, smul_eq_mul, Module.End.one_apply] at *
  linarith

end Ins

/-! ## Gaussian domination for finitely many pairs of planes, hypotheses in terms of traces -/

/-- For one pair of planes: the two-point function `G b b' = ⟨T K_b K_b'⟩` and `d b = ⟨D_b⟩`, written with traces of the
form (4.14).  `I b`, `I2 b b'`, `ID b` are the insertions of `K_b`, `T K_b K_b'`, `D_b` for bonds inside the left half;
a bond inside the right half carries the mirror image of the insertion of its partner, with the sign `s`. -/
structure TraceMirror (B : Type*) [Fintype B] [DecidableEq B] (Z : ℝ) (G : B → B → ℝ) (c d : B → ℝ) where
  R : Reflection B
  Λ : Type
  n : Type
  [i1 : Fintype Λ]
  [i2 : LinearOrder Λ]
  [i3 : Fintype n]
  [i4 : DecidableEq n]
  H : Half Λ n
  w : B → Λ → Λ → ℝ
  w_antisymm : ∀ b u v, w b u v = - w b v u
  S : B → Finset Λ
  S_disjoint : ∀ b b', b ≠ b' → Disjoint (S b) (S b')
  w_supp : ∀ b u v, w b u v ≠ 0 → u ∈ S b ∧ v ∈ S b
  I : B → Ins H
  I2 : B → B → Ins H
  ID : B → Ins H
  Z_eq : Z = (Ins.unit H).tr (Ins.unit H)
  c_θ : ∀ b, c (R.θ b) = c b
  c_cross : ∀ b, R.side b = 0 → c b = (1 / 2 : ℝ) * wnorm H.m (w b)
  G_ll : ∀ b b', R.side b = -1 → R.side b' = -1 → Z * G b b' = (I2 b b').tr (Ins.unit H)
  G_rr : ∀ b b', R.side b = -1 → R.side b' = -1 →
    Z * G (R.θ b) (R.θ b') = R.s b * R.s b' * (Ins.unit H).tr (I2 b b')
  G_lr : ∀ b b', R.side b = -1 → R.side b' = -1 → Z * G b (R.θ b') = R.s b' * (I b).tr (I b')
  G_l0 : ∀ b b', R.side b = -1 → R.side b' = 0 →
    Z * G b b' = ((I b).mulWord (w b')).tr (Ins.unit H) - (I b).tr (Ins.word H (w b'))
  G_r0 : ∀ b b', R.side b = -1 → R.side b' = 0 →
    Z * G (R.θ b) b' = R.s b * ((Ins.word H (w b')).tr (I b) - (Ins.unit H).tr ((I b).mulWord (w b')))
  G_00 : ∀ b b', R.side b = 0 → R.side b' = 0 →
    Z * G b b' = ((Ins.word H (w b)).mulWord (w b')).tr (Ins.unit H)
      + (Ins.unit H).tr ((Ins.word H (w b)).mulWord (w b'))
      - (Ins.word H (w b)).tr (Ins.word H (w b')) - (Ins.word H (w b')).tr (Ins.word H (w b))
  d_l : ∀ b, R.side b = -1 → Z * d b = (ID b).tr (Ins.unit H)
  d_r : ∀ b, R.side b = -1 → Z * d (R.θ b) = (Ins.unit H).tr (ID b)
  d_cross : ∀ b, R.side b = 0 →
    Z * d b = ip H.m (Ins.unit H).vec (dGamma H.m (wwT H.m (w b)) (Ins.unit H).vec)

attribute [instance] TraceMirror.i1 TraceMirror.i2 TraceMirror.i3 TraceMirror.i4

/-- Traces of the form (4.14) give a mirror form. -/
def TraceMirror.toMirrorForm {B : Type*} [Fintype B] [DecidableEq B] {Z : ℝ} (hZ : 0 < Z)
    {G : B → B → ℝ} {c d : B → ℝ} (M : TraceMirror B Z G c d) : MirrorForm B Z G c d where
  R := M.R
  E := Fock M.Λ
  ip := ipB M.H.m
  symm := ip_comm M.H.m
  nonneg := ip_self_nonneg M.H.m M.H.m_nonneg
  K b := Am M.H.m (M.w b) - Ap (M.w b)
  antisymm b _ x y := by
    have h1 := ip_Ap M.H.m (M.w b) x y
    have h2 := ip_Am M.H.m (M.w b) x y
    simp only [← ipB_apply, LinearMap.sub_apply, map_sub] at *
    linarith
  a := (Ins.unit M.H).vec
  α b := (M.I b).vec
  α2 b b' := (M.I2 b b').vec
  δ b := (M.ID b).vec
  c' := c
  Zc b := by
    have h1 : Z = ipB M.H.m (Ins.unit M.H).vec (Ins.unit M.H).vec := M.Z_eq.trans (Ins.tr_eq _ _)
    rw [← h1, mul_comm]
  c_θ := M.c_θ
  G_ll b b' h h' := by rw [M.G_ll b b' h h', Ins.tr_eq]; rfl
  G_rr b b' h h' := by rw [M.G_rr b b' h h', Ins.tr_eq]; rfl
  G_lr b b' h h' := by rw [M.G_lr b b' h h', Ins.tr_eq]; rfl
  G_l0 b b' h h' := by
    rw [M.G_l0 b b' h h', Ins.tr_eq, Ins.tr_eq, Ins.vec_mulWord _ _ (M.w_antisymm b'),
      Ins.vec_word _ (M.w_antisymm b')]
    have h1 := ip_Am M.H.m (M.w b') (M.I b).vec (Ins.unit M.H).vec
    simp only [← ipB_apply, LinearMap.sub_apply, map_sub, map_neg, LinearMap.neg_apply] at *
    linarith
  G_r0 b b' h h' := by
    rw [M.G_r0 b b' h h', Ins.tr_eq, Ins.tr_eq, Ins.vec_mulWord _ _ (M.w_antisymm b'),
      Ins.vec_word _ (M.w_antisymm b')]
    have h1 := ip_Am M.H.m (M.w b') (Ins.unit M.H).vec (M.I b).vec
    simp only [← ipB_apply, LinearMap.sub_apply, map_sub, map_neg, LinearMap.neg_apply] at *
    rw [h1]; ring
  G_00 b b' h h' := by
    rw [mul_sub, M.G_00 b b' h h']
    simp only [Ins.tr_eq, Ins.vec_mulWord _ _ (M.w_antisymm b'), Ins.vec_word _ (M.w_antisymm b),
      Ins.vec_word _ (M.w_antisymm b')]
    have hd := M.d_cross b h
    have hc := M.c_cross b h
    have hZ' := M.Z_eq
    rw [Ins.tr_eq] at hZ'
    set a := (Ins.unit M.H).vec with ha
    have k1 := ip_Ap M.H.m (M.w b') a (Am M.H.m (M.w b) a)
    have k2 := ip_Ap M.H.m (M.w b) a (Am M.H.m (M.w b') a)
    have k3 := ip_Ap M.H.m (M.w b) a (Ap (M.w b') a)
    have k4 := ip_Am M.H.m (M.w b') (Am M.H.m (M.w b) a) a
    have k5 := ip_Am M.H.m (M.w b) a (Ap (M.w b') a)
    have k6 := ip_Am M.H.m (M.w b) a (Am M.H.m (M.w b') a)
    have k7 := ip_comm M.H.m (Am M.H.m (M.w b) a) (Am M.H.m (M.w b') a)
    have k8 := ip_Am M.H.m (M.w b') a (Am M.H.m (M.w b) a)
    have comm2 : Am M.H.m (M.w b) (Am M.H.m (M.w b') a) = Am M.H.m (M.w b') (Am M.H.m (M.w b) a) :=
      congrArg (fun T : Module.End ℝ (Fock M.Λ) => T a) (Am_commute M.H.m (M.w b) (M.w b')).eq
    have k9 := ip_Am M.H.m (M.w b') a (Ap (M.w b) a)
    have k10 := ip_comm M.H.m a (Ap (M.w b') (Am M.H.m (M.w b) a))
    have k11 := ip_Ap M.H.m (M.w b') (Am M.H.m (M.w b) a) a
    have k12 := ip_Ap M.H.m (M.w b) (Am M.H.m (M.w b') a) a
    have k13 := ip_comm M.H.m a (Ap (M.w b) (Am M.H.m (M.w b') a))
    have comm1 : ip M.H.m a (Am M.H.m (M.w b) (Ap (M.w b') a))
        = ip M.H.m a (Ap (M.w b') (Am M.H.m (M.w b) a))
          + Z * (if b = b' then c b - d b else 0) := by
      by_cases hbb : b = b'
      · subst hbb
        have h1 := congrArg (fun T : Module.End ℝ (Fock M.Λ) => ip M.H.m a (T a))
          (commutator M.H.m (M.w b) (M.w_antisymm b))
        simp only [← ipB_apply, LinearMap.sub_apply, map_sub, Module.End.mul_apply,
          LinearMap.smul_apply, map_smul, smul_eq_mul, Module.End.one_apply, ite_true] at *
        rw [← hZ'] at h1
        rw [mul_sub, hd, hc]
        linarith
      · have h1 := congrArg (fun T : Module.End ℝ (Fock M.Λ) => T a)
          (Am_Ap_commute_of_disjoint M.H.m (M.S b) (M.S b') (M.S_disjoint b b' hbb) (M.w b) (M.w b')
            (M.w_antisymm b) (M.w_antisymm b') (M.w_supp b) (M.w_supp b')).eq
        have h2 : Am M.H.m (M.w b) (Ap (M.w b') a) = Ap (M.w b') (Am M.H.m (M.w b) a) := h1
        rw [h2]; simp [hbb]
    simp only [← ipB_apply, LinearMap.sub_apply, map_sub, map_neg, LinearMap.neg_apply, neg_neg] at *
    rw [comm2] at *
    linarith
  d_l b h := by rw [M.d_l b h, Ins.tr_eq]; rfl
  d_r b h := by rw [M.d_r b h, Ins.tr_eq]; rfl
  d_nonneg b h := by
    have h1 := dGamma_wwT_nonneg M.H.m M.H.m_nonneg (M.w b) (Ins.unit M.H).vec
    rw [← M.d_cross b h] at h1
    exact (mul_nonneg_iff_of_pos_left hZ).1 h1

/-- **Gaussian domination, finite-dimensional and discrete time.**  If for every pair of planes `p` the two-point function has the
trace form (4.14), and every bond crosses some pair of planes, then `⟨T (∑ h_b K_b)²⟩ ≤ ∑ h_b² c_b`, `c_b = |w_b|²/2`. -/
theorem gaussian_domination_traces {B P : Type*} [Fintype B] [DecidableEq B] {Z : ℝ} (hZ : 0 < Z)
    {G : B → B → ℝ} {c d : B → ℝ} (hG : ∀ b b', G b b' = G b' b) (M : P → TraceMirror B Z G c d)
    (hcov : ∀ b, ∃ p, (M p).R.side b = 0) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * c b :=
  gaussian_domination hZ hG (fun p => (M p).toMirrorForm hZ) hcov h

end GD
