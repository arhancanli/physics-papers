import GDCar

/-!
# electrons, one pair of planes, discrete time

The modes of the system are `L ⊕ L` (left half, right half), the trace is the trace over the Fock space of the electrons.
In the slice of the letter `x` the evolution is `E_x(left) E_x(mirror image, right) (1 + m_x hop_x)`, where `E_x` is any
polynomial in the bilinears `c⁺_a c_b` of the left half, and `hop_x = e_y c⁺_y c_{ry}` or `e_y c⁺_{ry} c_y`.
-/

open Finset Matrix
open scoped Kronecker

noncomputable section

namespace GD

/-! ## Passing a parity string through a half -/

section PString
variable {Λ n : Type*} [Fintype Λ] [LinearOrder Λ] [Fintype n] [DecidableEq n]

/-- `P` at the two slices `u`, `v`. -/
def pP (P : Matrix n n ℝ) (u v x : Λ) : Matrix n n ℝ := if x = u ∨ x = v then P else 1

/-- `C_x` at the two slices `u`, `v`. -/
def pC (C : Λ → Matrix n n ℝ) (u v x : Λ) : Matrix n n ℝ := if x = u ∨ x = v then C x else 1

variable {C E : Λ → Matrix n n ℝ} {P : Matrix n n ℝ} {ε : Λ → ℝ}

omit [Fintype Λ] in
theorem single_string (hP : P * P = 1) (hC : ∀ x, P * C x = - (C x * P))
    (hE : ∀ x, P * E x = ε x • (E x * P)) {ξ : Finset Λ} {v : Λ} (hv : v ∉ ξ) (l : List Λ)
    (hl : l.Pairwise (· < ·)) (hvl : v ∈ l) :
    P * (l.map fun x => E x * (if x = v then P else 1) * choose C ξ x).prod
      = (l.map fun x => if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then ε x else 1).prod • (l.map fun x => E x * choose C ξ x).prod := by
  induction l with
  | nil => simp at hvl
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hav : a = v
    · subst hav
      have t1 : (l.map fun x => E x * (if x = a then P else 1) * choose C ξ x)
          = l.map fun x => E x * choose C ξ x := by
        refine List.map_congr_left fun x hx => ?_
        simp [(ha x hx).ne']
      have t2 : (l.map fun x => if x < a then ε x * (if x ∈ ξ then -1 else 1)
          else if x = a then ε x else 1).prod = 1 := by
        refine List.prod_eq_one fun y hy => ?_
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        simp [(ha x hx).ne', (ha x hx).not_gt]
      have c1 : choose C ξ a = 1 := by simp [choose, hv]
      simp only [List.map_cons, List.prod_cons, t1, t2, lt_irrefl, ite_true, ite_false, mul_one, c1]
      generalize (l.map fun x => E x * choose C ξ x).prod = T
      calc P * (E a * P * T) = (P * E a) * (P * T) := by simp only [mul_assoc]
        _ = ε a • (E a * ((P * P) * T)) := by rw [hE]; simp only [smul_mul_assoc, mul_assoc]
        _ = ε a • (E a * T) := by rw [hP, one_mul]
    · have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
      have hlt : a < v := ha v hvl'
      simp only [List.map_cons, List.prod_cons, hav, hlt, ite_true, ite_false, mul_one]
      have hc : P * choose C ξ a = (if a ∈ ξ then (-1 : ℝ) else 1) • (choose C ξ a * P) := by
        unfold choose; split_ifs
        · rw [hC]; simp
        · simp
      have ih' := ih hl' hvl'
      generalize (l.map fun x => E x * (if x = v then P else 1) * choose C ξ x).prod = T at *
      calc P * (E a * choose C ξ a * T) = (P * E a) * (choose C ξ a * T) := by simp only [mul_assoc]
        _ = ε a • (E a * ((P * choose C ξ a) * T)) := by rw [hE]; simp only [smul_mul_assoc, mul_assoc]
        _ = (ε a * if a ∈ ξ then (-1 : ℝ) else 1) • (E a * choose C ξ a * (P * T)) := by
            rw [hc]; simp only [smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
        _ = _ := by rw [ih', mul_smul_comm, smul_smul]

omit [Fintype Λ] in
theorem pair_string (hP : P * P = 1) (hC : ∀ x, P * C x = - (C x * P))
    (hE : ∀ x, P * E x = ε x • (E x * P)) {ξ : Finset Λ} {u v : Λ} (huv : u < v) (hu : u ∉ ξ)
    (hv : v ∉ ξ) (l : List Λ) (hl : l.Pairwise (· < ·)) (hul : u ∈ l) (hvl : v ∈ l) :
    (l.map fun x => E x * pP P u v x * choose C ξ x).prod
      = (l.map fun x => if u < x then (if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then ε x else 1) else 1).prod • (l.map fun x => E x * choose C ξ x).prod := by
  induction l with
  | nil => simp at hul
  | cons a l ih =>
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.1 hl
    by_cases hau : a = u
    · subst hau
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left huv.ne'
      have t1 : (l.map fun x => E x * pP P a v x * choose C ξ x)
          = l.map fun x => E x * (if x = v then P else 1) * choose C ξ x := by
        refine List.map_congr_left fun x hx => ?_
        simp [pP, (ha x hx).ne']
      have t3 : (l.map fun x => if a < x then (if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then ε x else 1) else 1)
          = l.map fun x => (if x < v then ε x * (if x ∈ ξ then -1 else 1)
          else if x = v then ε x else 1) := by
        refine List.map_congr_left fun x hx => ?_
        simp [ha x hx]
      have key := single_string hP hC hE hv l hl' hvl'
      have c1 : choose C ξ a = 1 := by simp [choose, hu]
      have c3 : pP P a v a = P := by simp [pP]
      simp only [List.map_cons, List.prod_cons, t1, t3, c1, c3, lt_irrefl, ite_false, mul_one, one_mul]
      rw [← mul_smul_comm, ← key]; simp only [mul_assoc]
    · have hul' : u ∈ l := (List.mem_cons.1 hul).resolve_left (fun h => hau h.symm)
      have hlt : a < u := ha u hul'
      have hav : a ≠ v := (hlt.trans huv).ne
      have hvl' : v ∈ l := (List.mem_cons.1 hvl).resolve_left (fun h => hav h.symm)
      have c2 : pP P u v a = 1 := by simp [pP, hau, hav]
      simp only [List.map_cons, List.prod_cons, c2, hlt.not_gt, ite_false, mul_one, one_mul]
      rw [ih hl' hul' hvl', mul_smul_comm]

theorem amp_pP (hP : P * P = 1) (hC : ∀ x, P * C x = - (C x * P))
    (hE : ∀ x, P * E x = ε x • (E x * P)) {u v : Λ} (huv : u < v) (ξ : Finset Λ) (hu : u ∉ ξ)
    (hv : v ∉ ξ) :
    amp (fun x => E x * pP P u v x) C ξ = es ε u v * (-1) ^ between u v ξ * amp E C ξ := by
  have h1 : ∀ x, (if u < x then (if x < v then ε x * (if x ∈ ξ then -1 else 1)
      else if x = v then ε x else 1) else 1)
      = (if u < x ∧ x ≤ v then ε x else 1) * (if x ∈ ξ ∧ u < x ∧ x < v then -1 else 1) := by
    intro x
    by_cases h2 : u < x
    · rcases lt_trichotomy x v with h | rfl | h
      · by_cases h3 : x ∈ ξ <;> simp [h2, h, h.le, h3]
      · simp [h2]
      · simp [h2, h.not_gt, h.ne', h.not_ge]
    · simp [h2]
  have h2 : (univ.filter fun x => x ∈ ξ ∧ u < x ∧ x < v).card = between u v ξ := by
    unfold between; congr 1; ext x; simp
  unfold amp
  rw [pair_string hP hC hE huv hu hv _ letters_pairwise (mem_letters u) (mem_letters v),
    trace_smul, letters_prod, smul_eq_mul]
  congr 1
  simp only [h1, prod_mul_distrib]
  rw [← prod_filter, ← prod_filter, prod_const, h2, es]

theorem amp_pC (hCC : ∀ x, C x * C x = 0) (u v : Λ) (ξ : Finset Λ) :
    amp (fun x => E x * pC C u v x) C ξ
      = if u ∉ ξ ∧ v ∉ ξ then amp E C (insert u (insert v ξ)) else 0 := by
  split_ifs with h
  · unfold amp
    congr 2
    refine List.map_congr_left fun x _ => ?_
    unfold pC choose
    by_cases h1 : x = u
    · subst h1; simp [h.1]
    · by_cases h2 : x = v
      · subst h2; simp [h.2]
      · simp [h1, h2]
  · have hz : ∀ w ∈ ξ, (w = u ∨ w = v) → amp (fun x => E x * pC C u v x) C ξ = 0 := by
      intro w hw hwuv
      unfold amp
      have : (0 : Matrix n n ℝ) ∈ (letters Λ).map fun x => E x * pC C u v x * choose C ξ x := by
        refine List.mem_map.2 ⟨w, mem_letters w, ?_⟩
        simp only [pC, choose, hwuv, hw, ite_true]
        rw [mul_assoc, hCC, mul_zero]
      rw [List.prod_eq_zero this, trace_zero]
    by_cases hu : u ∈ ξ
    · exact hz u hu (Or.inl rfl)
    · exact hz v (by by_contra hv; exact h ⟨hu, hv⟩) (Or.inr rfl)

/-- Two electron operators `P ⊗ C_u`, `P ⊗ C_v` of the right half: up to signs, the pair word of the right half. -/
theorem Tr2_right_pair (hP : P * P = 1) (hCC : ∀ x, C x * C x = 0) (hC : ∀ x, P * C x = - (C x * P))
    {E' : Λ → Matrix n n ℝ} {ε' : Λ → ℝ} (hε' : ∀ x, ε' x * ε' x = 1)
    (hE : ∀ x, P * E x = ε x • (E x * P)) (hE' : ∀ x, P * E' x = ε' x • (E' x * P)) (m : Λ → ℝ)
    {u v : Λ} (huv : u < v) :
    Tr2 m C (fun x => E x * pP P u v x) (fun x => E' x * pC C u v x)
      = - (es ε u v * es ε' u v) * Tr2 m C E (fun x => E' x * pw C P u v x) := by
  have hes : es ε' u v * es ε' u v = 1 := by
    unfold es; rw [← prod_mul_distrib]; exact prod_eq_one fun x _ => hε' x
  rw [trace_identity, trace_identity]
  unfold ip
  rw [mul_sum]
  refine sum_congr rfl fun ξ _ => ?_
  rw [amp_pC hCC u v ξ, amp_pw hP hCC hC hE' huv ξ]
  split_ifs with h
  · rw [amp_pP hP hC hE huv ξ h.1 h.2]
    linear_combination (- wt m ξ * es ε u v * (-1) ^ between u v ξ * amp E C ξ *
      amp E' C (insert u (insert v ξ))) * hes
  · simp

end PString

/-! ## Matrices of the electron operators of a half -/

section HalfFock
variable {L : Type} [Fintype L] [LinearOrder L]

/-- The parity operator. -/
def par : Module.End ℝ (Fock L) where
  toFun f ξ := (-1) ^ ξ.card * f ξ
  map_add' f g := by funext ξ; simp [mul_add]
  map_smul' c f := by funext ξ; simp; ring

omit [Fintype L] [LinearOrder L] in
theorem par_sq : (par : Module.End ℝ (Fock L)) * par = 1 := by
  ext f ξ
  show (-1) ^ ξ.card * ((-1) ^ ξ.card * f ξ) = f ξ
  rw [← mul_assoc, ← mul_pow]; norm_num

omit [Fintype L] in
theorem par_an (y : L) : par * an y = - (an y * par) := by
  ext f ξ
  show (-1) ^ ξ.card * (an y f ξ) = - (an y (par f) ξ)
  rw [an_apply, an_apply]
  split_ifs with h
  · simp
  · show _ = - (sg y ξ * ((-1) ^ (insert y ξ).card * f (insert y ξ)))
    rw [card_insert_of_notMem h, pow_succ]; ring

omit [Fintype L] in
theorem par_cr (y : L) : par * cr y = - (cr y * par) := by
  ext f ξ
  show (-1) ^ ξ.card * (cr y f ξ) = - (cr y (par f) ξ)
  rw [cr_apply, cr_apply]
  split_ifs with h
  · show _ = - (sg y ξ * ((-1) ^ (ξ.erase y).card * f (ξ.erase y)))
    rw [← card_erase_add_one h, pow_succ]; ring
  · simp

/-- Operators on the Fock space of a half as matrices. -/
def toM : Module.End ℝ (Fock L) ≃ₐ[ℝ] Matrix (Finset L) (Finset L) ℝ := LinearMap.toMatrixAlgEquiv'

/-- Annihilation operators of a half. -/
def cM (y : L) : Matrix (Finset L) (Finset L) ℝ := toM (an y)
/-- Creation operators of a half. -/
def dM (y : L) : Matrix (Finset L) (Finset L) ℝ := toM (cr y)
/-- Parity of a half. -/
def PM : Matrix (Finset L) (Finset L) ℝ := toM par

theorem CAR_M : CAR (cM : L → _) dM where
  cc x y := by unfold cM; rw [← map_mul, ← map_mul, ← map_add, fock_CAR.cc, map_zero]
  dd x y := by unfold dM; rw [← map_mul, ← map_mul, ← map_add, fock_CAR.dd, map_zero]
  cd x y := by
    unfold cM dM; rw [← map_mul, ← map_mul, ← map_add, fock_CAR.cd]; split_ifs <;> simp

theorem PM_sq : (PM : Matrix (Finset L) (Finset L) ℝ) * PM = 1 := by
  unfold PM; rw [← map_mul, par_sq, map_one]
theorem PM_c (y : L) : PM * cM y = - (cM y * PM) := by
  unfold PM cM; rw [← map_mul, ← map_mul, par_an, map_neg]
theorem PM_d (y : L) : PM * dM y = - (dM y * PM) := by
  unfold PM dM; rw [← map_mul, ← map_mul, par_cr, map_neg]

end HalfFock

/-! ## The electron model -/

/-- Polynomials in the bilinears `c⁺_a c_b` of a half: number conserving, with interactions of any kind. -/
abbrev Quad (L : Type) := FreeAlgebra ℝ (L × L)

/-- Data of a mirror-symmetric electron system in discrete time.  `L`: modes of the left half; `Λ`: letters;
`e y = ±1`: sign of the crossing hopping at `y`; `E x`: evolution of the left half in the slice of `x`;
`y x`, `s x`: mode and direction of the crossing hop `x`; `m x`: its weight. -/
structure Electrons (L Λ : Type) where
  e : L → ℝ
  e_sq : ∀ y, e y * e y = 1
  E : Λ → Quad L
  y : Λ → L
  s : Λ → Bool
  m : Λ → ℝ
  m_nonneg : ∀ x, 0 ≤ m x

namespace Electrons
variable {L Λ M : Type} [Fintype L] [LinearOrder L] [Fintype Λ] [LinearOrder Λ] [Fintype M] [LinearOrder M]
  (S : Electrons L Λ)

/-- Annihilation and creation operators of the electrons, `inl` left half, `inr` right half. -/
def a (i : L ⊕ L) : Poly (L ⊕ L) := FreeAlgebra.ι ℝ (i, false)
/-- Creation operator. -/
def a' (i : L ⊕ L) : Poly (L ⊕ L) := FreeAlgebra.ι ℝ (i, true)

/-- A polynomial in the bilinears, on the left half. -/
def onLeft : Quad L →ₐ[ℝ] Poly (L ⊕ L) := FreeAlgebra.lift ℝ fun i => a' (.inl i.1) * a (.inl i.2)

/-- Its mirror image on the right half: `c⁺_a c_b` becomes `e_a e_b c_{ra} c⁺_{rb}` (reflection and particle-hole). -/
def onRight (S : Electrons L Λ) : Quad L →ₐ[ℝ] Poly (L ⊕ L) :=
  FreeAlgebra.lift ℝ fun i => (S.e i.1 * S.e i.2) • (a (.inr i.1) * a' (.inr i.2))

/-- The crossing hop: `e_y c⁺_y c_{ry}` or `e_y c⁺_{ry} c_y`. -/
def hop (x : Λ) : Poly (L ⊕ L) :=
  if S.s x then S.e (S.y x) • (a' (.inl (S.y x)) * a (.inr (S.y x)))
    else S.e (S.y x) • (a' (.inr (S.y x)) * a (.inl (S.y x)))

/-- Letter operator on the left: `c⁺_y` or `c_y`. -/
def FL (x : Λ) : Poly (L ⊕ L) := if S.s x then a' (.inl (S.y x)) else a (.inl (S.y x))
/-- Letter operator on the right: `e_y c_{ry}` or `- e_y c⁺_{ry}`. (The sign `-` drops out of a word whose two letters
have the same type.) -/
def FR (x : Λ) : Poly (L ⊕ L) :=
  if S.s x then S.e (S.y x) • a (.inr (S.y x)) else - (S.e (S.y x) • a' (.inr (S.y x)))

/-- The product over the time slices with the insertions `J`. -/
def path (J : Λ → Poly (L ⊕ L)) : Poly (L ⊕ L) :=
  ((letters Λ).map fun x => onLeft (S.E x) * S.onRight (S.E x) * J x * (1 + S.m x • S.hop x)).prod

/-- **The trace over the Fock space of the electrons** of the time-ordered product with the insertions `J`. -/
def PT (φ : L ⊕ L ≃ M) (J : Λ → Poly (L ⊕ L)) : ℝ :=
  LinearMap.trace ℝ (Fock M) (ev (fun i => an (φ i)) (fun i => cr (φ i)) (S.path J))

/-- Two letters on the left at the slices `u`, `v`. -/
def pl (u v x : Λ) : Poly (L ⊕ L) := if x = u ∨ x = v then S.FL x else 1
/-- Two letters on the right at the slices `u`, `v`. -/
def pr (u v x : Λ) : Poly (L ⊕ L) := if x = u ∨ x = v then S.FR x else 1

/-- Parity of a pair word, slice by slice. -/
def pairParity (u v x : Λ) : ℝ := if x = u ∨ x = v then -1 else 1

/-- `Z ⟨T (X - X')²⟩`, `X = ∑_{u<v} m_u m_v w(u,v) T[F_u F_v]` on the left and `X' = - ∑ m_u m_v w(u,v) T[F'_u F'_v]` on the
right: `T X² + T X'² - 2 T X X'`.  `es (pairParity u v) u' v'` is the sign of the time ordering of the two words. -/
def TK2 (φ : L ⊕ L ≃ M) (w : Λ → Λ → ℝ) : ℝ :=
  ∑ u, ∑ v, ∑ u', ∑ v', if u < v ∧ u' < v' then
    (S.m u * S.m v * w u v) * (S.m u' * S.m v' * w u' v') * es (pairParity u v) u' v' *
      (S.PT φ (fun x => S.pl u v x * S.pl u' v' x) + S.PT φ (fun x => S.pr u v x * S.pr u' v' x)
        + 2 * S.PT φ (fun x => S.pl u v x * S.pr u' v' x)) else 0

/-! ### The mirror representation of the model -/

/-- Evolution of a half as a matrix. -/
def evQ : Quad L →ₐ[ℝ] Matrix (Finset L) (Finset L) ℝ := FreeAlgebra.lift ℝ fun i => dM i.1 * cM i.2

theorem PM_evQ (E : Quad L) : PM * evQ E = evQ E * PM := by
  induction E using FreeAlgebra.induction with
  | grade0 r => rw [AlgHom.commutes]; exact (Algebra.commutes r _).symm
  | grade1 i =>
    simp only [evQ, FreeAlgebra.lift_ι_apply]
    rw [← mul_assoc, PM_d, neg_mul, mul_assoc, PM_c, mul_neg, neg_neg, mul_assoc]
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

/-- The half model of (4.14). -/
def half : Half Λ (Finset L) where
  E x := evQ (S.E x)
  C x := if S.s x then dM (S.y x) * PM else cM (S.y x) * PM
  P := PM
  m := S.m
  m_nonneg := S.m_nonneg
  P_sq := PM_sq
  C_sq x := by
    have two : ∀ A : Matrix (Finset L) (Finset L) ℝ, A + A = 0 → A = 0 := fun A hA => by
      have : A = (1 / 2 : ℝ) • (A + A) := by module
      rw [this, hA, smul_zero]
    have h1 : cM (S.y x) * cM (S.y x) = 0 := two _ (CAR_M.cc _ _)
    have h2 : dM (S.y x) * dM (S.y x) = 0 := two _ (CAR_M.dd _ _)
    split_ifs
    · rw [mul_assoc, ← mul_assoc PM, PM_d, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, h2]; simp
    · rw [mul_assoc, ← mul_assoc PM, PM_c, neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, h1]; simp
  PC x := by
    split_ifs
    · rw [← mul_assoc, PM_d, neg_mul]
    · rw [← mul_assoc, PM_c, neg_mul]
  PE x := PM_evQ _

/-- Evaluation in the mirror representation. -/
def evm : Poly (L ⊕ L) →ₐ[ℝ] Matrix (Finset L × Finset L) (Finset L × Finset L) ℝ :=
  ev (mc cM dM PM S.e) (md cM dM PM S.e)

theorem evm_a_inl (y : L) : S.evm (a (.inl y)) = cM y ⊗ₖ 1 := by simp [evm, ev, a, mc]
theorem evm_a_inr (y : L) : S.evm (a (.inr y)) = S.e y • (PM ⊗ₖ (dM y * PM)) := by simp [evm, ev, a, mc]
theorem evm_a'_inl (y : L) : S.evm (a' (.inl y)) = dM y ⊗ₖ 1 := by simp [evm, ev, a', md]
theorem evm_a'_inr (y : L) : S.evm (a' (.inr y)) = S.e y • (PM ⊗ₖ (PM * cM y)) := by
  simp [evm, ev, a', md]

theorem evm_onLeft (E : Quad L) : S.evm (onLeft E) = evQ E ⊗ₖ 1 := by
  induction E using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, smul_kronecker, one_kronecker_one]
  | grade1 i =>
    simp only [onLeft, evQ, FreeAlgebra.lift_ι_apply]
    rw [map_mul, evm_a_inl, evm_a'_inl, ← mul_kronecker_mul, mul_one]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, ← mul_kronecker_mul, mul_one]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, add_kronecker]

theorem evm_onRight (E : Quad L) : S.evm (S.onRight E) = 1 ⊗ₖ evQ E := by
  induction E using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, kronecker_smul, one_kronecker_one]
  | grade1 i =>
    simp only [onRight, evQ, FreeAlgebra.lift_ι_apply]
    rw [map_smul, map_mul, evm_a_inr, evm_a'_inr, smul_mul_smul_comm, ← mul_kronecker_mul, PM_sq, smul_smul]
    have h1 : S.e i.1 * S.e i.2 * (S.e i.1 * S.e i.2) = 1 := by
      linear_combination (S.e i.2 * S.e i.2) * S.e_sq i.1 + S.e_sq i.2
    have h2 : dM i.1 * PM * (PM * cM i.2) = dM i.1 * cM i.2 := by
      rw [mul_assoc, ← mul_assoc PM, PM_sq, one_mul]
    rw [h1, h2, one_smul]
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb, ← mul_kronecker_mul, mul_one]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb, kronecker_add]

theorem evm_hop (x : Λ) : S.evm (S.hop x) = S.half.C x ⊗ₖ S.half.C x := by
  unfold hop half
  dsimp only
  split_ifs
  · rw [map_smul, map_mul, evm_a_inr, evm_a'_inl, mul_smul_comm, smul_smul, S.e_sq, one_smul,
      ← mul_kronecker_mul, one_mul]
  · rw [map_smul, map_mul, evm_a_inl, evm_a'_inr, smul_mul_assoc, smul_smul, S.e_sq, one_smul,
      ← mul_kronecker_mul, mul_one, PM_c]
    ext i j; simp [kroneckerMap_apply]

theorem evm_FL (x : Λ) : S.evm (S.FL x) = (S.half.C x * PM) ⊗ₖ 1 := by
  unfold FL half
  dsimp only
  split_ifs
  · rw [evm_a'_inl, mul_assoc, PM_sq, mul_one]
  · rw [evm_a_inl, mul_assoc, PM_sq, mul_one]

theorem evm_FR (x : Λ) : S.evm (S.FR x) = PM ⊗ₖ S.half.C x := by
  unfold FR half
  dsimp only
  split_ifs
  · rw [map_smul, evm_a_inr, smul_smul, S.e_sq, one_smul]
  · rw [map_neg, map_smul, evm_a'_inr, smul_smul, S.e_sq, one_smul, PM_c]
    ext i j; simp [kroneckerMap_apply]

/-- The trace over the electron Fock space equals the trace of the form (4.14). -/
theorem PT_eq (φ : L ⊕ L ≃ M) (J : Λ → Poly (L ⊕ L)) (A A' : Λ → Matrix (Finset L) (Finset L) ℝ)
    (hJ : ∀ x, S.evm (J x) = A x ⊗ₖ A' x) :
    S.PT φ J = Tr2 S.m S.half.C (fun x => S.half.E x * A x) (fun x => S.half.E x * A' x) := by
  have h1 := fock_trace_mirror CAR_M PM_sq PM_c PM_d S.e_sq φ (S.path J)
  have h2 : (Fintype.card (Finset L) : ℝ) ^ 2 = 2 ^ Fintype.card M := by
    rw [← Fintype.card_congr φ, Fintype.card_sum, Fintype.card_finset, pow_add]; push_cast; ring
  rw [h2] at h1
  have h3 := mul_right_cancel₀ (pow_ne_zero _ (two_ne_zero' ℝ)) h1
  unfold PT
  rw [h3]
  show trace (S.evm (S.path J)) = _
  unfold path Tr2
  rw [map_list_prod, List.map_map]
  congr 2
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply, map_mul, map_add, map_one, map_smul, evm_onLeft, evm_onRight, evm_hop, hJ,
    ← mul_kronecker_mul, mul_one, one_mul]
  rfl

theorem evm_pl (u v x : Λ) : S.evm (S.pl u v x) = pw S.half.C PM u v x ⊗ₖ 1 := by
  unfold pl pw; split_ifs
  · exact S.evm_FL x
  · simp

theorem evm_pr (u v x : Λ) : S.evm (S.pr u v x) = pP PM u v x ⊗ₖ pC S.half.C u v x := by
  unfold pr pP pC; split_ifs
  · exact S.evm_FR x
  · simp

theorem pw_parity (u v x : Λ) :
    PM * (S.half.E x * pw S.half.C PM u v x) = pairParity u v x • (S.half.E x * pw S.half.C PM u v x * PM) := by
  have h1 : PM * S.half.E x = S.half.E x * PM := S.half.PE x
  have h2 : PM * S.half.C x = - (S.half.C x * PM) := S.half.PC x
  rw [← mul_assoc, h1, mul_assoc, mul_assoc]
  unfold pw pairParity
  split_ifs
  · rw [← mul_assoc PM, h2]; simp [mul_assoc]
  · simp

theorem es_one (u v : Λ) : es (fun _ => 1) u v = 1 := by simp [es]

theorem PT_ll (φ : L ⊕ L ≃ M) (u v u' v' : Λ) :
    S.PT φ (fun x => S.pl u v x * S.pl u' v' x)
      = Tr2 S.m S.half.C (fun x => S.half.E x * (pw S.half.C PM u v x * pw S.half.C PM u' v' x))
          (fun x => S.half.E x * 1) := by
  refine S.PT_eq φ _ _ (fun _ => 1) fun x => ?_
  rw [map_mul, evm_pl, evm_pl, ← mul_kronecker_mul, mul_one]

theorem PT_lr (φ : L ⊕ L ≃ M) (u v : Λ) {u' v' : Λ} (h' : u' < v') :
    es (pairParity u v) u' v' * S.PT φ (fun x => S.pl u v x * S.pr u' v' x)
      = - Tr2 S.m S.half.C (fun x => S.half.E x * pw S.half.C PM u v x)
          (fun x => S.half.E x * pw S.half.C PM u' v' x) := by
  rw [S.PT_eq φ _ (fun x => pw S.half.C PM u v x * pP PM u' v' x) (fun x => pC S.half.C u' v' x) fun x => by
    rw [map_mul, evm_pl, evm_pr, ← mul_kronecker_mul, one_mul]]
  have key := Tr2_right_pair (P := PM) (C := S.half.C) (E := fun x => S.half.E x * pw S.half.C PM u v x)
    (E' := S.half.E) (ε := pairParity u v) (ε' := fun _ => 1) S.half.P_sq S.half.C_sq S.half.PC
    (fun _ => by norm_num) (S.pw_parity u v) (fun x => by rw [one_smul]; exact S.half.PE x) S.m h'
  simp only [mul_assoc] at key ⊢
  rw [key, es_one]
  have hes : es (pairParity u v) u' v' * es (pairParity u v) u' v' = 1 := by
    unfold es; rw [← prod_mul_distrib]
    exact prod_eq_one fun x _ => by unfold pairParity; split_ifs <;> norm_num
  linear_combination (- Tr2 S.m S.half.C (fun x => S.half.E x * pw S.half.C PM u v x)
          (fun x => S.half.E x * pw S.half.C PM u' v' x)) * hes

theorem PT_rr (φ : L ⊕ L ≃ M) {u v u' v' : Λ} (h : u < v) (h' : u' < v') :
    es (pairParity u v) u' v' * S.PT φ (fun x => S.pr u v x * S.pr u' v' x)
      = es (pairParity u' v') u v * Tr2 S.m S.half.C (fun x => S.half.E x * 1)
          (fun x => S.half.E x * (pw S.half.C PM u' v' x * pw S.half.C PM u v x)) := by
  have sq : ∀ (a b c d : Λ), es (pairParity a b) c d * es (pairParity a b) c d = 1 := fun a b c d => by
    unfold es; rw [← prod_mul_distrib]
    exact prod_eq_one fun x _ => by unfold pairParity; split_ifs <;> norm_num
  have hPE : ∀ x, PM * S.half.E x = S.half.E x * PM := S.half.PE
  have hPC : ∀ x, PM * S.half.C x = - (S.half.C x * PM) := S.half.PC
  rw [S.PT_eq φ _ (fun x => pP PM u v x * pP PM u' v' x)
    (fun x => pC S.half.C u v x * pC S.half.C u' v' x) fun x => by
      rw [map_mul, evm_pr, evm_pr, ← mul_kronecker_mul]]
  have k1 := Tr2_right_pair (P := PM) (C := S.half.C) (E := fun x => S.half.E x * pP PM u v x)
    (E' := fun x => S.half.E x * pC S.half.C u v x) (ε := fun _ => 1) (ε' := pairParity u v)
    S.half.P_sq S.half.C_sq S.half.PC (fun x => by unfold pairParity; split_ifs <;> norm_num)
    (fun x => by
      rw [one_smul, ← mul_assoc, hPE, mul_assoc, mul_assoc]
      unfold pP; split_ifs <;> simp)
    (fun x => by
      rw [← mul_assoc, hPE, mul_assoc, mul_assoc]
      unfold pC pairParity; split_ifs
      · rw [hPC]; simp
      · simp) S.m h'
  have swap : (fun x => S.half.E x * pC S.half.C u v x * pw S.half.C PM u' v' x)
      = fun x => S.half.E x * pw S.half.C PM u' v' x * pC S.half.C u v x := by
    funext x
    have h0 := S.half.C_sq x
    unfold pC pw
    split_ifs
    · rw [mul_assoc, ← mul_assoc (S.half.C x), h0, mul_assoc, mul_assoc (S.half.C x), hPC, mul_neg,
        ← mul_assoc (S.half.C x), h0]; simp
    · simp
    · simp
    · simp
  have k2 := Tr2_right_pair (P := PM) (C := S.half.C) (E := S.half.E)
    (E' := fun x => S.half.E x * pw S.half.C PM u' v' x) (ε := fun _ => 1) (ε' := pairParity u' v')
    S.half.P_sq S.half.C_sq S.half.PC (fun x => by unfold pairParity; split_ifs <;> norm_num)
    (fun x => by rw [one_smul]; exact hPE x) (S.pw_parity u' v') S.m h
  rw [swap, k2, es_one, es_one] at k1
  simp only [mul_assoc, mul_one] at k1 ⊢
  rw [k1]
  linear_combination (es (pairParity u' v') u v * Tr2 S.m S.half.C S.half.E
    (fun x => S.half.E x * (pw S.half.C PM u' v' x * pw S.half.C PM u v x))) * sq u v u' v'

theorem sum4_swap (g : Λ → Λ → Λ → Λ → ℝ) :
    ∑ u, ∑ v, ∑ u', ∑ v', g u v u' v' = ∑ u, ∑ v, ∑ u', ∑ v', g u' v' u v := by
  have h1 : ∀ g' : Λ → Λ → Λ → Λ → ℝ, ∑ u, ∑ v, ∑ u', ∑ v', g' u v u' v'
      = ∑ p : Λ × Λ, ∑ q : Λ × Λ, g' p.1 p.2 q.1 q.2 := by
    intro g'; simp only [Fintype.sum_prod_type]
  rw [h1, h1 (fun u v u' v' => g u' v' u v), sum_comm]

theorem tr_ll {n : Type} [Fintype n] [DecidableEq n] (H : Half Λ n) (w : Λ → Λ → ℝ) :
    ((Ins.word H w).mulWord w).tr (Ins.unit H) = ∑ u, ∑ v, ∑ u', ∑ v',
      (if u' < v' then (if u < v then 1 * (H.m u * H.m v * w u v) * es (fun _ => 1) u v else 0)
        * (H.m u' * H.m v' * w u' v') * es (fun x => 1 * pairParity u v x) u' v' else 0) * 1
        * Tr2 H.m H.C (fun x => H.E x * (1 * pw H.C H.P u v x * pw H.C H.P u' v' x))
          (fun x => H.E x * 1) := by
  show (∑ k : (Unit × Λ × Λ) × Λ × Λ, ∑ k' : Unit, _) = _
  simp only [Fintype.sum_prod_type, univ_unique, sum_singleton]
  rfl

theorem tr_rr {n : Type} [Fintype n] [DecidableEq n] (H : Half Λ n) (w : Λ → Λ → ℝ) :
    (Ins.unit H).tr ((Ins.word H w).mulWord w) = ∑ u, ∑ v, ∑ u', ∑ v',
      1 * (if u' < v' then (if u < v then 1 * (H.m u * H.m v * w u v) * es (fun _ => 1) u v else 0)
        * (H.m u' * H.m v' * w u' v') * es (fun x => 1 * pairParity u v x) u' v' else 0)
        * Tr2 H.m H.C (fun x => H.E x * 1)
          (fun x => H.E x * (1 * pw H.C H.P u v x * pw H.C H.P u' v' x)) := by
  show (∑ k' : Unit, ∑ k : (Unit × Λ × Λ) × Λ × Λ, _) = _
  simp only [Fintype.sum_prod_type, univ_unique, sum_singleton]
  rfl

theorem tr_lr {n : Type} [Fintype n] [DecidableEq n] (H : Half Λ n) (w : Λ → Λ → ℝ) :
    (Ins.word H w).tr (Ins.word H w) = ∑ u, ∑ v, ∑ u', ∑ v',
      (if u < v then 1 * (H.m u * H.m v * w u v) * es (fun _ => 1) u v else 0)
        * (if u' < v' then 1 * (H.m u' * H.m v' * w u' v') * es (fun _ => 1) u' v' else 0)
        * Tr2 H.m H.C (fun x => H.E x * (1 * pw H.C H.P u v x))
          (fun x => H.E x * (1 * pw H.C H.P u' v' x)) := by
  show (∑ k : Unit × Λ × Λ, ∑ k' : Unit × Λ × Λ, _) = _
  simp only [Fintype.sum_prod_type, univ_unique, sum_singleton]
  rfl

theorem tr_unit {n : Type} [Fintype n] [DecidableEq n] (H : Half Λ n) :
    (Ins.unit H).tr (Ins.unit H) = Tr2 H.m H.C (fun x => H.E x * 1) (fun x => H.E x * 1) := by
  show (∑ k : Unit, ∑ k' : Unit, (1 : ℝ) * 1 * Tr2 H.m H.C (fun x => H.E x * 1) (fun x => H.E x * 1)) = _
  simp

/-- **Gaussian domination for electrons, discrete time, every bond crossing one pair of planes.**  For any real antisymmetric `w`:
`⟨T (X - X')²⟩ ≤ (1/2)|w|²`, the average being the trace over the Fock space of the electrons. -/
theorem electron_gaussian_domination (φ : L ⊕ L ≃ M) (w : Λ → Λ → ℝ) (hw : ∀ u v, w u v = - w v u) :
    S.TK2 φ w ≤ (1 / 2 : ℝ) * wnorm S.m w * S.PT φ (fun _ => 1) := by
  have h0 := Ins.crossing_gaussian_domination S.half w hw
  have hm : S.half.m = S.m := rfl
  have hP : S.half.P = PM := rfl
  have hZ : S.PT φ (fun _ => 1) = (Ins.unit S.half).tr (Ins.unit S.half) := by
    rw [S.PT_eq φ _ (fun _ => 1) (fun _ => 1) fun x => by simp, tr_unit, hm]
  have hLL : ((Ins.word S.half w).mulWord w).tr (Ins.unit S.half)
      = ∑ u, ∑ v, ∑ u', ∑ v', if u < v ∧ u' < v' then
        (S.m u * S.m v * w u v) * (S.m u' * S.m v' * w u' v') * (es (pairParity u v) u' v' *
          S.PT φ (fun x => S.pl u v x * S.pl u' v' x)) else 0 := by
    rw [tr_ll]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun u' _ =>
      sum_congr rfl fun v' _ => ?_
    simp only [one_mul, es_one, hm, hP, PT_ll]
    by_cases h1 : u < v <;> by_cases h2 : u' < v' <;> simp [h1, h2] <;> ring
  have hRR : (Ins.unit S.half).tr ((Ins.word S.half w).mulWord w)
      = ∑ u, ∑ v, ∑ u', ∑ v', if u < v ∧ u' < v' then
        (S.m u * S.m v * w u v) * (S.m u' * S.m v' * w u' v') * (es (pairParity u v) u' v' *
          S.PT φ (fun x => S.pr u v x * S.pr u' v' x)) else 0 := by
    rw [tr_rr, sum4_swap]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun u' _ =>
      sum_congr rfl fun v' _ => ?_
    simp only [one_mul, es_one, hm, hP]
    by_cases h1 : u < v <;> by_cases h2 : u' < v'
    · rw [S.PT_rr φ h1 h2]; simp only [h1, h2, ite_true, and_self]; ring
    · simp [h2]
    · simp [h1]
    · simp [h1]
  have hLR : (Ins.word S.half w).tr (Ins.word S.half w)
      = - ∑ u, ∑ v, ∑ u', ∑ v', if u < v ∧ u' < v' then
        (S.m u * S.m v * w u v) * (S.m u' * S.m v' * w u' v') * (es (pairParity u v) u' v' *
          S.PT φ (fun x => S.pl u v x * S.pr u' v' x)) else 0 := by
    rw [tr_lr]
    simp only [← sum_neg_distrib]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun u' _ =>
      sum_congr rfl fun v' _ => ?_
    simp only [one_mul, es_one, hm, hP]
    by_cases h1 : u < v <;> by_cases h2 : u' < v'
    · rw [S.PT_lr φ u v h2]; simp only [h1, h2, ite_true, and_self]; ring
    · simp [h2]
    · simp [h1]
    · simp [h1]
  have hT : S.TK2 φ w = ((Ins.word S.half w).mulWord w).tr (Ins.unit S.half)
      + (Ins.unit S.half).tr ((Ins.word S.half w).mulWord w)
      - 2 * (Ins.word S.half w).tr (Ins.word S.half w) := by
    rw [hLL, hRR, hLR, mul_neg, sub_neg_eq_add]
    simp only [mul_sum, ← sum_add_distrib, TK2]
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => sum_congr rfl fun u' _ =>
      sum_congr rfl fun v' _ => ?_
    split_ifs <;> ring
  rw [hT, hZ]; exact h0

end Electrons

end GD
