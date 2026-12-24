/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TwoCopies.Arc

/-!
# From products of arcs to matrices on the configurations of two copies

A site carries `occ σ x = 0, 1, 2` bosons; if it carries one, the label `lab σ x` says in which copy it is.
`Em r c T` is the matrix that is supported on rows with occupations `r` and columns with occupations `c`, with entries `T` (row labels,
exchanged column labels).  The hopping matrix `hop x y U` maps `Em r c T` to a matrix of the same form (`hop_Em`); the new tensor is
obtained by moving a label, by contracting two labels, or by adding an arc.  `Dom A B`: `A = ∑ α_i Em r_i c_i T_i`,
`B = ∑ β_i Em r_i c_i W_i` with `Arcs _ T_i W_i` and `|α_i| ≤ β_i`.
-/

open Matrix Finset Function
open scoped ComplexConjugate

namespace TwoCopies

section lowering
variable {W : Type} [Fintype W] [DecidableEq W]

theorem S_act (x : W) (f : (W → Bool) → ℂ) (m : W → Bool) : (S x *ᵥ f) m = if m x = true then 0 else f (update m x true) := by
  simp only [mulVec, dotProduct, S, of_apply]
  by_cases h : m x = true
  · rw [ite_eq_left h]
    refine sum_eq_zero fun n _ => ?_
    rw [ite_eq_right, zero_mul]
    rintro ⟨-, h2⟩
    rw [h2, update_self] at h; exact absurd h (by decide)
  · rw [ite_eq_right h, sum_eq_single (update m x true)]
    · rw [ite_eq_left, one_mul]
      refine ⟨update_self .., ?_⟩
      rw [update_idem, ← Bool.eq_false_iff.mpr h, update_eq_self]
    · intro n _ hn
      rw [ite_eq_right, zero_mul]
      rintro ⟨h1, h2⟩
      apply hn
      rw [h2, update_idem, ← h1, update_eq_self]
    · simp

theorem SH_act (x : W) (f : (W → Bool) → ℂ) (m : W → Bool) : ((S x)ᴴ *ᵥ f) m = if m x = true then f (update m x false) else 0 := by
  simp only [mulVec, dotProduct, S, conjTranspose_apply, of_apply]
  by_cases h : m x = true
  · rw [ite_eq_left h, sum_eq_single (update m x false)]
    · simp [h]
    · intro n _ hn; simp [h, hn]
    · simp
  · rw [ite_eq_right h]
    exact sum_eq_zero fun n _ => by simp [h]

theorem mul_act (M A : Matrix (W → Bool) (W → Bool) ℂ) (σ τ : W → Bool) : (M * A) σ τ = (M *ᵥ fun ρ => A ρ τ) σ := rfl

theorem SHS_act {p q : W} (hpq : p ≠ q) (f : (W → Bool) → ℂ) (σ : W → Bool) : (((S p)ᴴ * S q) *ᵥ f) σ =
    if σ p = true ∧ σ q = false then f (update (update σ p false) q true) else 0 := by
  rw [← mulVec_mulVec, SH_act]
  by_cases h : σ p = true
  · rw [ite_eq_left h, S_act, update_of_ne hpq.symm]
    by_cases h2 : σ q = true
    · simp [h2]
    · simp [h, Bool.eq_false_iff.mpr h2]
  · simp [h]

theorem number_act (p : W) (f : (W → Bool) → ℂ) (σ : W → Bool) : (((S p)ᴴ * S p) *ᵥ f) σ = if σ p = true then f σ else 0 := by
  rw [← mulVec_mulVec, SH_act]
  by_cases h : σ p = true
  · rw [ite_eq_left h, ite_eq_left h, S_act, update_self, ite_eq_right (by decide), update_idem, ← h, update_eq_self]
  · rw [ite_eq_right h, ite_eq_right h]
end lowering

/-- The other label. -/
def nt (a : Fin 2) : Fin 2 := if a = 0 then 1 else 0
theorem nt_nt (a : Fin 2) : nt (nt a) = a := by fin_cases a <;> rfl
theorem fl_nt (a c : Fin 2) : fl a c = if nt a = c then 1 else 0 := by fin_cases a <;> fin_cases c <;> simp [fl, nt]
theorem fl_mul (M : Matrix (Fin 2) (Fin 2) ℂ) (a c : Fin 2) : (fl * M) a c = M (nt a) c := by simp [mul_apply, fl_nt]
theorem mul_fl (M : Matrix (Fin 2) (Fin 2) ℂ) (a c : Fin 2) : (M * fl) a c = M a (nt c) := by
  simp [mul_apply, fl_symm _ c, fl_nt c]
theorem sum_nt (F : Fin 2 → ℂ) : ∑ a, F (nt a) = ∑ a, F a := by simp [Fin.sum_univ_two, nt, add_comm]

variable {V : Type} [DecidableEq V]

/-- The number of bosons at `x` in both copies together. -/
def occ (σ : V × Fin 2 → Bool) (x : V) : ℕ := (σ (x, 0)).toNat + (σ (x, 1)).toNat
/-- If there is one boson at `x`: the copy in which it is. -/
def lab (σ : V × Fin 2 → Bool) (x : V) : Fin 2 := if σ (x, 0) = true then 0 else 1
/-- The labels of rows, and the exchanged labels of columns. -/
def jn (σ τ : V × Fin 2 → Bool) : V ⊕ V → Fin 2 := Sum.elim (lab σ) fun x => nt (lab τ x)

theorem occ_le (σ : V × Fin 2 → Bool) (x : V) : occ σ x ≤ 2 := by
  unfold occ; have := Bool.toNat_le (σ (x, 0)); have := Bool.toNat_le (σ (x, 1)); omega

theorem occ_one {σ : V × Fin 2 → Bool} {x : V} (h : occ σ x = 1) (a : Fin 2) : σ (x, a) = true ↔ a = lab σ x := by
  unfold occ at h; unfold lab
  rcases h0 : σ (x, 0) <;> rcases h1 : σ (x, 1) <;> simp [h0, h1] at h ⊢ <;> fin_cases a <;> simp [h0, h1]
theorem occ_two {σ : V × Fin 2 → Bool} {x : V} (h : occ σ x = 2) (a : Fin 2) : σ (x, a) = true := by
  unfold occ at h
  rcases h0 : σ (x, 0) <;> rcases h1 : σ (x, 1) <;> simp [h0, h1] at h <;> fin_cases a <;> simp [h0, h1]
theorem occ_zero {σ : V × Fin 2 → Bool} {x : V} (h : occ σ x = 0) (a : Fin 2) : σ (x, a) = false := by
  unfold occ at h
  rcases h0 : σ (x, 0) <;> rcases h1 : σ (x, 1) <;> simp [h0, h1] at h <;> fin_cases a <;> simp [h0, h1]

/-- One boson fewer in `(x, a)`, one more in `(y, c)`. -/
def mv (σ : V × Fin 2 → Bool) (x : V) (a : Fin 2) (y : V) (c : Fin 2) : V × Fin 2 → Bool :=
  update (update σ (x, a) false) (y, c) true

section mv
variable {σ : V × Fin 2 → Bool} {x y : V} {a c : Fin 2}

theorem mv_x (hxy : x ≠ y) (d : Fin 2) : mv σ x a y c (x, d) = if d = a then false else σ (x, d) := by
  have : ((x, d) : V × Fin 2) ≠ (y, c) := fun e => hxy (Prod.ext_iff.1 e).1
  rw [mv, update_of_ne this, update_apply]; simp
theorem mv_y (hxy : x ≠ y) (d : Fin 2) : mv σ x a y c (y, d) = if d = c then true else σ (y, d) := by
  have : ((y, d) : V × Fin 2) ≠ (x, a) := fun e => hxy (Prod.ext_iff.1 e).1.symm
  rw [mv, update_apply, update_of_ne this]; simp
theorem mv_z {z : V} (hx : z ≠ x) (hy : z ≠ y) (d : Fin 2) : mv σ x a y c (z, d) = σ (z, d) := by
  have h1 : ((z, d) : V × Fin 2) ≠ (x, a) := fun e => hx (Prod.ext_iff.1 e).1
  have h2 : ((z, d) : V × Fin 2) ≠ (y, c) := fun e => hy (Prod.ext_iff.1 e).1
  rw [mv, update_of_ne h2, update_of_ne h1]

theorem occ_mv_x (hxy : x ≠ y) (h : σ (x, a) = true) : occ (mv σ x a y c) x + 1 = occ σ x := by
  unfold occ; rw [mv_x hxy, mv_x hxy]
  fin_cases a <;> simp at h ⊢ <;> simp [h, add_comm]
theorem occ_mv_y (hxy : x ≠ y) (h : σ (y, c) = false) : occ (mv σ x a y c) y = occ σ y + 1 := by
  unfold occ; rw [mv_y hxy, mv_y hxy]
  fin_cases c <;> simp at h ⊢ <;> simp [h, add_comm]
theorem occ_mv_z {z : V} (hx : z ≠ x) (hy : z ≠ y) : occ (mv σ x a y c) z = occ σ z := by
  unfold occ; rw [mv_z hx hy, mv_z hx hy]

/-- After the hop there are `r` bosons if and only if before there were `r + e_x - e_y`. -/
theorem occ_mv (hxy : x ≠ y) (h1 : σ (x, a) = true) (h2 : σ (y, c) = false) {r : V → ℕ} (hr : 1 ≤ r y) :
    occ (mv σ x a y c) = r ↔ occ σ = update (update r x (r x + 1)) y (r y - 1) := by
  have ex := occ_mv_x (c := c) hxy h1; have ey := occ_mv_y (a := a) hxy h2
  constructor
  · rintro rfl; funext z
    by_cases hy : z = y
    · subst hy; rw [update_self]; omega
    · rw [update_of_ne hy]
      by_cases hx : z = x
      · subst hx; rw [update_self]; omega
      · rw [update_of_ne hx, occ_mv_z hx hy]
  · intro h; funext z
    by_cases hy : z = y
    · subst hy; have := congrFun h z; rw [update_self] at this; omega
    · by_cases hx : z = x
      · subst hx; have := congrFun h z; rw [update_of_ne hy, update_self] at this; omega
      · have := congrFun h z; rw [update_of_ne hy, update_of_ne hx] at this; rw [occ_mv_z hx hy, this]

theorem lab_mv_x (hxy : x ≠ y) (h : σ (x, a) = true) (h1 : occ (mv σ x a y c) x = 1) : lab (mv σ x a y c) x = nt a := by
  have h2 := (occ_mv_x (c := c) hxy h).symm
  rw [h1] at h2
  have h3 := occ_two h2
  unfold lab; rw [mv_x hxy]
  fin_cases a <;> simp [nt, h3]
theorem lab_mv_y (hxy : x ≠ y) (h : σ (y, c) = false) (h1 : occ (mv σ x a y c) y = 1) : lab (mv σ x a y c) y = c := by
  have h2 := occ_mv_y (a := a) hxy h
  rw [h1] at h2
  have h3 := occ_zero (σ := σ) (x := y) (by omega)
  unfold lab; rw [mv_y hxy]
  fin_cases c <;> simp [h3]
theorem lab_mv_z {z : V} (hx : z ≠ x) (hy : z ≠ y) : lab (mv σ x a y c) z = lab σ z := by
  unfold lab; rw [mv_z hx hy]
end mv

variable [Fintype V]

/-- The matrix with row occupations `r`, column occupations `c` and the entries `T`. -/
def Em (r c : V → ℕ) (T : (V ⊕ V → Fin 2) → ℂ) : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ :=
  Matrix.of fun σ τ => if occ σ = r ∧ occ τ = c then T (jn σ τ) else 0

/-- The points that carry a label. -/
def one (r c : V → ℕ) : Finset (V ⊕ V) := univ.filter fun z => Sum.elim r c z = 1
theorem mem_inl {r c : V → ℕ} {x : V} : Sum.inl x ∈ one r c ↔ r x = 1 := by simp [one]
theorem mem_inr {r c : V → ℕ} {x : V} : Sum.inr x ∈ one r c ↔ c x = 1 := by simp [one]

/-- The hops from `y` to `x` with the amplitudes `U`. -/
def hop (x y : V) (U : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ :=
  ∑ a : Fin 2, ∑ c : Fin 2, U a c • ((S (x, a))ᴴ * S (y, c))

theorem hop_mul {x y : V} (hxy : x ≠ y) (U : Matrix (Fin 2) (Fin 2) ℂ) (A : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ)
    (σ τ : V × Fin 2 → Bool) : (hop x y U * A) σ τ =
      ∑ a, ∑ c, U a c * if σ (x, a) = true ∧ σ (y, c) = false then A (mv σ x a y c) τ else 0 := by
  simp only [hop, Finset.sum_mul, Matrix.sum_apply, smul_mul, Matrix.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  rw [mul_act, SHS_act fun e => hxy (Prod.ext_iff.1 e).1]; rfl

/-- One hop acts on the tensors. -/
theorem hop_Em {x y : V} (hxy : x ≠ y) (U : Matrix (Fin 2) (Fin 2) ℂ) {r c : V → ℕ} {T T' : (V ⊕ V → Fin 2) → ℂ}
    (hT : ∀ {ℓ ℓ' : V ⊕ V → Fin 2}, (∀ z ∈ one r c, ℓ z = ℓ' z) → T ℓ = T ℓ') (hy : 1 ≤ r y)
    (hT' : ∀ σ τ, occ σ = update (update r x (r x + 1)) y (r y - 1) →
      ∑ a, ∑ d, U a d * (if σ (x, a) = true ∧ σ (y, d) = false then
        T (update (update (jn σ τ) (.inl x) (nt a)) (.inl y) d) else 0) = T' (jn σ τ)) :
    hop x y U * Em r c T = Em (update (update r x (r x + 1)) y (r y - 1)) c T' := by
  ext σ τ
  rw [hop_mul hxy]
  simp only [Em, of_apply]
  by_cases h1 : occ τ = c
  swap
  · simp [h1]
  by_cases h2 : occ σ = update (update r x (r x + 1)) y (r y - 1)
  · rw [ite_eq_left ⟨h2, h1⟩, ← hT' σ τ h2]
    refine sum_congr rfl fun a _ => sum_congr rfl fun d _ => ?_
    by_cases h3 : σ (x, a) = true ∧ σ (y, d) = false
    · have h4 := (occ_mv hxy h3.1 h3.2 hy).2 h2
      rw [ite_eq_left h3, ite_eq_left h3, ite_eq_left ⟨h4, h1⟩]
      congr 1
      refine hT ?_
      rintro (z | z) hz
      · rw [mem_inl] at hz
        by_cases hy : z = y
        · subst hy; rw [update_self]; exact lab_mv_y hxy h3.2 (by rw [h4]; exact hz)
        · rw [update_of_ne (by simpa using hy)]
          by_cases hx : z = x
          · subst hx; rw [update_self]; exact lab_mv_x hxy h3.1 (by rw [h4]; exact hz)
          · rw [update_of_ne (by simpa using hx)]; exact lab_mv_z hx hy
      · rw [update_of_ne (by simp), update_of_ne (by simp)]; rfl
    · rw [ite_eq_right h3, ite_eq_right h3]
  · rw [ite_eq_right fun h => h2 h.1]
    refine sum_eq_zero fun a _ => sum_eq_zero fun d _ => ?_
    by_cases h3 : σ (x, a) = true ∧ σ (y, d) = false
    · rw [ite_eq_left h3, ite_eq_right fun h => h2 ((occ_mv hxy h3.1 h3.2 hy).1 h.1), mul_zero]
    · rw [ite_eq_right h3, mul_zero]

theorem Em_zero {r c : V → ℕ} (T : (V ⊕ V → Fin 2) → ℂ) {x : V} (h : 2 < r x) : Em r c T = 0 := by
  ext σ τ
  simp only [Em, of_apply, Matrix.zero_apply]
  exact ite_eq_right fun h1 => by have := occ_le σ x; rw [h1.1] at this; omega
theorem hop_Em_zero {x y : V} (hxy : x ≠ y) (U : Matrix (Fin 2) (Fin 2) ℂ) {r c : V → ℕ} (T : (V ⊕ V → Fin 2) → ℂ)
    (h : 2 ≤ r x ∨ r y = 0) : hop x y U * Em r c T = 0 := by
  ext σ τ
  rw [hop_mul hxy, Matrix.zero_apply]
  refine sum_eq_zero fun a _ => sum_eq_zero fun d _ => ?_
  by_cases h3 : σ (x, a) = true ∧ σ (y, d) = false
  · rw [ite_eq_left h3]; simp only [Em, of_apply]
    rw [ite_eq_right, mul_zero]
    rintro ⟨h1, -⟩
    have ex := occ_mv_x (c := d) hxy h3.1; have ey := occ_mv_y (a := a) hxy h3.2
    have := occ_le σ x
    rw [h1] at ex ey; omega
  · rw [ite_eq_right h3, mul_zero]

/-- `A = ∑ α_i Em r_i c_i T_i`, `B = ∑ β_i Em r_i c_i W_i`, `|α_i| ≤ β_i`, `T_i` and `W_i` products over the same arcs. -/
inductive Dom : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ → Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ → Prop
  | zero : Dom 0 0
  | basic (r c : V → ℕ) (T W : (V ⊕ V → Fin 2) → ℂ) (α : ℂ) (β : ℝ) (h : Arcs (one r c) T W) (hab : ‖α‖ ≤ β) :
      Dom (α • Em r c T) ((β : ℂ) • Em r c W)
  | add {A B A' B' : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ} : Dom A B → Dom A' B' → Dom (A + A') (B + B')

theorem Dom.smul {A B : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ} (h : Dom A B) (α : ℂ) (β : ℝ) (hab : ‖α‖ ≤ β) :
    Dom (α • A) ((β : ℂ) • B) := by
  induction h with
  | zero => rw [smul_zero, smul_zero]; exact .zero
  | basic r c T W α' β' h hab' =>
    rw [smul_smul, smul_smul, ← Complex.ofReal_mul]
    refine .basic r c T W _ _ h ?_
    rw [norm_mul]; exact mul_le_mul hab hab' (norm_nonneg _) ((norm_nonneg _).trans hab)
  | add _ _ h1 h2 => rw [smul_add, smul_add]; exact .add h1 h2

theorem Dom.sum {ι : Type} (s : Finset ι) (A B : ι → Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ) (h : ∀ i ∈ s, Dom (A i) (B i)) :
    Dom (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Dom.zero
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact .add (h a (mem_insert_self a s)) (ih fun i hi => h i (mem_insert_of_mem hi))

/-- The hops with contractions are dominated by the hops with `1`. -/
theorem hop_basic {x y : V} (hxy : x ≠ y) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Con U) {r c : V → ℕ} {T W : (V ⊕ V → Fin 2) → ℂ}
    (h : Arcs (one r c) T W) : Dom (hop x y U * Em r c T) (hop x y 1 * Em r c W) := by
  by_cases h0 : 2 ≤ r x ∨ r y = 0
  · rw [hop_Em_zero hxy U T h0, hop_Em_zero hxy 1 W h0]; exact .zero
  push Not at h0
  by_cases h2 : 2 < r y
  · rw [Em_zero T h2, Em_zero W h2, mul_zero, mul_zero]; exact .zero
  have hxy' : (Sum.inl x : V ⊕ V) ≠ .inl y := by simpa using hxy
  have hy1 : 1 ≤ r y := by omega
  have key : ∀ {T' W' : (V ⊕ V → Fin 2) → ℂ} {α : ℂ} {β : ℝ} {S'}, Arcs S' T' W' → ‖α‖ ≤ β →
      S' = one (update (update r x (r x + 1)) y (r y - 1)) c →
      hop x y U * Em r c T = α • Em (update (update r x (r x + 1)) y (r y - 1)) c T' →
      hop x y 1 * Em r c W = (β : ℂ) • Em (update (update r x (r x + 1)) y (r y - 1)) c W' →
      Dom (hop x y U * Em r c T) (hop x y 1 * Em r c W) := by
    intro T' W' α β S' hA hab hS e1 e2
    rw [e1, e2]; subst hS; exact .basic _ _ _ _ _ _ hA hab
  have rx : update (update r x (r x + 1)) y (r y - 1) x = r x + 1 := by rw [update_of_ne hxy, update_self]
  have ry : update (update r x (r x + 1)) y (r y - 1) y = r y - 1 := update_self ..
  have rz : ∀ z, z ≠ x → z ≠ y → update (update r x (r x + 1)) y (r y - 1) z = r z := fun z h1 h2 => by
    rw [update_of_ne h2, update_of_ne h1]
  have smulE : ∀ (α : ℂ) (r c : V → ℕ) (T : (V ⊕ V → Fin 2) → ℂ), α • Em r c T = Em r c fun ℓ => α * T ℓ := fun α r c T => by
    ext σ τ; simp [Em]
  rcases (by omega : (r x = 0 ∧ r y = 1) ∨ (r x = 1 ∧ r y = 1) ∨ (r x = 0 ∧ r y = 2) ∨ (r x = 1 ∧ r y = 2)) with
    ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
  · -- a label moves from `y` to `x`
    have nx : (.inl x : V ⊕ V) ∉ one r c := by rw [mem_inl]; omega
    have hA := h.move (x := .inl x) (y := .inl y) hU (by rw [mem_inl]; exact hy) (fun e => nx (mem_of_mem_erase e))
    refine key hA (α := 1) (β := 1) (by simp) ?_ ?_ ?_
    · generalize update (update r x (r x + 1)) y (r y - 1) = r' at rx ry rz ⊢
      ext (z | z)
      · by_cases h1 : z = x
        · subst h1; simp [mem_inl, rx, hx]
        by_cases h2 : z = y
        · subst h2; simp [mem_inl, hy, h1, ry]
        · simp [mem_inl, rz z h1 h2, h1, h2]
      · simp [mem_inr]
    · rw [one_smul]
      refine hop_Em hxy U (fun hz => (h.local hz).1) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 1 := by rw [hσ, rx, hx]
      have oy : occ σ y = 0 := by rw [hσ, ry, hy]
      have ex : jn σ τ (.inl x) = lab σ x := rfl
      simp only [occ_one ox, occ_zero oy, and_true, update_comm hxy', (h.upd nx _ _).1, ex]
      simp [Finset.sum_ite_eq]
    · push_cast; rw [one_smul]
      refine hop_Em hxy 1 (fun hz => (h.local hz).2) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 1 := by rw [hσ, rx, hx]
      have oy : occ σ y = 0 := by rw [hσ, ry, hy]
      have ex : jn σ τ (.inl x) = lab σ x := rfl
      simp only [occ_one ox, occ_zero oy, and_true, update_comm hxy', (h.upd nx _ _).2, ex]
      simp [Finset.sum_ite_eq, one_apply]
  · -- two labels are contracted
    obtain ⟨T', W', α, β, hA, hab, hT', hW'⟩ := h.cap (x := .inl x) (y := .inl y) (con_fl.mul hU) (by rw [mem_inl]; exact hx)
      (by rw [mem_inl]; exact hy) hxy'
    refine key hA hab ?_ ?_ ?_
    · generalize update (update r x (r x + 1)) y (r y - 1) = r' at rx ry rz ⊢
      ext (z | z)
      · by_cases h1 : z = x
        · subst h1; simp [mem_inl, rx, hx]
        by_cases h2 : z = y
        · subst h2; simp [mem_inl, hy, ry]
        · simp [mem_inl, rz z h1 h2, h1, h2]
      · simp [mem_inr]
    · rw [smulE]
      refine hop_Em hxy U (fun hz => (h.local hz).1) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 2 := by rw [hσ, rx, hx]
      have oy : occ σ y = 0 := by rw [hσ, ry, hy]
      rw [← hT', ← sum_nt]
      simp [occ_two ox, occ_zero oy, fl_mul, nt_nt]
    · rw [smulE]
      refine hop_Em hxy 1 (fun hz => (h.local hz).2) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 2 := by rw [hσ, rx, hx]
      have oy : occ σ y = 0 := by rw [hσ, ry, hy]
      rw [← hW', ← sum_nt]
      simp [occ_two ox, occ_zero oy, fl_nt, nt_nt, one_apply]
  · -- a new arc
    have nx : (.inl x : V ⊕ V) ∉ one r c := by rw [mem_inl]; omega
    have ny : (.inl y : V ⊕ V) ∉ one r c := by rw [mem_inl]; omega
    refine key (.arc (.inl x) (.inl y) (U * fl) h nx ny hxy' (hU.mul con_fl) rfl (fun ℓ => rfl) (fun ℓ => rfl)) (α := 1) (β := 1)
      (by simp) ?_ ?_ ?_
    · generalize update (update r x (r x + 1)) y (r y - 1) = r' at rx ry rz ⊢
      ext (z | z)
      · by_cases h1 : z = x
        · subst h1; simp [mem_inl, rx, hx]
        by_cases h2 : z = y
        · subst h2; simp [mem_inl, hy, ry]
        · simp [mem_inl, rz z h1 h2, h1, h2]
      · simp [mem_inr]
    · rw [one_smul]
      refine hop_Em hxy U (fun hz => (h.local hz).1) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 1 := by rw [hσ, rx, hx]
      have oy : occ σ y = 1 := by rw [hσ, ry, hy]
      have ex : jn σ τ (.inl x) = lab σ x := rfl
      have ey : jn σ τ (.inl y) = lab σ y := rfl
      have e : ∀ d, σ (y, d) = false ↔ d = nt (lab σ y) := fun d => by
        rw [← Bool.not_eq_true, occ_one oy]; generalize lab σ y = u; fin_cases d <;> fin_cases u <;> simp [nt]
      simp only [occ_one ox, e, (h.upd nx _ _).1, (h.upd ny _ _).1, ex, ey, mul_fl]
      simp [Finset.sum_ite_eq, ite_and]
    · push_cast; rw [one_smul]
      refine hop_Em hxy 1 (fun hz => (h.local hz).2) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 1 := by rw [hσ, rx, hx]
      have oy : occ σ y = 1 := by rw [hσ, ry, hy]
      have ex : jn σ τ (.inl x) = lab σ x := rfl
      have ey : jn σ τ (.inl y) = lab σ y := rfl
      have e : ∀ d, σ (y, d) = false ↔ d = nt (lab σ y) := fun d => by
        rw [← Bool.not_eq_true, occ_one oy]; generalize lab σ y = u; fin_cases d <;> fin_cases u <;> simp [nt]
      simp only [occ_one ox, e, (h.upd nx _ _).2, (h.upd ny _ _).2, ex, ey]
      rw [fl_symm, fl_nt]
      simp [Finset.sum_ite_eq, ite_and, one_apply, eq_comm]
  · -- a label moves from `x` to `y`
    have ny : (.inl y : V ⊕ V) ∉ one r c := by rw [mem_inl]; omega
    have hA := h.move (x := .inl y) (y := .inl x) ((con_fl.mul hU).mul con_fl).transpose (by rw [mem_inl]; exact hx)
      (fun e => ny (mem_of_mem_erase e))
    refine key hA (α := 1) (β := 1) (by simp) ?_ ?_ ?_
    · generalize update (update r x (r x + 1)) y (r y - 1) = r' at rx ry rz ⊢
      ext (z | z)
      · by_cases h1 : z = x
        · subst h1; simp [mem_inl, rx, hx, hxy]
        by_cases h2 : z = y
        · subst h2; simp [mem_inl, hy, ry]
        · simp [mem_inl, rz z h1 h2, h1, h2]
      · simp [mem_inr]
    · rw [one_smul]
      refine hop_Em hxy U (fun hz => (h.local hz).1) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 2 := by rw [hσ, rx, hx]
      have oy : occ σ y = 1 := by rw [hσ, ry, hy]
      have ey : jn σ τ (.inl y) = lab σ y := rfl
      have e : ∀ d, σ (y, d) = false ↔ d = nt (lab σ y) := fun d => by
        rw [← Bool.not_eq_true, occ_one oy]; generalize lab σ y = u; fin_cases d <;> fin_cases u <;> simp [nt]
      simp only [occ_two ox, e, (h.upd ny _ _).1, ey, mul_fl, fl_mul, transpose_apply]
      rw [← sum_nt]
      simp [Finset.sum_ite_eq, nt_nt]
    · push_cast; rw [one_smul]
      refine hop_Em hxy 1 (fun hz => (h.local hz).2) hy1 fun σ τ hσ => ?_
      have ox : occ σ x = 2 := by rw [hσ, rx, hx]
      have oy : occ σ y = 1 := by rw [hσ, ry, hy]
      have ey : jn σ τ (.inl y) = lab σ y := rfl
      have e : ∀ d, σ (y, d) = false ↔ d = nt (lab σ y) := fun d => by
        rw [← Bool.not_eq_true, occ_one oy]; generalize lab σ y = u; fin_cases d <;> fin_cases u <;> simp [nt]
      simp only [occ_two ox, e, (h.upd ny _ _).2, ey]
      simp [Finset.sum_ite_eq, nt_nt, one_apply]

theorem Dom.hop {x y : V} (hxy : x ≠ y) {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : Con U)
    {A B : Matrix (V × Fin 2 → Bool) (V × Fin 2 → Bool) ℂ} (h : Dom A B) : Dom (hop x y U * A) (hop x y 1 * B) := by
  induction h with
  | zero => rw [mul_zero, mul_zero]; exact .zero
  | basic r c T W α β h hab => rw [mul_smul_comm, mul_smul_comm]; exact (hop_basic hxy hU h).smul α β hab
  | add _ _ h1 h2 => rw [mul_add, mul_add]; exact .add h1 h2
end TwoCopies
