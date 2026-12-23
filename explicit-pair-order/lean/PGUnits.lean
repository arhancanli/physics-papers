import PGTextbook

/-!
# Tools for concrete blocks

`EE a b` is `c_a* c_b`.  A renaming is a permutation `π` of the modes with signs `ε`: `c_a → ε_a c_{π a}`.  `SelfDual`, symmetry, conservation of the number and
commutation are shown for the elementary operators and are stable under sums, multiples and products.
-/

open GD Matrix Finset

noncomputable section

namespace PG

variable {A : Type} [Fintype A] [LinearOrder A]

/-- `c_a* c_b`. -/
def EE (a b : A) : Bil A := FreeAlgebra.ι ℝ ((a, true), (b, false))

/-- The number operator of the block. -/
def NN : Bil A := ∑ a : A, EE a a

omit [Fintype A] [LinearOrder A] in
theorem evB_EE {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡) (a b : A) : evB c d (EE a b) = d a * c b := by
  unfold evB EE; rw [FreeAlgebra.lift_ι_apply]; simp

omit [LinearOrder A] in
theorem evB_NN {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡) : evB c d (NN : Bil A) = ∑ a, d a * c a := by
  unfold NN; rw [map_sum]; exact sum_congr rfl fun a _ => evB_EE c d a a

section Rel
variable {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] {c d : A → 𝓡}
omit [Fintype A]

theorem _root_.GD.CAR.sq_d (h : CAR c d) (a : A) : d a * d a = 0 := by
  have h1 : (2 : ℝ) • (d a * d a) = 0 := by rw [two_smul]; exact h.dd a a
  exact (smul_eq_zero_iff_right (two_ne_zero)).1 h1

theorem _root_.GD.CAR.sq_c (h : CAR c d) (a : A) : c a * c a = 0 := by
  have h1 : (2 : ℝ) • (c a * c a) = 0 := by rw [two_smul]; exact h.cc a a
  exact (smul_eq_zero_iff_right (two_ne_zero)).1 h1

theorem _root_.GD.CAR.cd' (h : CAR c d) (a b : A) : c a * d b = (if a = b then 1 else 0) - d b * c a := eq_sub_of_add_eq (h.cd a b)

theorem _root_.GD.CAR.n_d (h : CAR c d) (f a : A) : d f * c f * d a = d a * (d f * c f) + if f = a then d a else 0 := by
  have h2 : d f * d a = - (d a * d f) := eq_neg_of_add_eq_zero_left (h.dd _ _)
  rw [mul_assoc, h.cd', mul_sub, ← mul_assoc, h2, neg_mul, sub_neg_eq_add, mul_assoc, add_comm]
  congr 1
  split_ifs with hf
  · rw [hf, mul_one]
  · rw [mul_zero]

theorem _root_.GD.CAR.n_c (h : CAR c d) (f a : A) : d f * c f * c a = c a * (d f * c f) - if f = a then c a else 0 := by
  have h2 : c f * c a = - (c a * c f) := eq_neg_of_add_eq_zero_left (h.cc _ _)
  have h3 : d f * c a = (if a = f then 1 else 0) - c a * d f := by rw [h.cd']; abel
  rw [mul_assoc, h2, mul_neg, ← mul_assoc, h3, sub_mul, neg_sub, mul_assoc]
  congr 1
  by_cases hf : f = a
  · rw [ite_eq_left hf, ite_eq_left hf.symm, one_mul, hf]
  · rw [ite_eq_right hf, ite_eq_right (Ne.symm hf), zero_mul]

/-- `n_f` against `c_a* c_b`. -/
theorem _root_.GD.CAR.n_E (h : CAR c d) (f a b : A) :
    d f * c f * (d a * c b) = d a * c b * (d f * c f) + ((if f = a then d a * c b else 0) - if f = b then d a * c b else 0) := by
  rw [← mul_assoc, h.n_d, add_mul, mul_assoc (d a), h.n_c, mul_sub, ite_mul, zero_mul, mul_ite, mul_zero, mul_assoc (d a) (c b)]
  abel

theorem _root_.GD.CAR.n_n (h : CAR c d) (a b : A) : Commute (d a * c a) (d b * c b) := by
  show d a * c a * (d b * c b) = d b * c b * (d a * c a)
  rw [h.n_E, sub_self, add_zero]

theorem _root_.GD.CAR.n_idem (h : CAR c d) (a : A) : d a * c a * (d a * c a) = d a * c a := by
  rw [← mul_assoc, mul_assoc (d a), h.cd', ite_eq_left rfl, mul_sub, mul_one, ← mul_assoc, h.sq_d, zero_mul, sub_zero]

end Rel

/-! ## Commutation of block operators in every representation -/

def ComP (X Y : Bil A) : Prop := ∀ (𝓡 : Type) [Ring 𝓡] [Algebra ℝ 𝓡] (c d : A → 𝓡), CAR c d → Commute (evB c d X) (evB c d Y)

namespace ComP
omit [Fintype A]
variable {X Y Z : Bil A}
theorem symm (h : ComP X Y) : ComP Y X := fun 𝓡 _ _ c d hc => (h 𝓡 c d hc).symm
theorem add (h : ComP X Y) (h' : ComP X Z) : ComP X (Y + Z) := fun 𝓡 _ _ c d hc => by rw [map_add]; exact (h 𝓡 c d hc).add_right (h' 𝓡 c d hc)
theorem sub (h : ComP X Y) (h' : ComP X Z) : ComP X (Y - Z) := fun 𝓡 _ _ c d hc => by rw [map_sub]; exact (h 𝓡 c d hc).sub_right (h' 𝓡 c d hc)
theorem mul (h : ComP X Y) (h' : ComP X Z) : ComP X (Y * Z) := fun 𝓡 _ _ c d hc => by rw [map_mul]; exact (h 𝓡 c d hc).mul_right (h' 𝓡 c d hc)
theorem smul (r : ℝ) (h : ComP X Y) : ComP X (r • Y) := fun 𝓡 _ _ c d hc => by rw [map_smul]; exact (h 𝓡 c d hc).smul_right r
theorem one : ComP X 1 := fun 𝓡 _ _ c d _ => by rw [map_one]; exact Commute.one_right _
theorem neg (h : ComP X Y) : ComP X (-Y) := fun 𝓡 _ _ c d hc => by rw [map_neg]; exact (h 𝓡 c d hc).neg_right
theorem sum {ι : Type} (s : Finset ι) (F : ι → Bil A) (h : ∀ i ∈ s, ComP X (F i)) : ComP X (∑ i ∈ s, F i) := fun 𝓡 _ _ c d hc => by
  rw [map_sum]; exact Commute.sum_right _ _ _ fun i hi => h i hi 𝓡 c d hc
theorem listProd (l : List (Bil A)) (h : ∀ Y ∈ l, ComP X Y) : ComP X l.prod := by
  induction l with
  | nil => exact one
  | cons a l ih => rw [List.prod_cons]; exact (h a (by simp)).mul (ih fun Y hY => h Y (by simp [hY]))
theorem nn (a b : A) : ComP (EE a a) (EE b b) := fun 𝓡 _ _ c d hc => by rw [evB_EE, evB_EE]; exact hc.n_n a b
end ComP

/-- The number commutes with `c_a* c_b`. -/
theorem ComP.NN_EE (a b : A) : ComP (NN : Bil A) (EE a b) := fun 𝓡 _ _ c d hc => by
  rw [evB_NN, evB_EE]
  show (∑ f, d f * c f) * (d a * c b) = d a * c b * ∑ f, d f * c f
  rw [sum_mul, mul_sum]
  simp only [hc.n_E, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, sub_self, add_zero]

/-! ## Symmetric block operators -/

def SymP (Y : Bil A) : Prop := ∀ (m : Type) [Fintype m] [DecidableEq m] (c : A → Matrix m m ℝ), CAR c (fun a => (c a)ᵀ) → (evB c (fun a => (c a)ᵀ) Y).IsSymm

namespace SymP
omit [Fintype A]
variable {X Y : Bil A}
theorem add (h : SymP X) (h' : SymP Y) : SymP (X + Y) := fun m _ _ c hc => by rw [map_add]; exact (h m c hc).add (h' m c hc)
theorem sub (h : SymP X) (h' : SymP Y) : SymP (X - Y) := fun m _ _ c hc => by rw [map_sub]; exact (h m c hc).sub (h' m c hc)
theorem smul (r : ℝ) (h : SymP X) : SymP (r • X) := fun m _ _ c hc => by rw [map_smul]; exact (h m c hc).smul r
theorem neg (h : SymP X) : SymP (-X) := fun m _ _ c hc => by rw [map_neg]; exact (h m c hc).neg
theorem one : SymP (1 : Bil A) := fun m _ _ c _ => by rw [map_one]; exact isSymm_one
theorem sum {ι : Type} (s : Finset ι) (F : ι → Bil A) (h : ∀ i ∈ s, SymP (F i)) : SymP (∑ i ∈ s, F i) := fun m _ _ c hc => by
  rw [map_sum, Matrix.IsSymm, transpose_sum]; exact sum_congr rfl fun i hi => h i hi m c hc
theorem mul (h : SymP X) (h' : SymP Y) (hXY : ComP X Y) : SymP (X * Y) := fun m _ _ c hc => by
  rw [map_mul, Matrix.IsSymm, transpose_mul, (h m c hc).eq, (h' m c hc).eq, (hXY _ _ _ hc).eq]
theorem hop (a b : A) : SymP (EE a b + EE b a) := fun m _ _ c hc => by
  rw [map_add, evB_EE, evB_EE, Matrix.IsSymm, transpose_add, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, add_comm]
theorem nn (a : A) : SymP (EE a a) := fun m _ _ c hc => by
  rw [evB_EE, Matrix.IsSymm, transpose_mul, transpose_transpose]
end SymP

/-! ## Renaming by a permutation with signs -/

/-- `c_a → ε_a c_{π a}`. -/
def sperm (π : A ≃ A) (ε : A → ℝ) : Matrix A A ℝ := fun a b => if π a = b then ε a else 0

theorem sperm_orth (π : A ≃ A) {ε : A → ℝ} (hε : ∀ a, ε a * ε a = 1) : sperm π ε * (sperm π ε)ᵀ = 1 := by
  ext a b
  rw [mul_apply, one_apply]
  simp only [transpose_apply, sperm, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  by_cases h : a = b
  · subst h; simp [hε]
  · have : π b ≠ π a := fun h' => h (π.injective h').symm
    simp [h, this]

theorem ren_sperm {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] (π : A ≃ A) (ε : A → ℝ) (c : A → 𝓡) (a : A) : ren (sperm π ε) c a = ε a • c (π a) := by
  unfold ren sperm; simp [ite_smul]

namespace SelfDual
variable {R : Matrix A A ℝ} {e : A → ℝ} {X Y : Bil A}
theorem add (h : SelfDual R e X) (h' : SelfDual R e Y) : SelfDual R e (X + Y) := fun 𝓡 _ _ c d hc => by
  rw [map_add, map_add, map_add, h 𝓡 c d hc, h' 𝓡 c d hc]
theorem sub (h : SelfDual R e X) (h' : SelfDual R e Y) : SelfDual R e (X - Y) := fun 𝓡 _ _ c d hc => by
  rw [map_sub, map_sub, map_sub, h 𝓡 c d hc, h' 𝓡 c d hc]
theorem mul (h : SelfDual R e X) (h' : SelfDual R e Y) : SelfDual R e (X * Y) := fun 𝓡 _ _ c d hc => by
  rw [map_mul, map_mul, map_mul, h 𝓡 c d hc, h' 𝓡 c d hc]
theorem smul (r : ℝ) (h : SelfDual R e X) : SelfDual R e (r • X) := fun 𝓡 _ _ c d hc => by
  rw [map_smul, map_smul, map_smul, h 𝓡 c d hc]
theorem one : SelfDual R e (1 : Bil A) := fun 𝓡 _ _ c d _ => by rw [map_one, map_one, map_one]
theorem sum {ι : Type} (s : Finset ι) (F : ι → Bil A) (h : ∀ i ∈ s, SelfDual R e (F i)) : SelfDual R e (∑ i ∈ s, F i) := fun 𝓡 _ _ c d hc => by
  rw [map_sum, map_sum, map_sum]; exact sum_congr rfl fun i hi => h i hi 𝓡 c d hc
theorem listProd (l : List (Bil A)) (h : ∀ Y ∈ l, SelfDual R e Y) : SelfDual R e l.prod := by
  induction l with
  | nil => exact one
  | cons a l ih => rw [List.prod_cons]; exact (h a (by simp)).mul (ih fun Y hY => h Y (by simp [hY]))
end SelfDual

section Dual
variable {𝓡 : Type} [Ring 𝓡] [Algebra ℝ 𝓡] {c d : A → 𝓡} (π : A ≃ A) (ε : A → ℝ)

/-- The particle-hole image of `c_a* c_b` in the renamed modes. -/
theorem dual_EE (a b : A) : evB (ren (sperm π ε) c) (ren (sperm π ε) d) (bet (fun _ => 1) (EE a b)) = (ε a * ε b) • (c (π a) * d (π b)) := by
  have h1 : bet (fun _ : A => (1 : ℝ)) (EE a b) = FreeAlgebra.ι ℝ ((a, false), (b, true)) := by
    unfold bet EE; rw [FreeAlgebra.lift_ι_apply]; simp [bs]
  rw [h1]
  unfold evB; rw [FreeAlgebra.lift_ι_apply]
  simp only [Bool.false_eq_true, ite_false, ite_true, ren_sperm]
  rw [smul_mul_smul_comm]

theorem dual_hop (h : CAR c d) {a b : A} (hab : a ≠ b) :
    evB (ren (sperm π ε) c) (ren (sperm π ε) d) (bet (fun _ => 1) (EE a b + EE b a))
      = -((ε a * ε b) • (d (π a) * c (π b) + d (π b) * c (π a))) := by
  have h1 : π a ≠ π b := fun h' => hab (π.injective h')
  rw [map_add, map_add, dual_EE, dual_EE, h.cd', h.cd', ite_eq_right h1, ite_eq_right h1.symm, mul_comm (ε b), smul_sub, smul_sub, smul_add]
  simp only [smul_zero]; abel

theorem dual_n (h : CAR c d) (hε : ∀ a, ε a * ε a = 1) (a : A) :
    evB (ren (sperm π ε) c) (ren (sperm π ε) d) (bet (fun _ => 1) (EE a a)) = 1 - d (π a) * c (π a) := by
  rw [dual_EE, hε, one_smul, h.cd', ite_eq_left rfl]

end Dual

/-- A block without a constraint: `q = 1`. -/
theorem Good.of_one {σ : Type} {κ : Bil A} (h1 : SymP κ) (h2 : ComP NN κ) (ω : σ → A → ℝ) : Good κ 1 ω where
  κ_symm := h1
  q_symm := SymP.one
  κ_num 𝓡 _ _ c d hc := by rw [← evB_NN]; exact h2 𝓡 c d hc
  q_num 𝓡 _ _ c d _ := by rw [map_one]; exact Commute.one_right _
  q_idem 𝓡 _ _ c d _ := by rw [map_one, mul_one]
  q_κ 𝓡 _ _ c d _ := by rw [map_one]; exact Commute.one_left _
  q_orb 𝓡 _ _ c d _ s := by rw [map_one]; exact ⟨Commute.one_left _, Commute.one_left _⟩

theorem Clit_one {d : ℕ} {n : Fin d → ℕ} [∀ μ, NeZero (n μ)] : (Clit (1 : Bil A) : FM n A) = 1 := by
  unfold Clit
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨B, _, rfl⟩ := List.mem_map.1 hx
  exact map_one _

end PG
