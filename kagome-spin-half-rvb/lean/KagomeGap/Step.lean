import KagomeGap.Two

/-! One step of the recursion (Proposition 6.4, step 2 of [HS]) for a frustration free Hamiltonian on a board of columns and rows.
`Pr s` is the projection onto the COMMON KERNEL of the terms in `s`, so nothing about the form of the ground states is used here. -/

namespace KagomeGap
open scoped InnerProductSpace

/-- finitely many projections, each in a rectangle of at most three columns and three rows; terms with a free column
or a free row between them commute -/
structure Sys (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (T : Type*) where
  P : T → E →L[ℂ] E
  proj : ∀ t, Proj (P t)
  c0 : T → ℕ
  c1 : T → ℕ
  r0 : T → ℕ
  r1 : T → ℕ
  col : ∀ t, c0 t ≤ c1 t ∧ c1 t ≤ c0 t + 2
  row : ∀ t, r0 t ≤ r1 t ∧ r1 t ≤ r0 t + 2
  comm : ∀ t u, c1 t + 2 ≤ c0 u ∨ r1 t + 2 ≤ r0 u → ∀ x, P t (P u x) = P u (P t x)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem commutes {A : E →L[ℂ] E} (hA : Proj A) (K : Submodule ℂ E) [K.HasOrthogonalProjection]
    (h : ∀ x ∈ K, A x ∈ K) (x : E) : K.starProjection (A x) = A (K.starProjection x) := by
  have hK := proj_star K
  have h1 : ∀ x, K.starProjection (A (K.starProjection x)) = A (K.starProjection x) := fun x =>
    Submodule.starProjection_eq_self_iff.2 (h _ (K.starProjection_apply_mem x))
  rw [← h1 x]
  refine ext_inner_right ℂ fun y => ?_
  rw [hK.symm, hA.symm, ← h1 y, ← hK.symm x, ← hA.symm, ← hK.symm]

namespace Sys
variable {T : Type*} (y : Sys E T)

/-- the common kernel of the terms in `s` -/
def ker (s : Finset T) : Submodule ℂ E where
  carrier := {x | ∀ t ∈ s, y.P t x = 0}
  add_mem' ha hb t ht := by rw [map_add, ha t ht, hb t ht, add_zero]
  zero_mem' t _ := map_zero _
  smul_mem' c x hx t ht := by rw [map_smul, hx t ht, smul_zero]

/-- the energy of the terms in `s` -/
def en (s : Finset T) (x : E) : ℝ := ∑ t ∈ s, ‖y.P t x‖ ^ 2

/-- `en` is the quadratic form of the sum of the terms -/
theorem en_eq (s : Finset T) (x : E) : y.en s x = (⟪x, (∑ t ∈ s, y.P t) x⟫_ℂ).re := by
  rw [en, ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun t _ => (y.proj t).norm_sq x

/-- rows and columns exchanged -/
def flip : Sys E T := ⟨y.P, y.proj, y.r0, y.r1, y.c0, y.c1, y.row, y.col, fun t u h => y.comm t u h.symm⟩

variable [FiniteDimensional ℂ E]

/-- the projection onto the ground states of `s` -/
noncomputable def Pr (s : Finset T) : E →L[ℂ] E := (y.ker s).starProjection

/-- all eigenvalues of `∑ t ∈ s, P t` but 0 are at least `g` -/
def Gap (g : ℝ) (s : Finset T) : Prop := ∀ x, g * (‖x‖ ^ 2 - ‖y.Pr s x‖ ^ 2) ≤ y.en s x

theorem pr_proj (s : Finset T) : Proj (y.Pr s) := proj_star _

theorem ker_mono {s t : Finset T} (h : s ⊆ t) : y.ker t ≤ y.ker s := fun _ hx u hu => hx u (h hu)

theorem pr_of_sub {s t : Finset T} (h : s ⊆ t) (x : E) : y.Pr s (y.Pr t x) = y.Pr t x :=
  Submodule.starProjection_eq_self_iff.2 (y.ker_mono h (Submodule.starProjection_apply_mem _ x))

theorem pr_mul {s t : Finset T} (h : s ⊆ t) : y.Pr s * y.Pr t = y.Pr t := by ext x; exact y.pr_of_sub h x

theorem mul_pr {s t : Finset T} (h : s ⊆ t) : y.Pr t * y.Pr s = y.Pr t := by
  ext x; exact (y.pr_proj s).left (y.pr_proj t) (y.pr_of_sub h) x

theorem pr_comm {s t : Finset T} (h : ∀ a ∈ s, ∀ b ∈ t, ∀ x, y.P a (y.P b x) = y.P b (y.P a x)) :
    y.Pr s * y.Pr t = y.Pr t * y.Pr s := by
  ext x
  refine commutes (y.pr_proj t) (y.ker s) (fun x hx a ha => ?_) x
  have e : y.Pr t (y.P a x) = y.P a (y.Pr t x) :=
    commutes (y.proj a) (y.ker t) (fun z hz b hb => by rw [← h a ha b hb, hz b hb, map_zero]) x
  rw [← e, hx a ha, map_zero]

theorem Gap.mono {y : Sys E T} {g g' : ℝ} {s : Finset T} (h : y.Gap g s) (l : g' ≤ g) : y.Gap g' s := fun x => by
  refine le_trans ?_ (h x)
  have := pow_le_pow_left₀ (norm_nonneg _) ((y.pr_proj s).norm_le x) 2
  exact mul_le_mul_of_nonneg_right l (by linarith)

/-- **One step**, for sets of terms: `X k` and `Y k` cover `S` and meet in `B k`; the `B k` are disjoint. -/
theorem step [DecidableEq T] {n : ℕ} (hn : 1 ≤ n) {S : Finset T} (X Y B : ℕ → Finset T) {g c : ℝ} (hg : 0 ≤ g)
    (un : ∀ k < n, X k ∪ Y k = S) (it : ∀ k < n, X k ∩ Y k = B k)
    (dj : ∀ k < n, ∀ l < n, k < l → Disjoint (B k) (B l))
    (gX : ∀ k < n, y.Gap g (X k)) (gY : ∀ k < n, y.Gap g (Y k))
    (hc : ∀ k < n, ‖y.Pr (X k) * y.Pr (Y k) - y.Pr S‖ ≤ c) :
    y.Gap (g * ((1 - c) / (1 + 1 / n))) S := by
  intro x
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have one : ∀ k ∈ Finset.range n, g * ((1 - c) * (‖x‖ ^ 2 - ‖y.Pr S x‖ ^ 2)) ≤ y.en S x + y.en (B k) x := by
    intro k hk
    have hk := Finset.mem_range.1 hk
    have sX : X k ⊆ S := un k hk ▸ Finset.subset_union_left
    have sY : Y k ⊆ S := un k hk ▸ Finset.subset_union_right
    have h := two (y.pr_proj (X k)) (y.pr_proj (Y k)) (y.pr_proj S) (y.pr_of_sub sX) (y.pr_of_sub sY) (hc k hk) x
    have e : y.en S x + y.en (B k) x = y.en (X k) x + y.en (Y k) x := by
      rw [← un k hk, ← it k hk]; exact Finset.sum_union_inter
    rw [e]
    have := mul_le_mul_of_nonneg_left h hg
    have a := gX k hk x
    have b := gY k hk x
    linarith
  have tot : ∑ k ∈ Finset.range n, y.en (B k) x ≤ y.en S x := by
    have d : (↑(Finset.range n) : Set ℕ).PairwiseDisjoint B := by
      intro k hk l hl hkl
      have hk := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      have hl := Finset.mem_range.1 (Finset.mem_coe.1 hl)
      rcases lt_or_gt_of_ne hkl with h | h
      · exact dj k hk l hl h
      · exact (dj l hl k hk h).symm
    have := Finset.sum_biUnion (f := fun t => ‖y.P t x‖ ^ 2) d
    unfold en
    rw [← this]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_) fun _ _ _ => by positivity
    obtain ⟨k, hk, hkt⟩ := Finset.mem_biUnion.1 ht
    have hk := Finset.mem_range.1 hk
    rw [← it k hk] at hkt
    exact un k hk ▸ Finset.mem_union_left _ (Finset.mem_inter.1 hkt).1
  have h := Finset.sum_le_sum one
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul] at h
  have f : g * ((1 - c) / (1 + 1 / (n : ℝ))) * (‖x‖ ^ 2 - ‖y.Pr S x‖ ^ 2) =
      n * (g * ((1 - c) * (‖x‖ ^ 2 - ‖y.Pr S x‖ ^ 2))) / (n + 1) := by field_simp
  rw [f, div_le_iff₀ (by positivity)]
  linarith

section Boxes
variable [Fintype T] [DecidableEq T]

/-- the terms in the columns `i .. i+a-1` and the rows `j .. j+b-1` -/
def terms (i a j b : ℕ) : Finset T :=
  Finset.univ.filter fun t => i ≤ y.c0 t ∧ y.c1 t < i + a ∧ j ≤ y.r0 t ∧ y.r1 t < j + b

omit [FiniteDimensional ℂ E] [DecidableEq T] in
theorem mem_terms {i a j b : ℕ} {t : T} :
    t ∈ y.terms i a j b ↔ i ≤ y.c0 t ∧ y.c1 t < i + a ∧ j ≤ y.r0 t ∧ y.r1 t < j + b := by simp [terms]

omit [FiniteDimensional ℂ E] [DecidableEq T] in
theorem flip_terms (i a j b : ℕ) : y.flip.terms j b i a = y.terms i a j b := by
  ext t; rw [mem_terms, mem_terms]; simp only [flip]; tauto

/-- the overlap of the first `q` columns and the columns from `l` on -/
noncomputable def ang (i a j b l q : ℕ) : ℝ :=
  ‖y.Pr (y.terms i q j b) * y.Pr (y.terms (i + l) (a - l) j b) - y.Pr (y.terms i a j b)‖

/-- **Long overlaps**: `n` blocks of `h` columns with one free column between them give `c ^ n`. -/
theorem long {i a j b h q : ℕ} {c : ℝ} (hq : q ≤ a) (hc : 0 ≤ c)
    (ov : ∀ l q, q ≤ a → l + h ≤ q → y.ang i a j b l q ≤ c) {n : ℕ} (hn : 1 ≤ n) :
    ∀ l, l + n * (h + 1) ≤ q + 1 → y.ang i a j b l q ≤ c ^ n := by
  induction n, hn using Nat.le_induction with
  | base => intro l hl; rw [pow_one]; exact ov l q hq (by omega)
  | succ n hn ih =>
    intro l hl
    have e : (n + 1) * (h + 1) = n * (h + 1) + (h + 1) := by ring
    have p : h + 1 ≤ n * (h + 1) := Nat.le_mul_of_pos_left _ hn
    have h1 := ov l (l + h) (by omega) le_rfl
    have h2 := ih (l + h + 1) (by omega)
    unfold ang at h1 h2 ⊢
    have sub : ∀ {i' a' i'' a''}, i'' ≤ i' → i' + a' ≤ i'' + a'' → y.terms i' a' j b ⊆ y.terms i'' a'' j b := by
      intro i' a' i'' a'' u v t ht
      rw [mem_terms] at ht ⊢; omega
    refine (multiply (Y₂ := y.Pr (y.terms (i + (l + h + 1)) (a - (l + h + 1)) j b)) (X₁ := y.Pr (y.terms i (l + h) j b))
      (y.pr_mul (sub (by omega) (by omega))) ?_ (y.mul_pr (sub (by omega) (by omega)))
      (y.mul_pr (sub (by omega) (by omega))) (y.mul_pr (sub (by omega) (by omega)))
      (y.pr_mul (sub (by omega) (by omega))) (y.pr_mul (sub (by omega) (by omega))) (y.pr_mul subset_rfl)).trans ?_
    · refine (y.pr_comm fun s hs t ht x => ?_).symm
      rw [mem_terms] at hs ht
      exact y.comm s t (Or.inl (by omega)) x
    · rw [pow_succ]
      exact mul_le_mul h2 h1 (norm_nonneg _) (pow_nonneg hc n)

/-- **The recursion**, columns: `s` ways to divide `L` columns into two overlapping parts. -/
theorem recur {i L j b p h s n h₀ : ℕ} {g c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) (hs : 1 ≤ s) (hh : 2 ≤ h) (hL : p + s * h ≤ L)
    (hn : 1 ≤ n) (hb : n * (h₀ + 1) ≤ h + 1)
    (ov : ∀ l q, q ≤ L → l + h₀ ≤ q → y.ang i L j b l q ≤ c)
    (gX : ∀ k < s, y.Gap g (y.terms i (p + k * h + h) j b))
    (gY : ∀ k < s, y.Gap g (y.terms (i + (p + k * h)) (L - (p + k * h)) j b)) :
    y.Gap (g * ((1 - c ^ n) / (1 + 1 / s))) (y.terms i L j b) := by
  have top : ∀ k < s, k * h + h ≤ s * h := fun k hk => by
    calc k * h + h = (k + 1) * h := by ring
      _ ≤ s * h := Nat.mul_le_mul_right h hk
  refine y.step hs (fun k => y.terms i (p + k * h + h) j b) (fun k => y.terms (i + (p + k * h)) (L - (p + k * h)) j b)
    (fun k => y.terms (i + (p + k * h)) h j b) hg ?_ ?_ ?_ gX gY ?_
  · intro k hk
    have := top k hk
    ext t
    rw [Finset.mem_union, mem_terms, mem_terms, mem_terms]
    have := y.col t
    omega
  · intro k hk
    have := top k hk
    ext t
    rw [Finset.mem_inter, mem_terms, mem_terms, mem_terms]
    have := y.col t
    omega
  · intro k hk l hl hkl
    have : k * h + h ≤ l * h := by
      calc k * h + h = (k + 1) * h := by ring
        _ ≤ l * h := Nat.mul_le_mul_right h hkl
    rw [Finset.disjoint_left]
    intro t h1 h2
    rw [mem_terms] at h1 h2
    have := y.col t
    omega
  · intro k hk
    have := top k hk
    exact y.long (q := p + k * h + h) (by omega) hc ov hn (p + k * h) (by omega)
end Boxes
end Sys
end KagomeGap
