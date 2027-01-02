import Heat.Signs3

/-!
# Symmetries of one group in a field of signs

`rel_exp`: a relabelling of the basis commutes with the exponential. `single_total`: the correlation of two single orbitals is `2 / M²` times that of the first
components of the total spins. Used: the orbitals of a vertex may be permuted; the exchange of up and down reverses `S²` and keeps `S¹`; the number of up spins is conserved.
-/

open Finset Matrix

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Heat

section Relabel
variable {m : Type} [Fintype m] [DecidableEq m]

theorem rel_exp (e : m ≃ m) (A : Matrix m m ℂ) : (NormedSpace.exp A).submatrix e e = NormedSpace.exp (A.submatrix e e) := by
  let F : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ := { toFun := fun X => X.submatrix e e, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h := exp_intertwine F (A.submatrix e e) A fun X => by change _ * X.submatrix e e = (A * X).submatrix e e; rw [submatrix_mul_equiv]
  have o : F 1 = 1 := submatrix_one_equiv e
  rw [o, mul_one] at h; exact h.symm
theorem rel_trace (e : m ≃ m) (A : Matrix m m ℂ) : (A.submatrix e e).trace = A.trace := by
  unfold Matrix.trace; exact Equiv.sum_comp e fun i => A i i
end Relabel

section Sites
variable {V s : Type} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

theorem rel_site (ε : V → s ≃ s) (y : V) (n : Matrix s s ℂ) : (site y n).submatrix (Equiv.piCongrRight ε) (Equiv.piCongrRight ε) = site y (n.submatrix (ε y) (ε y)) := by
  ext η ζ; rw [submatrix_apply]; unfold site
  refine if_congr ?_ rfl rfl
  refine forall_congr' fun z => imp_congr_right fun _ => ?_
  exact (ε z).injective.eq_iff

/-- Matrices at two different vertices commute. -/
theorem site_ne {x y : V} (h : x ≠ y) (A B : Matrix s s ℂ) : Commute (site x A) (site y B) := by
  change _ * _ = _ * _
  rw [site_ten, site_ten, ten_mul, ten_mul]; congr 1; funext z; rw [Pi.mul_apply, Pi.mul_apply]
  by_cases h1 : z = x
  · rw [if_pos h1, if_neg fun h2 => h (h1.symm.trans h2), Matrix.mul_one, Matrix.one_mul]
  · rw [if_neg h1, Matrix.mul_one, Matrix.one_mul]
end Sites

section Spins
variable {L M : ℕ} [NeZero L]

theorem rel_hop (ε : Vertex L → Sp M ≃ Sp M) (r : Vertex L → ℂ) (hr : ∀ x y, r x * r y = 1) (h1 : ∀ x, (spin₁ M).submatrix (ε x) (ε x) = spin₁ M)
    (h2 : ∀ x, (spin₂ M).submatrix (ε x) (ε x) = r x • spin₂ M) (g : Vertex L → Bool) (c : Bond 3 L → SignType) :
    (hop (spin₁ M) (spin₂ M) g c).submatrix (Equiv.piCongrRight ε) (Equiv.piCongrRight ε) = hop (spin₁ M) (spin₂ M) g c := by
  unfold hop
  have sub_sum : ∀ {E : Type} (S : Finset E) (F : E → Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ),
      (∑ e ∈ S, F e).submatrix (Equiv.piCongrRight ε) (Equiv.piCongrRight ε) = ∑ e ∈ S, (F e).submatrix (Equiv.piCongrRight ε) (Equiv.piCongrRight ε) := fun S F => by
    ext a b; rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]; rfl
  rw [sub_sum]; refine sum_congr rfl fun b _ => ?_
  rw [submatrix_smul, submatrix_add]
  simp only [Pi.smul_apply, Pi.add_apply]
  rw [← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight ε), ← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight ε), rel_site, rel_site, rel_site, rel_site, h1, h1, h2, h2, site_smul, site_smul,
    smul_mul_smul_comm, hr, one_smul]

/-- The exponential of the hops. -/
noncomputable def EE (s : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ :=
  NormedSpace.exp (((s : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) g c)

theorem rel_EE (ε : Vertex L → Sp M ≃ Sp M) (r : Vertex L → ℂ) (hr : ∀ x y, r x * r y = 1) (h1 : ∀ x, (spin₁ M).submatrix (ε x) (ε x) = spin₁ M)
    (h2 : ∀ x, (spin₂ M).submatrix (ε x) (ε x) = r x • spin₂ M) (s : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) :
    (EE (M := M) s g c).submatrix (Equiv.piCongrRight ε) (Equiv.piCongrRight ε) = EE s g c := by
  unfold EE; rw [rel_exp, submatrix_smul]; simp only [Pi.smul_apply]; rw [rel_hop ε r hr h1 h2]

/-! ### Permutations of the orbitals of one vertex -/

/-- A permutation of the orbitals as a relabelling. -/
def permE (π : Equiv.Perm (Fin M)) : Sp M ≃ Sp M := Equiv.arrowCongr π.symm (Equiv.refl Bool)

theorem perm_site (π : Equiv.Perm (Fin M)) (i : Fin M) (n : Matrix Bool Bool ℂ) : (site i n).submatrix (permE π) (permE π) = site (π i) n := by
  ext η ζ; rw [submatrix_apply]; unfold site
  have e : ∀ (η : Sp M) j, permE π η j = η (π j) := fun η j => rfl
  simp only [e]
  have hiff : (∀ y, y ≠ i → η (π y) = ζ (π y)) ↔ ∀ y, y ≠ π i → η y = ζ y := by
    refine ⟨fun h j hj => ?_, fun h j hj => h (π j) fun h' => hj (π.injective h')⟩
    have := h (π.symm j) fun h' => hj (by rw [← h', Equiv.apply_symm_apply])
    rwa [Equiv.apply_symm_apply] at this
  by_cases h : ∀ y, y ≠ π i → η y = ζ y
  · rw [if_pos (hiff.2 h), if_pos h]
  · rw [if_neg fun h' => h (hiff.1 h'), if_neg h]

theorem perm_total (π : Equiv.Perm (Fin M)) (n : Matrix Bool Bool ℂ) : (∑ i, site i n : Matrix (Sp M) (Sp M) ℂ).submatrix (permE π) (permE π) = ∑ i, site i n := by
  have : (∑ i, site i n : Matrix (Sp M) (Sp M) ℂ).submatrix (permE π) (permE π) = ∑ i, (site i n).submatrix (permE π) (permE π) := by
    ext a b; rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]; rfl
  rw [this]; simp only [perm_site]; exact Equiv.sum_comp π fun i => (site i n : Matrix (Sp M) (Sp M) ℂ)

/-- All orbitals of a vertex have the same correlations. -/
theorem orbital_sum (s : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) (x y : Vertex L) (hxy : x ≠ y) (n : Matrix Bool Bool ℂ) (B : Matrix (Sp M) (Sp M) ℂ) (i : Fin M) :
    (M : ℂ) * (site x (site i n) * (site y B * EE s g c)).trace = (site x (∑ i, site i n) * (site y B * EE s g c)).trace := by
  have key : ∀ j : Fin M, (site x (site j n) * (site y B * EE s g c)).trace = (site x (site i n) * (site y B * EE s g c)).trace := by
    intro j
    let ε : Vertex L → Sp M ≃ Sp M := fun z => if z = x then permE (Equiv.swap j i) else Equiv.refl _
    have e1 : ∀ z (N : Matrix Bool Bool ℂ), (∑ i, site i N : Matrix (Sp M) (Sp M) ℂ).submatrix (ε z) (ε z) = ∑ i, site i N := by
      intro z N; by_cases hz : z = x
      · simp only [ε, hz, if_true]; exact perm_total _ _
      · simp only [ε, hz, if_false]; rfl
    have hE := rel_EE ε (fun _ => 1) (fun _ _ => one_mul 1) (fun z => e1 z half₁) (fun z => by rw [one_smul]; exact e1 z half₂) s g c
    rw [← rel_trace (Equiv.piCongrRight ε) (site x (site j n) * (site y B * EE s g c)), ← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight ε),
      ← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight ε), hE, rel_site, rel_site]
    have h1 : (site j n : Matrix (Sp M) (Sp M) ℂ).submatrix (ε x) (ε x) = site i n := by
      simp only [ε, if_true]; rw [perm_site, Equiv.swap_apply_left]
    have h2 : B.submatrix (ε y) (ε y) = B := by simp only [ε, hxy.symm, if_false]; rfl
    rw [h1, h2]
  rw [site_sumA, sum_mul, trace_sum, sum_congr rfl fun j _ => key j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Up and down exchanged -/

/-- All spins of a vertex turned over. -/
def flipE (M : ℕ) : Sp M ≃ Sp M := (show Function.Involutive fun (η : Sp M) i => !η i from fun η => by funext i; simp).toPerm

theorem flip_site (i : Fin M) (n : Matrix Bool Bool ℂ) : (site i n).submatrix (flipE M) (flipE M) = site i (n.submatrix not not) := by
  ext η ζ; rw [submatrix_apply]; unfold site
  have e : ∀ (η : Sp M) j, flipE M η j = !η j := fun η j => rfl
  simp only [e, submatrix_apply, Bool.not_inj_iff]; congr

theorem flip_total (n : Matrix Bool Bool ℂ) (r : ℂ) (h : n.submatrix not not = r • n) : (∑ i, site i n : Matrix (Sp M) (Sp M) ℂ).submatrix (flipE M) (flipE M) = r • ∑ i, site i n := by
  have : (∑ i, site i n : Matrix (Sp M) (Sp M) ℂ).submatrix (flipE M) (flipE M) = ∑ i, (site i n).submatrix (flipE M) (flipE M) := by
    ext a b; rw [submatrix_apply, Matrix.sum_apply, Matrix.sum_apply]; rfl
  rw [this]; simp only [flip_site, h, site_smul, smul_sum]

theorem cross_zero (s : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) (x y : Vertex L) :
    (site x (spin₁ M) * (site y (spin₂ M) * EE s g c)).trace = 0 ∧ (site x (spin₂ M) * (site y (spin₁ M) * EE s g c)).trace = 0 := by
  have f1 : (spin₁ M).submatrix (flipE M) (flipE M) = spin₁ M := by
    have := flip_total (M := M) half₁ 1 (by ext a b; cases a <;> cases b <;> simp [half₁]); rwa [one_smul] at this
  have f2 : (spin₂ M).submatrix (flipE M) (flipE M) = (-1 : ℂ) • spin₂ M := flip_total (M := M) half₂ (-1) (by ext a b; cases a <;> cases b <;> simp [half₂])
  have hE := rel_EE (fun _ : Vertex L => flipE M) (fun _ => -1) (fun _ _ => by norm_num) (fun _ => f1) (fun _ => f2) s g c
  constructor
  · have := rel_trace (Equiv.piCongrRight fun _ : Vertex L => flipE M) (site x (spin₁ M) * (site y (spin₂ M) * EE s g c))
    rw [← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight fun _ : Vertex L => flipE M), ← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight fun _ : Vertex L => flipE M), hE, rel_site, rel_site,
      f1, f2, site_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul] at this
    linear_combination (-1 / 2 : ℂ) * this
  · have := rel_trace (Equiv.piCongrRight fun _ : Vertex L => flipE M) (site x (spin₂ M) * (site y (spin₁ M) * EE s g c))
    rw [← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight fun _ : Vertex L => flipE M), ← submatrix_mul_equiv _ _ _ (Equiv.piCongrRight fun _ : Vertex L => flipE M), hE, rel_site, rel_site,
      f1, f2, site_smul, Matrix.smul_mul, trace_smul, smul_eq_mul] at this
    linear_combination (-1 / 2 : ℂ) * this

/-! ### The number of up spins -/

/-- The projection onto up. -/
def nn1 : Matrix Bool Bool ℂ := fun a b => if a = true ∧ b = true then 1 else 0
/-- The number of up spins of a vertex. -/
def nup (M : ℕ) : Matrix (Sp M) (Sp M) ℂ := ∑ i, site i nn1

theorem nup_comm (n : Matrix Bool Bool ℂ) (r : ℂ) (h : nn1 * n = n * nn1 + r • n) : nup M * ∑ i, site i n = (∑ i, site i n) * nup M + r • ∑ i, site i n := by
  unfold nup; rw [sum_mul_sum, sum_mul_sum, sum_comm, smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : r • (site j n : Matrix (Sp M) (Sp M) ℂ) = ∑ i : Fin M, if i = j then r • site j n else 0 := by simp
  rw [e, ← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, site_mulA, site_mulA, h, site_add, site_smul]
  · rw [if_neg hij, add_zero, (site_ne hij _ _).eq]

theorem up_plus : nup M * (∑ i, site i (flm false)) = (∑ i, site i (flm false)) * nup M + (1 : ℂ) • ∑ i, site i (flm false) :=
  nup_comm _ 1 (by ext a b; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool]; cases a <;> cases b <;> simp [flm, nn1])
theorem up_minus : nup M * (∑ i, site i (flm true)) = (∑ i, site i (flm true)) * nup M + (-1 : ℂ) • ∑ i, site i (flm true) :=
  nup_comm _ (-1) (by ext a b; rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_bool, Fintype.sum_bool]; cases a <;> cases b <;> simp [flm, nn1])

/-- The number of all up spins. -/
def Nup (L M : ℕ) [NeZero L] : Matrix (Vertex L → Sp M) (Vertex L → Sp M) ℂ := ∑ x, site x (nup M)

theorem Nup_site (x : Vertex L) {A : Matrix (Sp M) (Sp M) ℂ} {r : ℂ} (h : nup M * A = A * nup M + r • A) : Nup L M * site x A = site x A * Nup L M + r • site x A := by
  unfold Nup; rw [sum_mul, mul_sum]
  have e : r • site x A = ∑ z : Vertex L, if z = x then r • site x A else 0 := by simp
  rw [e, ← sum_add_distrib]; refine sum_congr rfl fun z _ => ?_
  by_cases hz : z = x
  · subst hz; rw [if_pos rfl, site_mulA, site_mulA, h, site_add, site_smul]
  · rw [if_neg hz, add_zero, (site_ne hz _ _).eq]

theorem Nup_hop (g : Vertex L → Bool) (c : Bond 3 L → SignType) : Commute (Nup L M) (hop (spin₁ M) (spin₂ M) g c) := by
  unfold hop
  refine Commute.sum_right _ _ _ fun b _ => Commute.smul_right ?_ _
  have h := rai_low (M := M) b.1 (head b)
  have e : site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)
      = (2 : ℂ)⁻¹ • (site b.1 (∑ i, site i (flm false)) * site (head b) (∑ i, site i (flm true)) + site b.1 (∑ i, site i (flm true)) * site (head b) (∑ i : Fin M, site i (flm false))) := by
    rw [eq_inv_smul_iff₀ (by norm_num), ← h]
    simp only [site_sumA, sum_mul_sum, sum_add_distrib]
  rw [e]; refine Commute.smul_right ?_ _
  have two : ∀ (A B : Matrix (Sp M) (Sp M) ℂ) (r : ℂ), nup M * A = A * nup M + r • A → nup M * B = B * nup M + (-r) • B → Commute (Nup L M) (site b.1 A * site (head b) B) := by
    intro A B r hA hB
    change _ * _ = _ * _
    rw [← mul_assoc, Nup_site _ hA, add_mul, mul_assoc, Nup_site _ hB, mul_add, mul_assoc, Matrix.smul_mul, Matrix.mul_smul, neg_smul]; abel
  exact (two _ _ 1 up_plus up_minus).add_right (two _ _ (-1) up_minus (by rw [neg_neg]; exact up_plus))

theorem plus_plus (s : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) (x y : Vertex L) :
    (site x (∑ i, site i (flm false)) * (site y (∑ i : Fin M, site i (flm false)) * EE s g c)).trace = 0 := by
  set P := site x (∑ i : Fin M, site i (flm false)) with hP
  set Q := site y (∑ i : Fin M, site i (flm false)) with hQ
  set N := Nup L M
  have hE : Commute N (EE (M := M) s g c) := by
    unfold EE; exact ((Nup_hop g c).smul_right _).exp_right
  have h1 : N * P = P * N + (1 : ℂ) • P := Nup_site x up_plus
  have h2 : N * Q = Q * N + (1 : ℂ) • Q := Nup_site y up_plus
  have h3 : N * (P * (Q * EE s g c)) = P * (Q * EE s g c) * N + (2 : ℂ) • (P * (Q * EE s g c)) := by
    calc N * (P * (Q * EE s g c)) = (N * P) * (Q * EE s g c) := by rw [mul_assoc]
      _ = P * ((N * Q) * EE s g c) + P * (Q * EE s g c) := by rw [h1, one_smul]; noncomm_ring
      _ = P * (Q * (N * EE s g c)) + (2 : ℂ) • (P * (Q * EE s g c)) := by rw [h2, one_smul, two_smul]; noncomm_ring
      _ = _ := by rw [hE.eq]; noncomm_ring
  have h4 := congrArg Matrix.trace h3
  rw [trace_mul_comm, trace_add, trace_smul, smul_eq_mul] at h4
  have : 2 * (P * (Q * EE s g c)).trace = 0 := by linear_combination -h4
  simpa using this

/-- `⟨S² S²⟩ = ⟨S¹ S¹⟩`. -/
theorem two_eq_one (s : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) (x y : Vertex L) :
    (site x (spin₂ M) * (site y (spin₂ M) * EE s g c)).trace = (site x (spin₁ M) * (site y (spin₁ M) * EE s g c)).trace := by
  have h := plus_plus (M := M) s g c x y
  obtain ⟨z1, z2⟩ := cross_zero (M := M) s g c x y
  rw [raise_sum] at h
  simp only [site_add, site_smul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, z1, z2, mul_zero, add_zero, zero_add] at h
  have hI : Complex.I * (Complex.I * (site x (spin₂ M) * (site y (spin₂ M) * EE s g c)).trace) = -(site x (spin₂ M) * (site y (spin₂ M) * EE s g c)).trace := by
    rw [← mul_assoc, Complex.I_mul_I]; ring
  rw [hI] at h; linear_combination -h

/-- **Single orbitals and total spins.** -/
theorem single_total (s : ℝ) (g : Vertex L → Bool) (c : Bond 3 L → SignType) {x y : Vertex L} (hxy : x ≠ y) (i : Fin M) :
    (M : ℂ) ^ 2 * (site x (site i (flm false)) * (site y (site i (flm true)) * EE s g c)).trace = 2 * (site x (spin₁ M) * (site y (spin₁ M) * EE s g c)).trace := by
  have h1 := orbital_sum s g c x y hxy (flm false) (site i (flm true)) i
  have swap : ∀ A B : Matrix (Sp M) (Sp M) ℂ, (site x A * (site y B * EE s g c)).trace = (site y B * (site x A * EE s g c)).trace := by
    intro A B; rw [← mul_assoc, (site_ne hxy A B).eq, mul_assoc]
  have h2 := orbital_sum s g c y x hxy.symm (flm true) (∑ i, site i (flm false)) i
  rw [← swap, ← swap] at h2
  rw [sq, mul_assoc, h1, h2, raise_sum, lower_sum]
  obtain ⟨z1, z2⟩ := cross_zero (M := M) s g c x y
  have e : spin₁ M - Complex.I • spin₂ M = spin₁ M + (-Complex.I) • spin₂ M := by rw [neg_smul, sub_eq_add_neg]
  rw [e]
  simp only [site_add, site_smul, add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_add, trace_smul, smul_eq_mul, z1, z2, mul_zero, add_zero, zero_add, two_eq_one]
  have hI : Complex.I * (-Complex.I * (site x (spin₁ M) * (site y (spin₁ M) * EE s g c)).trace) = (site x (spin₁ M) * (site y (spin₁ M) * EE s g c)).trace := by
    rw [← mul_assoc]; simp
  first | (rw [hI]; ring) | (ring_nf; simp [Complex.I_sq]; ring)

end Spins
end Heat
