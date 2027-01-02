import Heat.Sector
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The thermal trace of the electrons as a sum of traces of matrices

`exp_intertwine`: if `x F(m) = F(k m)` for all `m`, then `exp x F(1) = F(exp k)`. `hopC g v j`: the matrix of `T_l + T_l⁺`. `trace_exp`, `trace_pair`: the trace of
`e^{-H/T}` and of `e^{-H/T} q_x⁺ q_y`, `x ≠ y`, as sums over the sets `g` of good vertices. On a broken vertex `q` changes the number of electrons, which the rest
conserves; therefore broken vertices do not contribute to the second trace (`pair_zero_right`, `pair_zero_left`).
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

namespace Heat
open Slot

theorem exp_intertwine {A B : Type} [NormedRing A] [NormedAlgebra ℂ A] [FiniteDimensional ℂ A] [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]
    (F : A →ₗ[ℂ] B) (x : B) (k : A) (h : ∀ m, x * F m = F (k * m)) : NormedSpace.exp x * F 1 = F (NormedSpace.exp k) := by
  haveI : CompleteSpace A := FiniteDimensional.complete ℂ A
  have hp : ∀ n : ℕ, x ^ n * F 1 = F (k ^ n) := by
    intro n; induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]
    | succ n ih => rw [pow_succ', mul_assoc, ih, h, pow_succ']
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) x).mul_right (F 1)
  have h2 : HasSum (fun n : ℕ => F (((n.factorial : ℂ)⁻¹) • k ^ n)) (F (NormedSpace.exp k)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) k).mapL (LinearMap.toContinuousLinearMap F)
  have e : (fun n : ℕ => ((n.factorial : ℂ)⁻¹ • x ^ n) * F 1) = fun n : ℕ => F (((n.factorial : ℂ)⁻¹) • k ^ n) := by
    funext n; rw [smul_mul_assoc, hp, map_smul]
  rw [e] at h1; exact h1.unique h2

/-- A multiple of the identity in the exponent. -/
theorem exp_scalar_add {m : Type} [Fintype m] [DecidableEq m] (r : ℝ) (B : Matrix m m ℂ) :
    NormedSpace.exp (((r : ℝ) : ℂ) • (1 : Matrix m m ℂ) + B) = ((Real.exp r : ℝ) : ℂ) • NormedSpace.exp B := by
  let F : ℂ →ₗ[ℂ] Matrix m m ℂ := { toFun := fun z => z • 1, map_add' := fun z w => add_smul _ _ _, map_smul' := fun z w => by simp [smul_smul] }
  have h := exp_intertwine F (((r : ℝ) : ℂ) • (1 : Matrix m m ℂ)) ((r : ℝ) : ℂ) fun z => by
    change ((r : ℂ) • (1 : Matrix m m ℂ)) * (z • 1) = ((r : ℂ) * z) • 1; rw [smul_mul_smul_comm, Matrix.one_mul]
  have o : F 1 = 1 := one_smul _ _
  rw [o, mul_one] at h
  refine (Matrix.exp_add_of_commute _ _ ((Commute.one_left B).smul_left _)).trans ?_
  have h' : NormedSpace.exp (((r : ℝ) : ℂ) • (1 : Matrix m m ℂ)) = ((Real.exp r : ℝ) : ℂ) • 1 := by
    refine h.trans ?_; rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]; rfl
  rw [h', Matrix.smul_mul, Matrix.one_mul]

/-- The exponential of a real diagonal matrix. -/
theorem exp_diag {m : Type} [Fintype m] [DecidableEq m] (r : m → ℝ) :
    NormedSpace.exp (Matrix.diagonal fun i => ((r i : ℝ) : ℂ)) = Matrix.diagonal fun i => ((Real.exp (r i) : ℝ) : ℂ) := by
  have key : ∀ i : m, NormedSpace.exp (Matrix.diagonal fun i => ((r i : ℝ) : ℂ)) * Matrix.single i i (1 : ℂ) = ((Real.exp (r i) : ℝ) : ℂ) • Matrix.single i i (1 : ℂ) := by
    intro i
    let F : ℂ →ₗ[ℂ] Matrix m m ℂ := { toFun := fun z => z • Matrix.single i i 1, map_add' := fun z w => add_smul _ _ _, map_smul' := fun z w => by simp [smul_smul] }
    have h := exp_intertwine F (Matrix.diagonal fun i => ((r i : ℝ) : ℂ)) ((r i : ℝ) : ℂ) fun z => by
      change _ * (z • Matrix.single i i (1 : ℂ)) = ((r i : ℂ) * z) • Matrix.single i i (1 : ℂ)
      ext a b; rw [Matrix.diagonal_mul, Matrix.smul_apply, Matrix.smul_apply, Matrix.single_apply]
      by_cases h : i = a ∧ i = b
      · rw [if_pos h, ← h.1]; simp
      · rw [if_neg h]; simp
    have o : F 1 = Matrix.single i i 1 := one_smul _ _
    rw [o] at h; refine h.trans ?_; rw [← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]; rfl
  have s1 : ∑ i : m, Matrix.single i i (1 : ℂ) = 1 := by
    ext a b; rw [Matrix.sum_apply, Matrix.one_apply]; simp only [Matrix.single_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]; exact sum_eq_zero fun i _ => if_neg fun h => hab (h.1.symm.trans h.2)
  rw [← Matrix.mul_one (NormedSpace.exp _), ← s1, mul_sum]; simp only [key]
  ext a b; rw [Matrix.sum_apply, Matrix.diagonal_apply]; simp only [Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
  by_cases hab : a = b
  · subst hab; simp
  · rw [if_neg hab]; exact sum_eq_zero fun i _ => by rw [if_neg fun h => hab (h.1.symm.trans h.2), mul_zero]

/-- Toggles the orbitals `o`, `e` on the sets with the property `P`. -/
def tg {M : ℕ} (P : Finset (Slot M) → Prop) [DecidablePred P] (o e : Slot M) : Matrix (Cf M) (Cf M) ℂ := fun a' a => if P a.1 ∧ a'.1 = a.1 ∆ {o, e} then 1 else 0

section Main
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {M L : ℕ} [NeZero L]

/-- One electron enters the orbital `i` of the group `f` and the electron at the near end of the edge leaves (`ε`) or comes (`¬ ε`). -/
def rai (f : Bool) (i : Fin M) (j : Fin 3) (ε : Bool) : Matrix (Cf M) (Cf M) ℂ := tg (fun A => orb f i ∉ A ∧ decide (fwd j ∈ A) = ε) (orb f i) (fwd j)
/-- One electron leaves the orbital `i` of the group `f`; the same at the far end of the edge. -/
def low (f : Bool) (i : Fin M) (j : Fin 3) (ε : Bool) : Matrix (Cf M) (Cf M) ℂ := tg (fun B => orb f i ∈ B ∧ decide (bwd j ∈ B) = !ε) (orb f i) (bwd j)
/-- The matrix of `T_l + T_l⁺`. -/
noncomputable def hopC (g : Vertex L → Bool) (v : Vertex L) (j : Fin 3) : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ :=
  ∑ f : Bool, ∑ i : Fin M, ∑ i' : Fin M, ∑ ε : Bool, (site v (gm (rai f i j ε) (g v)) * site (v + unit j) (gm (low f i' j ε) (g (v + unit j)))
    + site v (gm (rai f i j ε).conjTranspose (g v)) * site (v + unit j) (gm (low f i' j ε).conjTranspose (g (v + unit j))))
/-- The number of broken vertices. -/
noncomputable def br (g : Vertex L → Bool) : ℝ := ∑ v, if g v = true then 0 else 1
/-- The removal of the pair on the first orbitals of the two groups. -/
def qq [NeZero M] : Matrix (Cf M) (Cf M) ℂ := tg (fun A => orb false 0 ∈ A ∧ orb true 0 ∈ A) (orb false 0) (orb true 0)

variable {c : Orb M L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
include he

theorem op_tg (v : Vertex L) (P : Finset (Slot M) → Prop) [DecidablePred P] {o e : Slot M} (hoe : o ≠ e) :
    op c v (tg P o e) = ∑ A ∈ evens M, if P A then swap c v (A ∆ {o, e}) A else 0 := by
  unfold op; rw [sum_comm, ← sum_coe_sort (evens M) fun A : Finset (Slot M) => (if P A then swap c v (A ∆ {o, e}) A else (0 : H →L[ℂ] H))]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_eq_single (⟨a.1 ∆ {o, e}, toggle_even a.1 a.2 o e hoe⟩ : Cf M) (fun a' _ h => ?_) (by simp)]
  · unfold tg; by_cases h : P a.1
    · rw [if_pos ⟨h, rfl⟩, if_pos h, one_smul, ee_swap he]
    · rw [if_neg fun e => h e.1, if_neg h, zero_smul]
  · unfold tg; rw [if_neg fun e => h (Subtype.ext e.2), zero_smul]

theorem move_eq (v : Vertex L) (j : Fin 3) : move c v j = ∑ f : Bool, ∑ i : Fin M, ∑ i' : Fin M, ∑ ε : Bool,
    op c v (rai f i j ε) * op c (v + unit j) (low f i' j ε) := by
  unfold move
  refine sum_congr rfl fun f _ => sum_congr rfl fun i _ => sum_congr rfl fun i' _ => ?_
  have e1 : ∀ ε, op c v (rai f i j ε) = _ := fun ε => op_tg he v _ (by simp : orb f i ≠ fwd j)
  have e2 : ∀ ε, op c (v + unit j) (low f i' j ε) = _ := fun ε => op_tg he (v + unit j) _ (by simp : orb f i' ≠ bwd j)
  simp only [e1, e2, sum_mul_sum]
  symm
  rw [sum_comm]; refine sum_congr rfl fun A _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun B _ => ?_
  rw [Fintype.sum_bool]
  by_cases h1 : orb f i ∈ A <;> by_cases h2 : orb f i' ∈ B <;> by_cases h3 : fwd j ∈ A <;> by_cases h4 : bwd j ∈ B <;> simp [h1, h2, h3, h4]

variable (hL : ∀ (v : Vertex L) (j : Fin 3), v ≠ v + unit j)
include hL

theorem act_move (g : Vertex L → Bool) (v : Vertex L) (j : Fin 3) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    (move c v j + star (move c v j)) * Φ c g m = Φ c g (hopC g v j * m) := by
  have hs : star (move c v j) = ∑ f : Bool, ∑ i : Fin M, ∑ i' : Fin M, ∑ ε : Bool,
      op c v (rai f i j ε).conjTranspose * op c (v + unit j) (low f i' j ε).conjTranspose := by
    rw [move_eq he]; simp only [star_sum]
    refine sum_congr rfl fun f _ => sum_congr rfl fun i _ => sum_congr rfl fun i' _ => sum_congr rfl fun ε _ => ?_
    rw [star_mul, op_star he, op_star he, ((on_op he (v + unit j) _).comm (on_op he v _) (at_disj (hL v j).symm)).eq]
  rw [hs, move_eq he]; unfold hopC
  simp only [← sum_add_distrib, sum_mul, map_sum, add_mul, map_add, mul_assoc, act he]

/-- The matrix of the Hamiltonian with `K = 0`. -/
theorem act_ham (J t : ℝ) (g : Vertex L → Bool) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    ham c J 0 t * Φ c g m = Φ c g ((((J * br g : ℝ) : ℂ) • (1 : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) - (t : ℂ) • ∑ v, ∑ j, hopC g v j) * m) := by
  have h1 : (∑ v, (1 - good c v)) * Φ c g m = ((br g : ℝ) : ℂ) • Φ c g m := by
    rw [sum_mul]; simp only [act_broken he]; rw [← sum_smul]; congr 1; unfold br; push_cast
    exact sum_congr rfl fun v _ => by split_ifs <;> simp
  have h2 : (∑ v, ∑ j, (move c v j + star (move c v j))) * Φ c g m = Φ c g ((∑ v, ∑ j, hopC g v j) * m) := by
    simp only [sum_mul, act_move he hL, map_sum]
  unfold ham
  rw [zero_div, Complex.ofReal_zero, zero_smul, sub_zero, sub_mul, smul_mul_assoc, smul_mul_assoc, h1, h2, Matrix.sub_mul, map_sub, Matrix.smul_mul, Matrix.smul_mul,
    map_smul, map_smul, Matrix.one_mul, smul_smul]
  push_cast; rfl

/-- The exponential of the Hamiltonian in the sector `g`. -/
theorem exp_ham (J t T : ℝ) (g : Vertex L → Bool) : NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t) * Φ c g 1
    = ((Real.exp (-(J * br g / T)) : ℝ) : ℂ) • Φ c g (NormedSpace.exp (((t / T : ℝ) : ℂ) • ∑ v, ∑ j, hopC g v j)) := by
  set K := ∑ v : Vertex L, ∑ j, hopC (M := M) g v j
  have h := exp_intertwine (Φ c g) (-((1 / T : ℝ) : ℂ) • ham c J 0 t) (((-(J * br g / T) : ℝ) : ℂ) • (1 : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) + ((t / T : ℝ) : ℂ) • K) fun m => by
    rw [smul_mul_assoc, act_ham he hL, ← map_smul, ← Matrix.smul_mul]; congr 2
    rw [smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]; congr 2 <;> push_cast <;> ring
  rw [h]
  exact (congrArg (Φ c g) (exp_scalar_add (-(J * br g / T)) (((t / T : ℝ) : ℂ) • K))).trans (map_smul _ _ _)

/-- **The partition function of the electrons.** -/
theorem trace_exp (J t T : ℝ) : Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t)) = ∑ g : Vertex L → Bool,
    (∏ v, vwt M (g v)) * Th (1 : H →L[ℂ] H) * ((Real.exp (-(J * br g / T)) : ℝ) : ℂ) * (NormedSpace.exp (((t / T : ℝ) : ℂ) • ∑ v, ∑ j, hopC (M := M) g v j)).trace := by
  conv_lhs => rw [← mul_one (NormedSpace.exp _), ← Φ_one_sum he, mul_sum, map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [exp_ham he hL, map_smul, trace_Φ he, smul_eq_mul]; ring

/-! ### The pair operator -/
omit hL

theorem c_X (v : Vertex L) {A : Finset (Slot M)} (hA : A ∈ evens M) {s : Slot M} (hs : s ∉ A) (σ : Bool) : c ((v, s), σ) * X c v A = 0 := by
  ext x
  obtain ⟨-, h2, -⟩ := fill_spec he v (y := vacant c v x) (fun s σ => c_vacant_ap he v s σ x) _ (nodup_slots.filter (· ∈ A)) (even_len hA)
  exact h2 s (by simp [hs]) σ

variable [NeZero M]

omit he in
theorem slots_head : ∃ l : List (Slot M), slots M = orb false 0 :: orb true 0 :: l := by
  obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
  exact ⟨_, by unfold slots; rw [List.finRange_succ]; rfl⟩

omit he in
theorem cluster_pair (v : Vertex L) {A : Finset (Slot M)} (h0 : orb false 0 ∈ A) (h1 : orb true 0 ∈ A) :
    cluster c v A = singlet c (v, orb false 0) (v, orb true 0) * cluster c v (A ∆ {orb false 0, orb true 0}) := by
  obtain ⟨l, hl⟩ := slots_head (M := M)
  have hn : (slots M).Nodup := nodup_slots
  rw [hl] at hn; simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  have h2 : orb false 0 ∉ A ∆ {orb false 0, orb true 0} := by rw [toggle_mem]; simp [h0]
  have h3 : orb true 0 ∉ A ∆ {orb false 0, orb true 0} := by rw [toggle_mem]; simp [h1]
  have h4 : l.filter (· ∈ A) = l.filter (· ∈ A ∆ {orb false 0, orb true 0}) := by
    refine List.filter_congr fun s hs => ?_
    have a1 : s ≠ orb false 0 := fun e => hn.1.2 (e ▸ hs)
    have a2 : s ≠ orb true 0 := fun e => hn.2.1 (e ▸ hs)
    simp only [toggle_mem, a1, a2, or_self, not_false_eq_true, iff_true]
  unfold cluster; rw [hl, List.filter_cons_of_pos (by simpa using h0), List.filter_cons_of_pos (by simpa using h1), List.filter_cons_of_neg (by simpa using h2),
    List.filter_cons_of_neg (by simpa using h3), fill, h4]

omit he in
theorem star_singlet_pair (v : Vertex L) : star (singlet c (v, orb false 0) (v, orb true 0)) = pairOp c v := by
  unfold singlet pairOp
  rw [star_smul, star_sub, star_mul, star_mul, star_star, star_star, star_star, star_star]; congr 1
  rw [Complex.star_def, map_inv₀, Complex.conj_ofReal]

theorem pair_X (v : Vertex L) (a : Cf M) : pairOp c v * X c v a.1 = if orb false 0 ∈ a.1 ∧ orb true 0 ∈ a.1 then X c v (a.1 ∆ {orb false 0, orb true 0}) else 0 := by
  have hoe : (orb false 0 : Slot M) ≠ orb true 0 := by simp
  have hab : ((v, orb false 0) : Orb M L) ≠ (v, orb true 0) := by simp
  split_ifs with h
  · have hA' := toggle_even a.1 a.2 _ _ hoe
    have h2 : orb false 0 ∉ a.1 ∆ {orb false 0, orb true 0} := by rw [toggle_mem]; simp [h.1]
    have h3 : orb true 0 ∉ a.1 ∆ {orb false 0, orb true 0} := by rw [toggle_mem]; simp [h.2]
    ext x
    have e : X c v a.1 = singlet c (v, orb false 0) (v, orb true 0) * X c v (a.1 ∆ {orb false 0, orb true 0}) := by
      unfold X; rw [cluster_pair v h.1 h.2, mul_assoc]
    rw [e, ← star_singlet_pair v, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply]
    exact singlet_norm he hab (fun s => by have := c_X he v hA' h2 s; exact congrArg (fun T : H →L[ℂ] H => T x) this)
      (fun s => by have := c_X he v hA' h3 s; exact congrArg (fun T : H →L[ℂ] H => T x) this)
  · unfold pairOp
    rw [smul_mul_assoc, sub_mul, mul_assoc, mul_assoc]
    by_cases h0 : orb false 0 ∈ a.1
    · have h1 : orb true 0 ∉ a.1 := fun h1 => h ⟨h0, h1⟩
      rw [← mul_assoc, ← mul_assoc, he.cc ((v, orb true 0), false), he.cc ((v, orb true 0), true), neg_mul, neg_mul, mul_assoc, mul_assoc, c_X he v a.2 h1, c_X he v a.2 h1]; simp
    · rw [c_X he v a.2 h0, c_X he v a.2 h0]; simp

theorem pair_good (v : Vertex L) : pairOp c v * good c v = op c v qq := by
  have hoe : (orb false 0 : Slot M) ≠ orb true 0 := by simp
  unfold qq
  rw [op_tg he v _ hoe, good_eq he, mul_sum, ← sum_coe_sort (evens M)]
  refine sum_congr rfl fun a _ => ?_
  unfold ee; rw [← mul_assoc, pair_X he]; split_ifs
  · rw [swap_eq he]
  · rw [zero_mul]

theorem on_pair (v : Vertex L) : On c (at' v) (pairOp c v) := by
  have h := on_singlet he (T := at' (M := M) v) (a := ((v, orb false 0) : Orb M L)) (b := ((v, orb true 0) : Orb M L)) rfl rfl
  rw [← star_singlet_pair]; exact h.star

theorem good_Φ (g : Vertex L → Bool) {v : Vertex L} (hg : g v = true) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) : good c v * Φ c g m = Φ c g m := by
  have := act_broken he g v m
  rw [if_pos hg, zero_smul, sub_mul, one_mul, sub_eq_zero] at this; exact this.symm

/-- Both vertices good. -/
theorem pair_both (g : Vertex L → Bool) {x y : Vertex L} (hxy : x ≠ y) (hx : g x = true) (hy : g y = true) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    Th (star (pairOp c x) * pairOp c y * Φ c g m) = Th (Φ c g (site x (gm qq.conjTranspose (g x)) * (site y (gm qq (g y)) * m))) := by
  have e1 : pairOp c y * Φ c g m = Φ c g (site y (gm qq (g y)) * m) := by
    conv_lhs => rw [← good_Φ he g hy m, ← mul_assoc, pair_good he]
    exact act he g y _ _
  set Y := Φ c g (site y (gm qq (g y)) * m) with hY
  have e2 : good c x * star (pairOp c x) = op c x qq.conjTranspose := by rw [← op_star he, ← pair_good he, star_mul, good_star he]
  calc Th (star (pairOp c x) * pairOp c y * Φ c g m) = Th (star (pairOp c x) * Y * good c x) := by
        rw [mul_assoc, e1, mul_assoc _ Y, hY, Φ_good he g hx]
    _ = Th (op c x qq.conjTranspose * Y) := by rw [Th_comm, ← mul_assoc, e2]
    _ = _ := by rw [hY, act he]

omit [NeZero M] he in
/-- The number of electrons at a vertex. -/
noncomputable def Nv (c : Orb M L × Bool → H →L[ℂ] H) (v : Vertex L) : H →L[ℂ] H := ∑ s, num c (v, s)

omit [NeZero M] in
theorem on_Nv (v : Vertex L) : On c (at' v) (Nv c v) := On.sum _ fun _ _ => on_num he rfl

omit [NeZero M] in
theorem Nv_c (v : Vertex L) (s : Slot M) (σ : Bool) : Nv c v * c ((v, s), σ) = c ((v, s), σ) * Nv c v - c ((v, s), σ) := by
  have h1 : ∀ s', num c (v, s') * c ((v, s), σ) = c ((v, s), σ) * num c (v, s') - if s' = s then c ((v, s), σ) else 0 := by
    intro s'; split_ifs with h
    · subst h
      have := congrArg star (num_star he (v, s') σ)
      rw [star_mul, star_mul, star_star, star_add, star_one, star_num] at this
      rw [this, add_mul, one_mul, add_sub_cancel_right]
    · have := congrArg star (num_star_ne he (a := (v, s')) (b := (v, s)) (by simpa using h) σ)
      rw [star_mul, star_mul, star_star, star_num] at this
      rw [this, sub_zero]
  unfold Nv; rw [sum_mul, mul_sum]; simp only [h1]; rw [sum_sub_distrib]; simp

theorem Nv_pair (v : Vertex L) : Nv c v * pairOp c v = pairOp c v * Nv c v - (2 : ℂ) • pairOp c v := by
  have h : ∀ i j : Slot M × Bool, Nv c v * (c ((v, i.1), i.2) * c ((v, j.1), j.2)) = c ((v, i.1), i.2) * c ((v, j.1), j.2) * Nv c v - (2 : ℂ) • (c ((v, i.1), i.2) * c ((v, j.1), j.2)) := by
    intro i j
    rw [← mul_assoc, Nv_c he, sub_mul, mul_assoc, Nv_c he, mul_sub, ← mul_assoc, two_smul]; abel
  unfold pairOp
  rw [mul_smul_comm, mul_sub, h (orb true 0, false) (orb false 0, true), h (orb true 0, true) (orb false 0, false), smul_mul_assoc, sub_mul]
  module

omit [NeZero M] in
theorem Nv_Φ (g : Vertex L → Bool) {v : Vertex L} (hg : ¬ g v = true) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) : Commute (Nv c v) (Φ c g m) := by
  have h1 : ∀ a : Cf M, Commute (Nv c v) (ee c v a a) := by
    intro a
    have e1 : Nv c v * X c v a.1 = ((#a.1 : ℕ) : ℂ) • X c v a.1 := by
      unfold Nv; rw [sum_mul]; simp only [num_X he v a.2]; rw [sum_ite_mem, univ_inter, sum_const, Nat.cast_smul_eq_nsmul]
    have hN : star (Nv c v) = Nv c v := by unfold Nv; rw [star_sum]; exact sum_congr rfl fun s _ => star_num _
    have e2 := congrArg star e1
    rw [star_mul, star_smul, hN] at e2
    change Nv c v * ee c v a a = ee c v a a * Nv c v
    unfold ee; rw [← mul_assoc, e1, mul_assoc, e2, smul_mul_assoc, mul_smul_comm]; congr 1; simp
  have h2 : Commute (Nv c v) (good c v) := by rw [good_eq he]; exact Commute.sum_right _ _ _ fun a _ => h1 a
  change Commute _ (∑ a, ∑ b, m a b • _)
  refine Commute.sum_right _ _ _ fun a _ => Commute.sum_right _ _ _ fun b _ => Commute.smul_right ?_ _
  unfold vprod ord; refine Commute.list_prod_right _ _ fun y hy => ?_
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hy
  generalize (Fintype.equivFin (Vertex L)).symm k = u
  by_cases hu : u = v
  · subst hu; change Commute _ (yy c g u (a u) (b u)); unfold yy; rw [if_neg hg]; split_ifs
    · exact ((Commute.one_right _).sub_right h2).smul_right _
    · exact Commute.zero_right _
  · exact (on_Nv he v).comm (on_yy he g u _ _) (at_disj (Ne.symm hu))

theorem pair_zero_right (g : Vertex L → Bool) {x y : Vertex L} (hxy : x ≠ y) (hy : ¬ g y = true) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    Th (star (pairOp c x) * pairOp c y * Φ c g m) = 0 := by
  set N := Nv c y
  set Q := star (pairOp c x)
  set q := pairOp c y
  set P := Φ c g m
  have h1 : N * Q = Q * N := ((on_Nv he y).comm (on_pair he x).star (at_disj hxy.symm)).eq
  have h2 : N * q = q * N - (2 : ℂ) • q := Nv_pair he y
  have h3 : N * P = P * N := (Nv_Φ he g hy m).eq
  have h4 : Th (Q * q * P * N) = Th (Q * q * P * N) - 2 * Th (Q * q * P) := by
    conv_lhs => rw [Th_comm]
    have : N * (Q * q * P) = Q * q * P * N - (2 : ℂ) • (Q * q * P) := by
      calc N * (Q * q * P) = (N * Q) * q * P := by noncomm_ring
        _ = Q * (N * q) * P := by rw [h1]; noncomm_ring
        _ = Q * q * (N * P) - (2 : ℂ) • (Q * q * P) := by rw [h2, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]; noncomm_ring
        _ = _ := by rw [h3]; noncomm_ring
    rw [this, map_sub, map_smul, smul_eq_mul]
  have : 2 * Th (Q * q * P) = 0 := by linear_combination h4
  simpa using this

theorem pair_zero_left (g : Vertex L → Bool) {x y : Vertex L} (hxy : x ≠ y) (hx : ¬ g x = true) (m : Matrix (Vertex L → Cf M) (Vertex L → Cf M) ℂ) :
    Th (star (pairOp c x) * pairOp c y * Φ c g m) = 0 := by
  set N := Nv c x
  set Q := star (pairOp c x)
  set q := pairOp c y
  set P := Φ c g m
  have h1 : N * q = q * N := ((on_Nv he x).comm (on_pair he y) (at_disj hxy)).eq
  have hN : star N = N := by unfold N Nv; rw [star_sum]; exact sum_congr rfl fun s _ => star_num _
  have h2 : Q * N = N * Q - (2 : ℂ) • Q := by
    have := congrArg star (Nv_pair he x)
    rw [star_mul, star_sub, star_mul, star_smul] at this
    change Q * star N = star N * Q - _ at this
    rw [hN] at this; rw [this]; congr 1; simp [Q]
  have h3 : N * P = P * N := (Nv_Φ he g hx m).eq
  have h4 : Th (Q * q * P * N) = Th (N * (Q * q * P)) := Th_comm _ _
  have h5 : Q * q * P * N = N * (Q * q * P) - (2 : ℂ) • (Q * q * P) := by
    calc Q * q * P * N = Q * q * (P * N) := by noncomm_ring
      _ = Q * (q * N) * P := by rw [← h3]; noncomm_ring
      _ = (Q * N) * q * P := by rw [← h1]; noncomm_ring
      _ = _ := by rw [h2, sub_mul, sub_mul, smul_mul_assoc, smul_mul_assoc]; noncomm_ring
  rw [h5, map_sub, map_smul, smul_eq_mul] at h4
  have : 2 * Th (Q * q * P) = 0 := by linear_combination -h4
  simpa using this

include hL in
/-- **The correlation of the pairs.** -/
theorem trace_pair (J t T : ℝ) {x y : Vertex L} (hxy : x ≠ y) : Th (NormedSpace.exp (-((1 / T : ℝ) : ℂ) • ham c J 0 t) * (star (pairOp c x) * pairOp c y)) = ∑ g : Vertex L → Bool,
    (∏ v, vwt M (g v)) * Th (1 : H →L[ℂ] H) * ((Real.exp (-(J * br g / T)) : ℝ) : ℂ)
      * (site x (gm qq.conjTranspose (g x)) * (site y (gm qq (g y)) * NormedSpace.exp (((t / T : ℝ) : ℂ) • ∑ v, ∑ j, hopC (M := M) g v j))).trace := by
  conv_lhs => rw [← mul_one (NormedSpace.exp _), ← Φ_one_sum he, mul_sum, sum_mul, map_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [exp_ham he hL, smul_mul_assoc, map_smul, Th_comm, smul_eq_mul]
  set E := NormedSpace.exp (((t / T : ℝ) : ℂ) • ∑ v, ∑ j, hopC (M := M) g v j)
  have s0 : ∀ v : Vertex L, site v (0 : Matrix (Cf M) (Cf M) ℂ) = 0 := fun v => by ext a b; unfold site; simp
  by_cases hx : g x = true
  · by_cases hy : g y = true
    · rw [pair_both he g hxy hx hy, trace_Φ he]; ring
    · rw [pair_zero_right he g hxy hy]; unfold gm; rw [if_neg hy, s0]; simp
  · rw [pair_zero_left he g hxy hx]; unfold gm; rw [if_neg hx, s0]; simp

end Main
end Heat
