import PairOrder.Projected

/-!
# The product state of Bardeen, Cooper and Schrieffer over any finite set of pairs of modes

`a (q, true)`, `a (q, false)` are the two modes of the pair `q` (in the application `p` up and `-p` down).
`bcsList a u w vac l` is the product of the factors `u q + w q a⁺(q, up) a⁺(q, down)` over the list `l`, applied to the vacuum.
-/

open Finset

namespace PairOrder.Nodal

variable {P : Type*} [Fintype P] [DecidableEq P]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {a : P × Bool → H →L[ℂ] H} {vac : H}

/-- The creator of the pair `q`. -/
noncomputable def pr (a : P × Bool → H →L[ℂ] H) (q : P) : H →L[ℂ] H := star (a (q, true)) * star (a (q, false))

/-- One factor of the product state. -/
noncomputable def fac (a : P × Bool → H →L[ℂ] H) (u w : P → ℂ) (q : P) : H →L[ℂ] H := u q • (1 : H →L[ℂ] H) + w q • pr a q

/-- The product state over a list. -/
noncomputable def bcsList (a : P × Bool → H →L[ℂ] H) (u w : P → ℂ) (vac : H) (l : List P) : H :=
  (l.map (fac a u w)).prod vac

omit [Fintype P] [DecidableEq P] in
theorem bcsList_cons (u w : P → ℂ) (q : P) (l : List P) :
    bcsList a u w vac (q :: l) = fac a u w q (bcsList a u w vac l) := by
  simp only [bcsList, List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply]

omit [Fintype P] [DecidableEq P] in
theorem fac_apply (u w : P → ℂ) (q : P) (v : H) : fac a u w q v = u q • v + w q • pr a q v := rfl

section

variable (ha : Electrons a vac)
include ha

theorem comm_star_pr (i : P × Bool) (q : P) : Commute (star (a i)) (pr a q) := by
  change star (a i) * (star (a (q, true)) * star (a (q, false))) = star (a (q, true)) * star (a (q, false)) * star (a i)
  rw [← mul_assoc, ha.ss i, neg_mul, mul_assoc, ha.ss i, mul_neg, neg_neg, mul_assoc]

theorem comm_ann_pr {i : P × Bool} {q : P} (h : i.1 ≠ q) : Commute (a i) (pr a q) := by
  have n : ∀ b, i ≠ (q, b) := fun b e => h (by rw [e])
  change a i * (star (a (q, true)) * star (a (q, false))) = star (a (q, true)) * star (a (q, false)) * a i
  rw [← mul_assoc, ha.cs (n _), neg_mul, mul_assoc, ha.cs (n _), mul_neg, neg_neg, mul_assoc]

theorem up_pr (q : P) : a (q, true) * pr a q = star (a (q, false)) + pr a q * a (q, true) := by
  rw [pr, ← mul_assoc, ha.cs_self, sub_mul, one_mul, occ, mul_assoc, ha.cs (by simp : (q, true) ≠ (q, false)), mul_neg,
    sub_neg_eq_add, mul_assoc]

theorem down_pr (q : P) : a (q, false) * pr a q = -star (a (q, true)) + pr a q * a (q, false) := by
  rw [pr, ← mul_assoc, ha.cs (by simp : (q, false) ≠ (q, true)), neg_mul, mul_assoc, ha.cs_self, mul_sub, mul_one, occ,
    mul_assoc]; abel

theorem star_up_pr (q : P) : star (a (q, true)) * pr a q = 0 := by
  rw [pr, ← mul_assoc, ha.ss_self, zero_mul]

theorem star_down_pr (q : P) : star (a (q, false)) * pr a q = 0 := by
  rw [(comm_star_pr ha _ _).eq, pr, mul_assoc, ha.ss_self, mul_zero]

/-- The modes outside the list are empty. -/
theorem ann_bcsList (u w : P → ℂ) {i : P × Bool} {l : List P} (h : i.1 ∉ l) : a i (bcsList a u w vac l) = 0 := by
  induction l with
  | nil => simp [bcsList, ha.vac_zero]
  | cons q l ih =>
    have h1 : i.1 ≠ q := fun e => h (by rw [e]; exact List.mem_cons_self)
    have h2 := ih fun e => h (List.mem_cons_of_mem _ e)
    have h3 := congrArg (fun T : H →L[ℂ] H => T (bcsList a u w vac l)) (comm_ann_pr ha h1).eq
    simp only [ContinuousLinearMap.mul_apply, h2, map_zero] at h3
    rw [bcsList_cons, fac_apply, map_add, map_smul, map_smul, h2, h3, smul_zero, smul_zero, add_zero]

/-- **The quasiparticle relations**: `u c(up) Φ = w c⁺(down) Φ` and `u c(down) Φ = - w c⁺(up) Φ`. -/
theorem quasi (u w : P → ℂ) {q : P} {l : List P} (hl : l.Nodup) (h : q ∈ l) :
    u q • a (q, true) (bcsList a u w vac l) = w q • star (a (q, false)) (bcsList a u w vac l) ∧
      u q • a (q, false) (bcsList a u w vac l) = -(w q • star (a (q, true)) (bcsList a u w vac l)) := by
  induction l with
  | nil => simp at h
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    set Φ := bcsList a u w vac l
    by_cases hk : q = k
    · subst hk
      have z1 : a (q, true) Φ = 0 := ann_bcsList ha u w hl.1
      have z2 : a (q, false) Φ = 0 := ann_bcsList ha u w hl.1
      have e1 : a (q, true) (pr a q Φ) = star (a (q, false)) Φ := by
        have := congrArg (fun T : H →L[ℂ] H => T Φ) (up_pr ha q)
        simpa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, z1] using this
      have e2 : a (q, false) (pr a q Φ) = -star (a (q, true)) Φ := by
        have := congrArg (fun T : H →L[ℂ] H => T Φ) (down_pr ha q)
        simpa [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, z2] using this
      have e3 : star (a (q, true)) (pr a q Φ) = 0 := by
        have := congrArg (fun T : H →L[ℂ] H => T Φ) (star_up_pr ha q)
        simpa [ContinuousLinearMap.mul_apply] using this
      have e4 : star (a (q, false)) (pr a q Φ) = 0 := by
        have := congrArg (fun T : H →L[ℂ] H => T Φ) (star_down_pr ha q)
        simpa [ContinuousLinearMap.mul_apply] using this
      simp only [bcsList_cons, fac_apply, map_add, map_smul]
      rw [e1, e2, e3, e4, z1, z2]
      constructor <;> module
    · have hm : q ∈ l := (List.mem_cons.mp h).resolve_left hk
      obtain ⟨i1, i2⟩ := ih hl.2 hm
      have c1 : ∀ b, a (q, b) (pr a k Φ) = pr a k (a (q, b) Φ) := fun b =>
        congrArg (fun T : H →L[ℂ] H => T Φ) (comm_ann_pr ha (i := (q, b)) hk).eq
      have c2 : ∀ b, star (a (q, b)) (pr a k Φ) = pr a k (star (a (q, b)) Φ) := fun b =>
        congrArg (fun T : H →L[ℂ] H => T Φ) (comm_star_pr ha (q, b) k).eq
      have j1 : u q • pr a k (a (q, true) Φ) = w q • pr a k (star (a (q, false)) Φ) := by
        have := congrArg (pr a k) i1
        rwa [ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul] at this
      have j2 : u q • pr a k (a (q, false) Φ) = -(w q • pr a k (star (a (q, true)) Φ)) := by
        have := congrArg (pr a k) i2
        rwa [map_neg, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul] at this
      simp only [bcsList_cons, fac_apply, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
      rw [c1, c1, c2, c2]
      constructor
      · calc _ = u k • (u q • a (q, true) Φ) + w k • (u q • pr a k (a (q, true) Φ)) := by module
          _ = u k • (w q • star (a (q, false)) Φ) + w k • (w q • pr a k (star (a (q, false)) Φ)) := by rw [i1, j1]
          _ = _ := by module
      · calc _ = u k • (u q • a (q, false) Φ) + w k • (u q • pr a k (a (q, false) Φ)) := by module
          _ = u k • (-(w q • star (a (q, true)) Φ)) + w k • (-(w q • pr a k (star (a (q, true)) Φ))) := by rw [i2, j2]
          _ = _ := by module

/-- A creator keeps the norm when the mode is empty. -/
theorem norm_star_of_empty {i : P × Bool} {v : H} (h : a i v = 0) : ‖star (a i) v‖ = ‖v‖ := by
  have := ha.normSq_add i v
  rw [h, norm_zero] at this
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (by linarith)

/-- The product state with `|u|² + |w|² = 1` has norm one. -/
theorem norm_bcsList (u w : P → ℂ) (h1 : ∀ q, ‖u q‖ ^ 2 + ‖w q‖ ^ 2 = 1) {l : List P} (hl : l.Nodup) :
    ‖bcsList a u w vac l‖ = 1 := by
  induction l with
  | nil => simp [bcsList, ha.vac_norm]
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    have i0 := ih hl.2
    rw [bcsList_cons, fac_apply]
    set Φ := bcsList a u w vac l
    have z1 : a (k, true) Φ = 0 := ann_bcsList ha u w hl.1
    have z2 : a (k, false) Φ = 0 := ann_bcsList ha u w hl.1
    have n1 : ‖pr a k Φ‖ = 1 := by
      rw [pr, ContinuousLinearMap.mul_apply, norm_star_of_empty ha, norm_star_of_empty ha z2, i0]
      have := congrArg (fun T : H →L[ℂ] H => T Φ) (ha.cs (by simp : (k, true) ≠ (k, false)))
      simpa [ContinuousLinearMap.mul_apply, z1] using this
    have o : inner ℂ Φ (pr a k Φ) = 0 := by
      rw [pr, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint (a (k, true)),
        ContinuousLinearMap.adjoint_inner_right, z1, inner_zero_left]
    have n2 : ‖u k • Φ + w k • pr a k Φ‖ ^ 2 = 1 := by
      rw [norm_add_sq (𝕜 := ℂ), inner_smul_left, inner_smul_right, o, norm_smul, norm_smul, n1, i0]
      simpa using h1 k
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (by rw [n2, one_pow])

/-- **Decomposition by the number of pairs**: for every `z` the state with `w` replaced by `z w` is `∑ z ^ k f k`, where `f k`
has exactly `k` electrons in the modes `(q, true)`. -/
theorem graded (u w : P → ℂ) (l : List P) : ∃ f : ℕ → H,
    (∀ k, ∑ q, star (a (q, true)) (a (q, true) (f k)) = (k : ℂ) • f k) ∧
      ∀ z : ℂ, bcsList a u (fun q => z * w q) vac l = ∑ k ∈ range (l.length + 1), z ^ k • f k := by
  have pn : ∀ (k : P) (v : H), ∑ q, star (a (q, true)) (a (q, true) (pr a k v))
      = pr a k (∑ q, star (a (q, true)) (a (q, true) v)) + pr a k v := by
    intro k v
    have e : ∀ q, star (a (q, true)) (a (q, true) (pr a k v))
        = pr a k (star (a (q, true)) (a (q, true) v)) + if q = k then pr a k v else 0 := by
      intro q
      have c2 : ∀ x, star (a (q, true)) (pr a k x) = pr a k (star (a (q, true)) x) := fun x =>
        congrArg (fun T : H →L[ℂ] H => T x) (comm_star_pr ha (q, true) k).eq
      by_cases hq : q = k
      · subst hq
        have := congrArg (fun T : H →L[ℂ] H => T v) (up_pr ha q)
        simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply] at this
        rw [this, map_add, c2, if_pos rfl, add_comm]; rfl
      · have := congrArg (fun T : H →L[ℂ] H => T v) (comm_ann_pr ha (i := (q, true)) hq).eq
        simp only [ContinuousLinearMap.mul_apply] at this
        rw [this, c2, if_neg hq, add_zero]
    simp only [e]
    rw [sum_add_distrib, map_sum, sum_ite_eq' univ k, if_pos (mem_univ _)]
  induction l with
  | nil =>
    refine ⟨fun k => if k = 0 then vac else 0, fun k => ?_, fun z => ?_⟩
    · by_cases hk : k = 0
      · subst hk; simp [ha.vac_zero]
      · simp [hk]
    · simp [bcsList]
  | cons k l ih =>
    obtain ⟨f, hf, hz⟩ := ih
    refine ⟨fun n => u k • (if n ≤ l.length then f n else 0)
      + w k • pr a k (if n = 0 then 0 else if n - 1 ≤ l.length then f (n - 1) else 0), fun n => ?_, fun z => ?_⟩
    · simp only [map_add, map_smul, sum_add_distrib, ← smul_sum, pn]
      rcases n with _ | n
      · simp [hf]
      · simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        split_ifs <;> simp only [map_zero, sum_const_zero, smul_zero, hf, map_smul] <;> push_cast <;> module
    · rw [bcsList_cons, fac_apply, hz, List.length_cons]
      have s1 : ∑ n ∈ range (l.length + 1 + 1), z ^ n • u k • (if n ≤ l.length then f n else 0)
          = u k • ∑ n ∈ range (l.length + 1), z ^ n • f n := by
        rw [sum_range_succ, if_neg (by omega), smul_zero, smul_zero, add_zero, smul_sum]
        refine sum_congr rfl fun n hn => ?_
        rw [if_pos (by rw [mem_range] at hn; omega)]; module
      have s2 : ∑ n ∈ range (l.length + 1 + 1),
          z ^ n • w k • pr a k (if n = 0 then 0 else if n - 1 ≤ l.length then f (n - 1) else 0)
          = (z * w k) • pr a k (∑ n ∈ range (l.length + 1), z ^ n • f n) := by
        rw [sum_range_succ']; simp only [if_true, map_zero, smul_zero, add_zero, map_sum, smul_sum, map_smul]
        refine sum_congr rfl fun n hn => ?_
        rw [if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, if_pos (by rw [mem_range] at hn; omega), pow_succ]; module
      simp only [smul_add, sum_add_distrib]
      rw [s1, s2]

end

end PairOrder.Nodal
