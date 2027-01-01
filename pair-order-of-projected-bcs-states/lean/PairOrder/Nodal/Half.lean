import PairOrder.Nodal.Order

/-!
# A lower bound of the projected norm at half filling

`neel l` is a product of pairs `(1/2) (p↑ + (p+Q)↑)⁺ (-p↓ - (-p-Q)↓)⁺` over a list of momenta, `Q = (π, π)`: spin up on one
sublattice, spin down on the other. Its overlap with the product state is a product over the groups of four modes (no determinant).
-/

open Finset Complex

namespace PairOrder.Nodal

variable {h : ℕ}

/-- Shift of the momentum by `(π, π)`; the lattice has `2 h` sites in each direction. -/
def sh (q : Site (2 * h)) : Site (2 * h) :=
  (⟨((q.1 : ℕ) + h) % (2 * h), Nat.mod_lt _ (by have := q.1.2; omega)⟩,
    ⟨((q.2 : ℕ) + h) % (2 * h), Nat.mod_lt _ (by have := q.2.2; omega)⟩)

/-- Even sites. -/
def even (x : Site (2 * h)) : Prop := Even ((x.1 : ℕ) + (x.2 : ℕ))

theorem wave_sh (h0 : 0 < h) (q x : Site (2 * h)) : wave (sh q) x = (-1) ^ ((x.1 : ℕ) + (x.2 : ℕ)) * wave q x := by
  have hh : (h : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have a : ∀ n : ℕ, ∃ k : ℤ, (((n + h) % (2 * h) : ℕ) : ℂ) = n + h + 2 * h * k := by
    intro n
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n + h = (n + h) % (2 * h) + 2 * h * k := ⟨(n + h) / (2 * h), (Nat.mod_add_div _ _).symm⟩
    refine ⟨-(k : ℤ), ?_⟩
    generalize (n + h) % (2 * h) = r at hk ⊢
    have t := congrArg (fun n : ℕ => (n : ℂ)) hk
    push_cast at t ⊢; linear_combination -t
  obtain ⟨k₁, e₁⟩ := a q.1
  obtain ⟨k₂, e₂⟩ := a q.2
  have m : ((-1 : ℂ)) ^ ((x.1 : ℕ) + (x.2 : ℕ)) = exp (((x.1 : ℕ) + (x.2 : ℕ) : ℕ) * (Real.pi * I)) := by
    rw [exp_nat_mul, exp_pi_mul_I]
  rw [m, wave, wave, mul_left_comm, ← exp_add]
  congr 1
  refine exp_eq_exp_iff_exists_int.mpr ⟨k₁ * (x.1 : ℕ) + k₂ * (x.2 : ℕ), ?_⟩
  simp only [mom₁, mom₂, sh]; push_cast at e₁ e₂ ⊢
  rw [e₁, e₂]; field_simp; ring

/-- The d-wave gap changes its sign under the shift. -/
theorem cos_sh (h0 : 0 < h) (q : Site (2 * h)) : Real.cos (mom₁ (sh q)) - Real.cos (mom₂ (sh q))
    = -(Real.cos (mom₁ q) - Real.cos (mom₂ q)) := by
  have hh : (h : ℝ) ≠ 0 := by exact_mod_cast h0.ne'
  have a : ∀ n : ℕ, ∃ k : ℤ, (((n + h) % (2 * h) : ℕ) : ℝ) = n + h + 2 * h * k := by
    intro n
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n + h = (n + h) % (2 * h) + 2 * h * k := ⟨(n + h) / (2 * h), (Nat.mod_add_div _ _).symm⟩
    refine ⟨-(k : ℤ), ?_⟩
    generalize (n + h) % (2 * h) = r at hk ⊢
    have t := congrArg (fun n : ℕ => (n : ℝ)) hk
    push_cast at t ⊢; linear_combination -t
  obtain ⟨k₁, e₁⟩ := a q.1
  obtain ⟨k₂, e₂⟩ := a q.2
  have m₁ : mom₁ (sh q) = mom₁ q + Real.pi + k₁ * (2 * Real.pi) := by
    simp only [mom₁, sh]; push_cast at e₁ ⊢; rw [e₁]; field_simp
  have m₂ : mom₂ (sh q) = mom₂ q + Real.pi + k₂ * (2 * Real.pi) := by
    simp only [mom₂, sh]; push_cast at e₂ ⊢; rw [e₂]; field_simp; ring
  rw [m₁, m₂, Real.cos_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, Real.cos_add_pi]; ring

theorem dist_sh (h0 : 0 < h) (q : Site (2 * h)) : dist (sh q) = dist q := by rw [dist, cos_sh h0, abs_neg]; rfl

theorem sh_sh (q : Site (2 * h)) : sh (sh q) = q := by
  have a : ∀ n, n < 2 * h → ((n + h) % (2 * h) + h) % (2 * h) = n := by
    intro n hn
    rw [Nat.mod_add_mod, show n + h + h = n + 2 * h by ring, Nat.add_mod_right, Nat.mod_eq_of_lt hn]
  ext
  · exact a _ q.1.2
  · exact a _ q.2.2

/-- One half of the momenta: first label below `h`. -/
def low (q : Site (2 * h)) : Prop := (q.1 : ℕ) < h

instance : DecidablePred (low (h := h)) := fun q => Nat.decLt (q.1 : ℕ) h

theorem low_sh {q : Site (2 * h)} (hq : low q) : ¬ low (sh q) := by
  unfold low at *; change ¬ ((q.1 : ℕ) + h) % (2 * h) < h
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem low_of_not {q : Site (2 * h)} (hq : ¬ low q) : low (sh q) := by
  unfold low at *; change ((q.1 : ℕ) + h) % (2 * h) < h
  have := q.1.2
  rw [show (q.1 : ℕ) + h = (q.1 : ℕ) - h + 2 * h by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega

/-- The momenta of a list and their partners. -/
def both (l : List (Site (2 * h))) : List (Site (2 * h)) := l.flatMap fun q => [q, sh q]

theorem mem_both {l : List (Site (2 * h))} {k : Site (2 * h)} : k ∈ both l ↔ k ∈ l ∨ sh k ∈ l := by
  simp only [both, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨q, hq, rfl | rfl⟩
    · exact Or.inl hq
    · right; rwa [sh_sh]
  · rintro (hk | hk)
    · exact ⟨k, hk, Or.inl rfl⟩
    · exact ⟨sh k, hk, Or.inr (sh_sh k).symm⟩

theorem both_cons (q : Site (2 * h)) (l : List (Site (2 * h))) : both (q :: l) = q :: sh q :: both l := by
  simp [both]

theorem both_facts {l : List (Site (2 * h))} {q : Site (2 * h)} (hl : ∀ k ∈ q :: l, low k) (hq : q ∉ l) :
    q ∉ both l ∧ sh q ∉ both l ∧ q ≠ sh q := by
  have l1 : low q := hl q List.mem_cons_self
  have l2 : ∀ k ∈ l, low k := fun k hk => hl k (List.mem_cons_of_mem _ hk)
  refine ⟨fun hk => ?_, fun hk => ?_, fun e => low_sh l1 (by rw [← e]; exact l1)⟩
  · rcases mem_both.mp hk with hk | hk
    · exact hq hk
    · exact low_sh l1 (l2 _ hk)
  · rcases mem_both.mp hk with hk | hk
    · exact low_sh l1 (l2 _ hk)
    · rw [sh_sh] at hk; exact hq hk

theorem both_nodup {l : List (Site (2 * h))} (hl : ∀ k ∈ l, low k) (hn : l.Nodup) : (both l).Nodup := by
  induction l with
  | nil => simp [both]
  | cons q l ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨b1, b2, b3⟩ := both_facts hl hn.1
    rw [both_cons, List.nodup_cons, List.nodup_cons]
    refine ⟨fun e => ?_, b2, ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hn.2⟩
    rcases List.mem_cons.mp e with e | e
    · exact b3 e
    · exact b1 e

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

section Abstract

variable {a : Site (2 * h) × Bool → H →L[ℂ] H} {vac : H}

/-- The two combined creators of one group. -/
noncomputable def upC (a : Site (2 * h) × Bool → H →L[ℂ] H) (q : Site (2 * h)) : H →L[ℂ] H :=
  star (a (q, true)) + star (a (sh q, true))
noncomputable def dnC (a : Site (2 * h) × Bool → H →L[ℂ] H) (q : Site (2 * h)) : H →L[ℂ] H :=
  star (a (q, false)) - star (a (sh q, false))

/-- The configuration with the two spins on the two sublattices, in momentum space. -/
noncomputable def neel (a : Site (2 * h) × Bool → H →L[ℂ] H) (vac : H) : List (Site (2 * h)) → H
  | [] => vac
  | q :: l => (2 : ℂ)⁻¹ • upC a q (dnC a q (neel a vac l))

variable (ha : Electrons a vac)
include ha

theorem neel_empty {l : List (Site (2 * h))} {i : Site (2 * h) × Bool} (hi : i.1 ∉ both l) : a i (neel a vac l) = 0 := by
  induction l with
  | nil => exact ha.vac_zero i
  | cons q l ih =>
    rw [both_cons, List.mem_cons, List.mem_cons, not_or, not_or] at hi
    have i0 := ih hi.2.2
    have sw : ∀ j : Site (2 * h) × Bool, i ≠ j → ∀ v, a i (star (a j) v) = -star (a j) (a i v) := fun j hj v =>
      congrArg (fun T : H →L[ℂ] H => T v) (ha.cs hj)
    have n1 : ∀ b, i ≠ (q, b) := fun b e => hi.1 (congrArg Prod.fst e)
    have n2 : ∀ b, i ≠ (sh q, b) := fun b e => hi.2.1 (congrArg Prod.fst e)
    simp only [neel, upC, dnC, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub]
    simp only [sw _ (n1 _), sw _ (n2 _), i0, map_zero, neg_zero, sub_zero, add_zero, smul_zero]

/-- `⟨x, a i a⁺ j y⟩` when the mode `j` is empty in `x`. -/
theorem inner_ann_star {i j : Site (2 * h) × Bool} {x : H} (hx : a j x = 0) (y : H) :
    inner ℂ x (a i (star (a j) y)) = if i = j then inner ℂ x y else 0 := by
  have e : a i (star (a j) y) = (if i = j then y else 0) - star (a j) (a i y) := by
    have := congrArg (fun T : H →L[ℂ] H => T y) (ha.mixed i j)
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply] at this
    rw [eq_sub_iff_add_eq, this]; split_ifs <;> simp
  rw [e, inner_sub_right, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, hx, inner_zero_left,
    sub_zero]
  split_ifs <;> simp

set_option maxHeartbeats 2000000 in
/-- **The overlap is a product over the groups.** -/
theorem neel_overlap (u w : Site (2 * h) → ℝ) {l : List (Site (2 * h))} (hl : ∀ k ∈ l, low k) (hn : l.Nodup) :
    inner ℂ (neel a vac l) (bcsList a (fun q => (u q : ℂ)) (fun q => (w q : ℂ)) vac (both l))
      = (((l.map fun q => (w q * u (sh q) - u q * w (sh q)) / 2).prod : ℝ) : ℂ) := by
  induction l with
  | nil =>
    simp only [neel, both, List.flatMap_nil, bcsList, List.map_nil, List.prod_nil, ContinuousLinearMap.one_apply, ofReal_one]
    rw [inner_self_eq_norm_sq_to_K, ha.vac_norm]; simp
  | cons q l ih =>
    rw [List.nodup_cons] at hn
    have hl' : ∀ k ∈ l, low k := fun k hk => hl k (List.mem_cons_of_mem _ hk)
    obtain ⟨b1, b2, b3⟩ := both_facts hl hn.1
    have ih' := ih hl' hn.2
    set x := neel a vac l with hx
    set U : Site (2 * h) → ℂ := fun q => (u q : ℂ) with hU
    set W : Site (2 * h) → ℂ := fun q => (w q : ℂ) with hW
    set v := bcsList a U W vac (both l) with hv
    have x1 : ∀ b, a (q, b) x = 0 := fun b => neel_empty ha b1
    have x2 : ∀ b, a (sh q, b) x = 0 := fun b => neel_empty ha b2
    have v1 : ∀ b, a (q, b) v = 0 := fun b => ann_bcsList ha U W b1
    have v2 : ∀ b, a (sh q, b) v = 0 := fun b => ann_bcsList ha U W b2
    have pz : ∀ k, (∀ b, a (k, b) x = 0) → ∀ y, inner ℂ x (pr a k y) = 0 := fun k hk y => by
      rw [pr, ContinuousLinearMap.mul_apply, ContinuousLinearMap.star_eq_adjoint (a (k, true)),
        ContinuousLinearMap.adjoint_inner_right, hk, inner_zero_left]
    have upv : ∀ k, (∀ b, a (k, b) v = 0) → a (k, true) (pr a k v) = star (a (k, false)) v := fun k hk => by
      have := congrArg (fun T : H →L[ℂ] H => T v) (up_pr ha k)
      simpa only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.add_apply, hk, map_zero, add_zero] using this
    have cap : ∀ i k, i.1 ≠ k → ∀ y, a i (pr a k y) = pr a k (a i y) := fun i k hk y =>
      congrArg (fun T : H →L[ℂ] H => T y) (comm_ann_pr ha hk).eq
    have csp : ∀ i k y, star (a i) (pr a k y) = pr a k (star (a i) y) := fun i k y =>
      congrArg (fun T : H →L[ℂ] H => T y) (comm_star_pr ha i k).eq
    have cpp : pr a q (pr a (sh q) v) = pr a (sh q) (pr a q v) := by
      conv_lhs => rw [pr, ContinuousLinearMap.mul_apply, csp, csp]
      rfl
    set F := bcsList a U W vac (both (q :: l)) with hF
    have F1 : F = U q • (U (sh q) • v + W (sh q) • pr a (sh q) v) + W q • pr a q (U (sh q) • v + W (sh q) • pr a (sh q) v) := by
      rw [hF, both_cons, bcsList_cons, bcsList_cons, fac_apply, fac_apply]
    have A1 : a (q, true) F = W q • star (a (q, false)) (U (sh q) • v + W (sh q) • pr a (sh q) v) := by
      rw [F1]; simp only [map_add, map_smul]
      rw [cap (q, true) (sh q) b3, v1, upv q v1, cpp, cap (q, true) (sh q) b3, upv q v1, csp]; simp
    have A2 : a (sh q, true) F = W (sh q) • star (a (sh q, false)) (U q • v + W q • pr a q v) := by
      rw [F1]; simp only [map_add, map_smul]
      rw [cap (sh q, true) q (Ne.symm b3), v2, upv _ v2, cap (sh q, true) q (Ne.symm b3), upv _ v2, csp]
      simp only [map_zero, smul_zero, zero_add, smul_add, smul_smul]; rw [mul_comm (W q)]
      rw [mul_comm (U q)]
    have nq : ((q, false) : Site (2 * h) × Bool) ≠ (sh q, false) := fun e => b3 (congrArg Prod.fst e)
    have adj : ∀ y, inner ℂ (upC a q (dnC a q x)) y
        = inner ℂ x (a (q, false) (a (q, true) y) + a (q, false) (a (sh q, true) y)
          - (a (sh q, false) (a (q, true) y) + a (sh q, false) (a (sh q, true) y))) := by
      intro y
      have t : ∀ i (s r : H), inner ℂ (star (a i) s) r = inner ℂ s (a i r) := fun i s r => by
        rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      simp only [upC, dnC, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_sub, inner_add_left,
        inner_sub_left, inner_add_right, inner_sub_right, t]
    simp only [neel]
    rw [inner_smul_left, adj, A1, A2]
    simp only [inner_add_right, inner_sub_right, map_smul, inner_smul_right]
    rw [inner_ann_star ha (x1 false), inner_ann_star ha (x2 false), inner_ann_star ha (x1 false), inner_ann_star ha (x2 false),
      if_pos rfl, if_pos rfl, if_neg nq, if_neg (Ne.symm nq)]
    simp only [inner_add_right, inner_smul_right, pz q x1, pz (sh q) x2]
    rw [ih', List.map_cons, List.prod_cons]
    simp only [hU, hW]; push_cast; simp only [map_inv₀, map_ofNat]; ring

/-- Two combined modes have norm at most one. -/
theorem norm_pairC {i j : Site (2 * h) × Bool} (hij : i ≠ j) {s : ℂ} (hs : s = 1 ∨ s = -1) (v : H) :
    ‖star (a i) v + s • star (a j) v‖ ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  set t := inner ℂ (a i v) (a j v) with ht
  have z1 : inner ℂ (star (a i) v) (star (a j) v) = -starRingEnd ℂ t := by
    have := congrArg (fun T : H →L[ℂ] H => T v) (ha.cs hij)
    simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.neg_apply] at this
    rw [ContinuousLinearMap.star_eq_adjoint (a i), ContinuousLinearMap.adjoint_inner_left, this, inner_neg_right,
      ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right, ht, inner_conj_symm]
  have n1 := ha.normSq_add i v
  have n2 := ha.normSq_add j v
  have s1 : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
  have r1 : (s * -starRingEnd ℂ t).re + (s * t).re = 0 := by rcases hs with rfl | rfl <;> simp
  have e1 : ‖star (a i) v + s • star (a j) v‖ ^ 2 + ‖a i v + s • a j v‖ ^ 2 = 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_add_sq (𝕜 := ℂ), inner_smul_right, inner_smul_right, z1, ← ht, norm_smul, norm_smul, s1,
      one_mul, one_mul]
    change _ + 2 * (s * -starRingEnd ℂ t).re + _ + (_ + 2 * (s * t).re + _) = _
    linarith
  linarith [sq_nonneg ‖a i v + s • a j v‖]

theorem norm_neel_le {l : List (Site (2 * h))} (hl : ∀ k ∈ l, low k) (hn : l.Nodup) : ‖neel a vac l‖ ≤ 1 := by
  induction l with
  | nil => exact ha.vac_norm.le
  | cons q l ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨_, _, b3⟩ := both_facts hl hn.1
    have i0 := ih (fun k hk => hl k (List.mem_cons_of_mem _ hk)) hn.2
    have n1 : ((q, true) : Site (2 * h) × Bool) ≠ (sh q, true) := fun e => b3 (congrArg Prod.fst e)
    have n2 : ((q, false) : Site (2 * h) × Bool) ≠ (sh q, false) := fun e => b3 (congrArg Prod.fst e)
    have a1 := norm_pairC ha n1 (Or.inl rfl) (dnC a q (neel a vac l))
    have a2 := norm_pairC ha n2 (Or.inr rfl) (neel a vac l)
    rw [one_smul] at a1
    rw [neg_one_smul, ← sub_eq_add_neg] at a2
    have a3 : ‖neel a vac (q :: l)‖ ^ 2 ≤ 1 := by
      simp only [neel]
      rw [norm_smul, mul_pow, norm_inv, Complex.norm_ofNat]
      change _ * ‖star (a (q, true)) _ + star (a (sh q, true)) _‖ ^ 2 ≤ 1
      change ‖dnC a q (neel a vac l)‖ ^ 2 ≤ _ at a2
      have : ‖neel a vac l‖ ^ 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) i0
      nlinarith
    exact (pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp a3

end Abstract

section Sites

variable [FiniteDimensional ℂ H] {c : Site (2 * h) × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
include he

omit [FiniteDimensional ℂ H] in
theorem c_star_mode (i j : Site (2 * h) × Bool) (v : H) : c i (star (mode c j) v)
    = (if i.2 = j.2 then starRingEnd ℂ (coef j i.1) else 0) • v - star (mode c j) (c i v) := by
  have e : ∀ x, c i (star (c (x, j.2)) v) = (if i = (x, j.2) then v else 0) - star (c (x, j.2)) (c i v) := by
    intro x
    have := congrArg (fun T : H →L[ℂ] H => T v) (he.mixed i (x, j.2))
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.mul_apply] at this
    rw [eq_sub_iff_add_eq, this]; split_ifs <;> simp
  simp only [star_mode, ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_sum, map_smul, e, smul_sub,
    sum_sub_distrib]
  congr 1
  rw [sum_eq_single i.1]
  · have hi : i = (i.1, j.2) ↔ i.2 = j.2 := ⟨fun h => by have := congrArg Prod.snd h; exact this, fun h => Prod.ext rfl h⟩
    simp only [hi]; split_ifs <;> simp
  · intro x _ hx
    rw [if_neg (fun h => hx (congrArg Prod.fst h).symm), smul_zero]
  · simp

/-- **The configuration has no doubly occupied site.** -/
theorem gutz_neel (h0 : 0 < h) (l : List (Site (2 * h))) : gutz c (neel (mode c) vac l) = neel (mode c) vac l := by
  have up0 : ∀ (l : List (Site (2 * h))) (x : Site (2 * h)), ¬ even x → c (x, true) (neel (mode c) vac l) = 0 := by
    intro l x hx
    have hs : (-1 : ℂ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) = -1 := (Nat.not_even_iff_odd.mp hx).neg_one_pow
    induction l with
    | nil => exact he.vac_zero _
    | cons q l ih =>
      have w1 : coef (sh q, true) x = -coef (q, true) x := by simp only [coef, if_true]; rw [wave_sh h0, hs]; simp
      simp only [neel, upC, dnC, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub,
        c_star_mode he, ih, w1]
      simp
  have dn0 : ∀ (l : List (Site (2 * h))) (x : Site (2 * h)), even x → c (x, false) (neel (mode c) vac l) = 0 := by
    intro l x hx
    have hs : (-1 : ℂ) ^ ((x.1 : ℕ) + (x.2 : ℕ)) = 1 := Even.neg_one_pow hx
    induction l with
    | nil => exact he.vac_zero _
    | cons q l ih =>
      have w1 : coef (sh q, false) x = coef (q, false) x := by simp only [coef]; rw [wave_sh h0, hs]; simp
      simp only [neel, upC, dnC, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply, map_add, map_sub,
        c_star_mode he, ih, w1]
      simp
  refine gutz_eq_self (mem_noDouble.mpr fun x => ?_)
  by_cases hx : even x
  · have e : occ c (x, false) (neel (mode c) vac l) = 0 := by rw [occ, ContinuousLinearMap.mul_apply, dn0 l x hx, map_zero]
    rw [ContinuousLinearMap.mul_apply, e, map_zero]
  · have e : occ c (x, true) (neel (mode c) vac l) = 0 := by rw [occ, ContinuousLinearMap.mul_apply, up0 l x hx, map_zero]
    rw [(he.occ_comm (by simp : (x, true) ≠ (x, false))).eq, ContinuousLinearMap.mul_apply, e, map_zero]

end Sites

end PairOrder.Nodal
