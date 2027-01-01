import Doped.Local

/-!
# Frames, and products over all sites

A family `Y i` with `(Y i)⁺ Y j = [i = j] P` for a projection `P`. `mv S Y m = ∑ i ∈ S, Y (m i) (Y i)⁺` turns `i` into `m i`. All terms of the
Hamiltonian that move something have this form, on one, two or four sites.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

section Lists
variable {M V K : Type*}

theorem pull [Monoid M] {Y : M} {g g' : V → M} {v : V} : ∀ l : List V, l.Nodup → v ∈ l → (∀ u ∈ l, u ≠ v → Commute Y (g u)) → Y * g v = g' v →
    (∀ u ∈ l, u ≠ v → g u = g' u) → Y * (l.map g).prod = (l.map g').prod
  | [], _, h, _, _, _ => by simp at h
  | a :: l, hn, h, hc, hv, he => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    by_cases ha : a = v
    · subst ha
      rw [← mul_assoc, hv]
      congr 2
      exact List.map_congr_left fun u hu => he u (List.mem_cons_of_mem _ hu) fun h => hn.1 (h ▸ hu)
    · have hl : v ∈ l := by simpa [Ne.symm ha] using h
      rw [← mul_assoc, (hc a List.mem_cons_self ha).eq, mul_assoc, he a List.mem_cons_self ha,
        pull l hn.2 hl (fun u hu => hc u (List.mem_cons_of_mem _ hu)) hv fun u hu => he u (List.mem_cons_of_mem _ hu)]

theorem pull_zero [MonoidWithZero M] {Y : M} {g : V → M} {v : V} : ∀ l : List V, l.Nodup → v ∈ l → (∀ u ∈ l, u ≠ v → Commute Y (g u)) → Y * g v = 0 →
    Y * (l.map g).prod = 0
  | [], _, h, _, _ => by simp at h
  | a :: l, hn, h, hc, hv => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.prod_cons]
    by_cases ha : a = v
    · subst ha; rw [← mul_assoc, hv, zero_mul]
    · have hl : v ∈ l := by simpa [Ne.symm ha] using h
      rw [← mul_assoc, (hc a List.mem_cons_self ha).eq, mul_assoc,
        pull_zero l hn.2 hl (fun u hu => hc u (List.mem_cons_of_mem _ hu)) hv, mul_zero]

/-- An ordered product of sums is the sum of the ordered products. -/
theorem prod_of_sums [Semiring M] [Fintype V] [DecidableEq V] [DecidableEq K] (g : V → K → M) (T : V → Finset K) (d : V → K) : ∀ l : List V, l.Nodup →
    (l.map fun v => ∑ k ∈ T v, g v k).prod = ∑ b ∈ Fintype.piFinset fun v => if v ∈ l then T v else {d v}, (l.map fun v => g v (b v)).prod
  | [], _ => by
    have : (Fintype.piFinset fun v : V => if v ∈ ([] : List V) then T v else {d v}) = {d} := by
      ext b; simp [Fintype.mem_piFinset, funext_iff]
    rw [this]; simp
  | v :: l, hn => by
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.prod_cons, prod_of_sums g T d l hn.2, sum_mul_sum, ← sum_product']
    symm
    refine sum_nbij' (fun b => (b v, Function.update b v (d v))) (fun q => Function.update q.2 v q.1) ?_ ?_ ?_ ?_ ?_
    · intro b hb
      rw [Fintype.mem_piFinset] at hb
      rw [mem_product, Fintype.mem_piFinset]
      refine ⟨by simpa using hb v, fun u => ?_⟩
      show Function.update b v (d v) u ∈ (if u ∈ l then T u else {d u})
      by_cases hu : u = v
      · subst hu; rw [Function.update_self, if_neg hn.1]; exact mem_singleton_self _
      · rw [Function.update_of_ne hu]; simpa [hu] using hb u
    · intro q hq
      rw [mem_product, Fintype.mem_piFinset] at hq
      rw [Fintype.mem_piFinset]
      intro u
      by_cases hu : u = v
      · subst hu; rw [Function.update_self]; simpa using hq.1
      · rw [Function.update_of_ne hu]; simpa [hu] using hq.2 u
    · intro b _; simp
    · intro q hq
      rw [mem_product, Fintype.mem_piFinset] at hq
      have h1 := hq.2 v
      rw [if_neg hn.1, mem_singleton] at h1
      ext1
      · simp
      · simp only [Function.update_idem]; rw [← h1, Function.update_eq_self]
    · intro b _
      rw [List.map_cons, List.prod_cons]
      congr 2
      refine List.map_congr_left fun u hu => ?_
      have hne : u ≠ v := fun h => hn.1 (h ▸ hu)
      show g u (b u) = g u (Function.update b v (d v) u)
      rw [Function.update_of_ne hne]
end Lists

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

theorem star_inner (Z : H →L[ℂ] H) (x y : H) : ⟪star Z x, y⟫_ℂ = ⟪x, Z y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
theorem inner_star (Z : H →L[ℂ] H) (x y : H) : ⟪x, star Z y⟫_ℂ = ⟪Z x, y⟫_ℂ := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
theorem re_self (x : H) : (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; norm_cast

/-- A frame on the orbitals in `T`. -/
structure Frame {ι : Type*} [DecidableEq ι] (c : Orb L × Bool → H →L[ℂ] H) (T : Set (Orb L)) (I : Finset ι) (Y : ι → H →L[ℂ] H) (P : H →L[ℂ] H) : Prop where
  on : ∀ i, On c T (Y i)
  onP : On c T P
  orth : ∀ i ∈ I, ∀ j ∈ I, star (Y i) * Y j = if i = j then P else 0
  right : ∀ i ∈ I, Y i * P = Y i

noncomputable def mv {ι : Type*} (S : Finset ι) (Y : ι → H →L[ℂ] H) (m : ι → ι) : H →L[ℂ] H := ∑ i ∈ S, Y (m i) * star (Y i)

namespace Frame
variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {T T' : Set (Orb L)} {I S S' : Finset ι} {Y : ι → H →L[ℂ] H} {P : H →L[ℂ] H}

theorem mul (F : Frame c T I Y P) {J : Finset κ} {Z : κ → H →L[ℂ] H} {P' : H →L[ℂ] H} (G : Frame c T' J Z P') (hT : Disjoint T T') :
    Frame c (T ∪ T') (I ×ˢ J) (fun q => Y q.1 * Z q.2) (P * P') where
  on q := ((F.on _).mono Set.subset_union_left).mul ((G.on _).mono Set.subset_union_right)
  onP := (F.onP.mono Set.subset_union_left).mul (G.onP.mono Set.subset_union_right)
  orth q hq r hr := by
    rw [mem_product] at hq hr
    have h1 : Commute P (star (Z q.2)) := F.onP.comm (G.on q.2).star hT
    rw [star_mul, mul_assoc, ← mul_assoc (star (Y q.1)), F.orth _ hq.1 _ hr.1]
    by_cases e1 : q.1 = r.1
    · rw [if_pos e1, ← mul_assoc, ← h1.eq, mul_assoc, G.orth _ hq.2 _ hr.2]
      by_cases e2 : q.2 = r.2
      · rw [if_pos e2, if_pos (Prod.ext e1 e2)]
      · rw [if_neg e2, if_neg fun h => e2 (congrArg Prod.snd h), mul_zero]
    · rw [if_neg e1, if_neg fun h => e1 (congrArg Prod.fst h), zero_mul, mul_zero]
  right q hq := by
    rw [mem_product] at hq
    have h1 : Commute P (Z q.2) := F.onP.comm (G.on q.2) hT
    rw [mul_assoc, ← mul_assoc (Z q.2), ← h1.eq, mul_assoc, G.right _ hq.2, ← mul_assoc, F.right _ hq.1]

theorem pair_eq (F : Frame c T I Y P) {J : Finset κ} {Z : κ → H →L[ℂ] H} {P' : H →L[ℂ] H} (G : Frame c T' J Z P') (hT : Disjoint T T') (i' i : ι) (j' j : κ) :
    (Y i' * star (Y i)) * (Z j' * star (Z j)) = (Y i' * Z j') * star (Y i * Z j) := by
  have h1 : Commute (star (Y i)) (Z j' * star (Z j)) := (F.on i).star.comm ((G.on j').mul (G.on j).star) hT
  rw [mul_assoc, h1.eq, star_mul]; simp only [mul_assoc]

theorem mv_mul (F : Frame c T I Y P) (hS : S ⊆ I) (m : ι → ι) {j : ι} (hj : j ∈ I) : mv S Y m * Y j = if j ∈ S then Y (m j) * P else 0 := by
  rw [mv, sum_mul]
  have e : ∀ i ∈ S, Y (m i) * star (Y i) * Y j = if i = j then Y (m i) * P else 0 := fun i hi => by
    rw [mul_assoc, F.orth i (hS hi) j hj]; split_ifs <;> simp
  rw [sum_congr rfl e, sum_ite_eq']

theorem star_mv (S : Finset ι) (Y : ι → H →L[ℂ] H) (m : ι → ι) : star (mv S Y m) = ∑ i ∈ S, Y i * star (Y (m i)) := by
  rw [mv, star_sum]; exact sum_congr rfl fun i _ => by rw [star_mul, star_star]

theorem mv_mv (F : Frame c T I Y P) (hS : S ⊆ I) (hS' : S' ⊆ I) (m n : ι → ι) (hm : ∀ i ∈ S', m i ∈ I) :
    mv S Y n * mv S' Y m = mv (S'.filter fun i => m i ∈ S) Y fun i => n (m i) := by
  have rhs : mv (S'.filter fun i => m i ∈ S) Y (fun i => n (m i)) = ∑ i ∈ S', if m i ∈ S then Y (n (m i)) * star (Y i) else 0 := by rw [mv, sum_filter]
  have lhs : mv S' Y m = ∑ i ∈ S', Y (m i) * star (Y i) := rfl
  rw [rhs, lhs, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [← mul_assoc, F.mv_mul hS n (hm i hi)]
  split_ifs with h
  · rw [mul_assoc]
    have h2 : P * star (Y i) = star (Y i) := by
      have h3 := congrArg star (F.right i (hS' hi))
      have h4 : star P = P := by
        have h5 := F.orth i (hS' hi) i (hS' hi)
        rw [if_pos rfl] at h5
        rw [← h5, star_mul, star_star]
      rwa [star_mul, h4] at h3
    rw [h2]
  · rw [zero_mul]

theorem star_mv_mv (F : Frame c T I Y P) (hS : S ⊆ I) (m : ι → ι) (hm : ∀ i ∈ S, m i ∈ I) (inj : Set.InjOn m S) :
    star (mv S Y m) * mv S Y m = mv S Y id := by
  rw [star_mv, mv, mul_sum, mv]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_mul, sum_eq_single_of_mem j hj]
  · rw [← mul_assoc, mul_assoc (Y j), F.orth _ (hm j hj) _ (hm j hj), if_pos rfl, F.right j (hS hj)]; rfl
  · intro i hi hij
    rw [← mul_assoc, mul_assoc (Y i), F.orth _ (hm i hi) _ (hm j hj), if_neg fun h => hij (inj hi hj h), mul_zero, zero_mul]

theorem star_mv_id (S : Finset ι) (Y : ι → H →L[ℂ] H) : star (mv S Y id) = mv S Y id := by rw [star_mv]; rfl

theorem inner_id (S : Finset ι) (Y : ι → H →L[ℂ] H) (x : H) : ⟪x, mv S Y id x⟫_ℂ = ∑ i ∈ S, ⟪star (Y i) x, star (Y i) x⟫_ℂ := by
  rw [mv, ContinuousLinearMap.sum_apply, inner_sum]
  exact sum_congr rfl fun i _ => by rw [ContinuousLinearMap.mul_apply, star_inner]; rfl

theorem norm_id_le (F : Frame c T I Y P) (hS : S ⊆ I) (x : H) : ‖mv S Y id x‖ ≤ ‖x‖ := by
  have h1 : star (mv S Y id) * mv S Y id = mv S Y id := F.star_mv_mv hS id (fun i hi => hS hi) fun _ _ _ _ h => h
  have h2 : ‖mv S Y id x‖ ^ 2 = (⟪x, mv S Y id x⟫_ℂ).re := by
    rw [← re_self, ← inner_star, ← ContinuousLinearMap.mul_apply, h1]
  have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (mv S Y id x))
  by_contra h
  push_neg at h
  nlinarith [norm_nonneg x, norm_nonneg (mv S Y id x)]

theorem norm_mv_le (F : Frame c T I Y P) (hS : S ⊆ I) (m : ι → ι) (hm : ∀ i ∈ S, m i ∈ I) (inj : Set.InjOn m S) (x : H) : ‖mv S Y m x‖ ≤ ‖x‖ := by
  have h2 : ‖mv S Y m x‖ ^ 2 = (⟪x, mv S Y id x⟫_ℂ).re := by
    rw [← re_self, ← inner_star, ← ContinuousLinearMap.mul_apply, F.star_mv_mv hS m hm inj]
  have h3 := (Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) x (mv S Y id x))
  have h4 := F.norm_id_le hS x
  refine abs_le_of_sq_le_sq' ?_ (norm_nonneg x) |>.2
  nlinarith [norm_nonneg x]

/-- `G - B ≥ 0`. -/
theorem id_sub_nonneg (m : ι → ι) (hm : ∀ i ∈ S, m i ∈ S) (inv : ∀ i ∈ S, m (m i) = i) (x : H) :
    0 ≤ (⟪x, (mv S Y id - mv S Y m) x⟫_ℂ).re := by
  have e : 2 * (⟪x, (mv S Y id - mv S Y m) x⟫_ℂ).re = ∑ i ∈ S, ‖star (Y i) x - star (Y (m i)) x‖ ^ 2 := by
    have e1 : ∀ i, ‖star (Y i) x - star (Y (m i)) x‖ ^ 2 = ‖star (Y i) x‖ ^ 2 + ‖star (Y (m i)) x‖ ^ 2 - 2 * (⟪star (Y (m i)) x, star (Y i) x⟫_ℂ).re := fun i => by
      rw [← re_self, ← re_self (star (Y i) x), ← re_self (star (Y (m i)) x), inner_sub_left, inner_sub_right, inner_sub_right]
      have := inner_conj_symm (𝕜 := ℂ) (star (Y (m i)) x) (star (Y i) x)
      have := congrArg Complex.re this
      rw [Complex.conj_re] at this
      simp only [Complex.sub_re]; linarith
    have e2 : ∑ i ∈ S, ‖star (Y (m i)) x‖ ^ 2 = ∑ i ∈ S, ‖star (Y i) x‖ ^ 2 :=
      sum_nbij' m m hm hm inv inv fun _ _ => rfl
    have t1 : ∀ i, (⟪x, (Y (id i) * star (Y i)) x⟫_ℂ).re = ‖star (Y i) x‖ ^ 2 := fun i => by
      rw [ContinuousLinearMap.mul_apply, ← star_inner, id, re_self]
    have t2 : ∀ i, ⟪x, (Y (m i) * star (Y i)) x⟫_ℂ = ⟪star (Y (m i)) x, star (Y i) x⟫_ℂ := fun i => by
      rw [ContinuousLinearMap.mul_apply, ← star_inner]
    simp only [e1]
    rw [sum_sub_distrib, sum_add_distrib, e2, ← mul_sum, ContinuousLinearMap.sub_apply, inner_sub_right, mv, mv, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.sum_apply, inner_sum, inner_sum, Complex.sub_re, Complex.re_sum, Complex.re_sum]
    simp only [t1, t2]
    ring
  have : 0 ≤ ∑ i ∈ S, ‖star (Y i) x - star (Y (m i)) x‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith
end Frame

/-! ### Neighbours -/

theorem step_ne (hL : 3 ≤ L) (j : Fin 3) : (step j : Site L) ≠ 0 := fun h => by
  have := congrFun h j
  rw [step, Pi.single_eq_same, Pi.zero_apply, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this; omega
theorem step_add_ne (hL : 3 ≤ L) (i j : Fin 3) : (step i + step j : Site L) ≠ 0 := fun h => by
  have := congrFun h i
  rw [step, step, Pi.add_apply, Pi.single_eq_same, Pi.zero_apply] at this
  by_cases hij : i = j
  · subst hij
    rw [Pi.single_eq_same, one_add_one_eq_two, ← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd two_pos this; omega
  · rw [Pi.single_eq_of_ne hij, add_zero, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd one_pos this; omega
theorem step_inj (hL : 3 ≤ L) {i j : Fin 3} (h : (step i : Site L) = step j) : i = j := by
  by_contra hij
  have := congrFun h i
  rw [step, step, Pi.single_eq_same, Pi.single_eq_of_ne hij, ← Nat.cast_one, ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd one_pos this; omega
theorem ne_step (hL : 3 ≤ L) (v : Site L) (j : Fin 3) : v ≠ v + step j := fun h => step_ne hL j (left_eq_add.mp h)

theorem corners (hL : 3 ≤ L) {i j : Fin 3} (h : i ≠ j) (v : Site L) : v ≠ v + step i ∧ v ≠ v + step i + step j ∧ v + step i ≠ v + step i + step j ∧
    v ≠ v + step j ∧ v + step i ≠ v + step j ∧ v + step i + step j ≠ v + step j := by
  refine ⟨ne_step hL _ _, fun e => ?_, ne_step hL _ _, ne_step hL _ _, fun e => ?_, fun e => ?_⟩
  · rw [add_assoc] at e; exact step_add_ne hL i j (left_eq_add.mp e)
  · exact h (step_inj hL (add_left_cancel e))
  · rw [add_right_comm] at e; exact ne_step hL _ _ e.symm

/-! ### The terms of the Hamiltonian -/

section
variable (he : Electrons c vac)
include he

theorem siteFrame (v : Site L) : Frame c (at' v) evens (X c v) (vacant c v) where
  on := on_X he v
  onP := on_vacant he v
  orth _ hA _ hB := X_orth he v hA hB
  right A _ := X_vacant he v A

theorem good_eq (v : Site L) : good c v = mv evens (X c v) id := sum_congr rfl fun A _ => swap_eq he v A A

/-- The sets of two sites between which `hop` (`b = false`) and `pairOut` (`b = true`) act. -/
def Act (j : Fin 3) (b : Bool) : Finset (Finset Slot × Finset Slot) :=
  (evens ×ˢ evens).filter fun q => (if b then site ∈ q.1 else site ∉ q.1) ∧ site ∈ q.2 ∧ (fwd j ∈ q.1 ↔ bwd j ∉ q.2)
def turn (j : Fin 3) (q : Finset Slot × Finset Slot) : Finset Slot × Finset Slot := (q.1 ∆ {site, fwd j}, q.2 ∆ {site, bwd j})
omit he in
theorem Act_sub (j : Fin 3) (b : Bool) : Act j b ⊆ evens ×ˢ evens := filter_subset _ _
omit he in
theorem turn_mem (j : Fin 3) {q : Finset Slot × Finset Slot} (hq : q ∈ evens ×ˢ evens) : turn j q ∈ evens ×ˢ evens := by
  rw [mem_product] at hq ⊢
  exact ⟨toggle_even _ hq.1 _ _ (by simp), toggle_even _ hq.2 _ _ (by simp)⟩
omit he in
theorem turn_turn (j : Fin 3) (q : Finset Slot × Finset Slot) : turn j (turn j q) = q := Prod.ext (toggle_toggle _ _) (toggle_toggle _ _)
omit he in
theorem turn_inj (j : Fin 3) (S : Set (Finset Slot × Finset Slot)) : Set.InjOn (turn j) S := fun q _ r _ h => by
  rw [← turn_turn j q, h, turn_turn]

theorem pairFrame {v w : Site L} (h : v ≠ w) : Frame c (at' v ∪ at' w) (evens ×ˢ evens) (fun q => X c v q.1 * X c w q.2) (vacant c v * vacant c w) :=
  (siteFrame he v).mul (siteFrame he w) (at_disj h)

theorem hop_eq {v : Site L} {j : Fin 3} (h : v ≠ v + step j) : hop c v j = mv (Act j false) (fun q => X c v q.1 * X c (v + step j) q.2) (turn j) := by
  rw [hop, mv, Act, sum_filter, sum_product]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  rw [swap_eq he, swap_eq he, (siteFrame he v).pair_eq (siteFrame he (v + step j)) (at_disj h)]
  exact if_congr (by simp) rfl rfl

theorem pairOut_eq {v : Site L} {j : Fin 3} (h : v ≠ v + step j) : pairOut c v j = mv (Act j true) (fun q => X c v q.1 * X c (v + step j) q.2) (turn j) := by
  rw [pairOut, mv, Act, sum_filter, sum_product]
  refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => ?_
  rw [swap_eq he, swap_eq he, (siteFrame he v).pair_eq (siteFrame he (v + step j)) (at_disj h)]
  exact if_congr (by simp) rfl rfl

theorem norm_hop_le {v : Site L} {j : Fin 3} (h : v ≠ v + step j) (x : H) : ‖hop c v j x‖ ≤ ‖x‖ := by
  rw [hop_eq he h]
  exact (pairFrame he h).norm_mv_le (Act_sub j _) _ (fun q hq => turn_mem j (Act_sub j _ hq)) (turn_inj j _) x

/-- The four corners of a face. -/
abbrev Four := ((Finset Slot × Finset Slot) × Finset Slot) × Finset Slot
def Face (i j : Fin 3) : Finset Four := (((evens ×ˢ evens) ×ˢ evens) ×ˢ evens).filter fun q => Closed i j q.1.1.1 q.1.1.2 q.1.2 q.2
def turnFace (i j : Fin 3) (q : Four) : Four :=
  (((q.1.1.1 ∆ {fwd i, fwd j}, q.1.1.2 ∆ {bwd i, fwd j}), q.1.2 ∆ {bwd i, bwd j}), q.2 ∆ {fwd i, bwd j})
omit he in
theorem turnFace_mem {i j : Fin 3} (h : i ≠ j) {q : Four} (hq : q ∈ Face i j) : turnFace i j q ∈ Face i j := by
  simp only [Face, turnFace, mem_filter, mem_product] at hq ⊢
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, a, b, d, e⟩ := hq
  refine ⟨⟨⟨⟨toggle_even _ h1 _ _ (by simpa using h), toggle_even _ h2 _ _ (by simp)⟩, toggle_even _ h3 _ _ (by simpa using h)⟩, toggle_even _ h4 _ _ (by simp)⟩, ?_⟩
  simp only [Closed, toggle_mem, fwd.injEq, bwd.injEq, reduceCtorEq, h, h.symm, or_false, false_or, true_or, or_true, not_true, not_false_iff, iff_true, iff_false]
  tauto
omit he in
theorem turnFace_turnFace (i j : Fin 3) (q : Four) : turnFace i j (turnFace i j q) = q := by simp only [turnFace, toggle_toggle]

theorem faceFrame {v w x y : Site L} (h1 : v ≠ w) (h2 : v ≠ x) (h3 : w ≠ x) (h4 : v ≠ y) (h5 : w ≠ y) (h6 : x ≠ y) :
    Frame c (at' v ∪ at' w ∪ at' x ∪ at' y) (((evens ×ˢ evens) ×ˢ evens) ×ˢ evens) (fun q : Four => X c v q.1.1.1 * X c w q.1.1.2 * X c x q.1.2 * X c y q.2)
      (vacant c v * vacant c w * vacant c x * vacant c y) :=
  (((pairFrame he h1).mul (siteFrame he x) (Set.disjoint_union_left.mpr ⟨at_disj h2, at_disj h3⟩))).mul (siteFrame he y)
    (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨at_disj h4, at_disj h5⟩, at_disj h6⟩)

theorem four_eq {v w x y : Site L} (h1 : v ≠ w) (h2 : v ≠ x) (h3 : w ≠ x) (h4 : v ≠ y) (h5 : w ≠ y) (h6 : x ≠ y) (A' A B' B C' C D' D : Finset Slot) :
    swap c v A' A * swap c w B' B * swap c x C' C * swap c y D' D = (X c v A' * X c w B' * X c x C' * X c y D') * star (X c v A * X c w B * X c x C * X c y D) := by
  rw [swap_eq he, swap_eq he, swap_eq he, swap_eq he, (siteFrame he v).pair_eq (siteFrame he w) (at_disj h1)]
  have F2 := pairFrame he h1
  have F3 := F2.mul (siteFrame he x) (Set.disjoint_union_left.mpr ⟨at_disj h2, at_disj h3⟩)
  have e1 := F2.pair_eq (siteFrame he x) (Set.disjoint_union_left.mpr ⟨at_disj h2, at_disj h3⟩) (A', B') (A, B) C' C
  have e2 := F3.pair_eq (siteFrame he y) (Set.disjoint_union_left.mpr ⟨Set.disjoint_union_left.mpr ⟨at_disj h4, at_disj h5⟩, at_disj h6⟩) ((A', B'), C') ((A, B), C) D' D
  simp only at e1 e2
  rw [e1, e2]
end

end Doped
