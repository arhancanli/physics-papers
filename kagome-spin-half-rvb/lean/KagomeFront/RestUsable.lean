/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RestAround
import KagomeFront.WholeLeft
import KagomeFront.ReduceMain

/-! # Lemma R of the repaired Lemma 8.2 for boards: the rest of the old plan is usable

`DeadW`: the dead nodes that count for whole plans.  Exceptions: the nodes behind the older line at the corner of the present ray (`Behind`), the nodes on `y ≥ 2` if the edges on `y = 1` are cut (`Roof`)
and, if the lost edge is the overshoot over a first ray of one edge (`i / 3 = K`), the nodes on `x + y ≥ 4` if the edge from `(3, 0)` to `(2, 1)` is cut (`Fence`).
`rest_usable`: no node of the old plan behind its `k`-th corner, and no end of an overshoot there, is dead in this sense, if `k ≥ 2` or the first ray has at least six edges. -/

namespace KagomeFront

open Pic

namespace Pic

/-- the coarse edge from `P` to `Q` belongs to the last `M` edges of the chain, or `Q` is the end of the older line at the corner `P` of the chain -/
def Cut (A : ℕ → ℤ) (M : ℕ) (P Q : ℤ × ℤ) : Prop :=
  ∃ j, j < M ∧ ((nd A (j + 1) = P ∧ nd A j = Q) ∨ (nd A (j + 1) = Q ∧ nd A j = P) ∨ (A j ≠ out A j ∧ nd A j = P ∧ nd A j + u (A j) = Q))

/-- the edges on the line `y = 1` above the lost edge `(e, e + 1)` are cut; `m`: edges of the present ray behind the lost edge -/
def Roof (A : ℕ → ℤ) (M : ℕ) (e m hi : ℤ) : Prop := ∀ x : ℤ, -(min m 2) ≤ x → x ≤ hi → Cut A M (e + x, 1) (e + x - 1, 1)

/-- the edge from `(e + 2, 0)` to `(e + 1, 1)` is cut -/
def Fence (A : ℕ → ℤ) (M : ℕ) (e : ℤ) : Prop := Cut A M (e + 2, 0) (e + 1, 1)

/-- the dead nodes that count for whole plans; `r`: edges of the present ray before the front, `K`: edges of the first ray ahead, `i`: the lost step -/
def DeadW (A : ℕ → ℤ) (M r K i : ℕ) (q : ℤ × ℤ) : Prop := dead 3 i q = true ∧
  ¬ Behind (A r) ((r : ℤ) + (i / 3 : ℕ)) (q.1 - (i / 3 : ℕ), q.2) ∧
  ¬ (2 ≤ q.2 ∧ Roof A M (i / 3 : ℕ) ((r : ℤ) + (i / 3 : ℕ)) (if i / 3 = K then 1 else 2)) ∧
  ¬ (i / 3 = K ∧ 3 ≤ q.1 - (i / 3 : ℕ) + q.2 ∧ Fence A M (i / 3 : ℕ))

theorem rest_mem {P : ℤ × ℤ} {Z : List ℤ} {e : ℤ} {q : ℤ × ℤ} (h : q ∈ (nodes P Z).tail ++ tips P (Z ++ [e])) :
    ∃ t, t < Z.length ∧ ∃ c, 1 ≤ c ∧ q = node P Z t + ku c (Z.getD t 0) := by
  rcases List.mem_append.1 h with h | h
  · cases Z with
    | nil => simp [nodes] at h
    | cons d ds =>
      obtain ⟨t, t1, t2⟩ := mem_nodes_iff.1 (show q ∈ nodes (P + u d) ds from h)
      refine ⟨t, by rw [List.length_cons]; omega, 1, le_rfl, ?_⟩
      rw [ku_head 0, ku_nil, ← node_succ (d :: ds) P t (by rw [List.length_cons]; omega), t2]; rfl
  · obtain ⟨s, s1, -, s3⟩ := mem_tips_iff.1 h
    rw [List.length_append, List.length_singleton] at s1
    refine ⟨s, by omega, 2, by omega, ?_⟩
    rw [s3, node_append_left Z [e] P (s + 1) (by omega), List.getD_append _ _ _ _ (by omega), node_succ Z P s (by omega), ku_head 1, ku_head 0, ku_nil]

end Pic

namespace Board

theorem cut_a (B : Board) {m : ℕ} {P Q : ℤ × ℤ} (h1 : B.a ≤ m) (h2 : m < B.o) (p1 : B.turned.p m = P) (p2 : B.turned.p (m + 1) = Q) :
    Cut B.back (B.o - B.a) P Q ∧ Cut B.back (B.o - B.a) Q P := by
  have e1 : nd B.back (B.o - m - 1 + 1) = P := by rw [B.nd_turned _ (by omega), show B.o - (B.o - m - 1 + 1) = m by omega]; exact p1
  have e2 : nd B.back (B.o - m - 1) = Q := by rw [B.nd_turned _ (by omega), show B.o - (B.o - m - 1) = m + 1 by omega]; exact p2
  exact ⟨⟨B.o - m - 1, by omega, Or.inl ⟨e1, e2⟩⟩, ⟨B.o - m - 1, by omega, Or.inr (Or.inl ⟨e1, e2⟩)⟩⟩

theorem cut_b (B : Board) {m : ℕ} {P Q : ℤ × ℤ} (h1 : B.a < m) (h2 : m ≤ B.o) (ne : B.turned.D (m - 1) ≠ B.turned.D m) (p1 : B.turned.p m = P)
    (p2 : B.turned.p m + u (B.turned.D (m - 1)) = Q) : Cut B.back (B.o - B.a) P Q := by
  have e1 : nd B.back (B.o - m) = B.turned.p m := by rw [B.nd_turned _ (by omega), show B.o - (B.o - m) = m by omega]
  have e2 : B.back (B.o - m) = B.turned.D (m - 1) := by rw [B.back_turned (by omega), show B.o - (B.o - m + 1) = m - 1 by omega]
  have e3 : out B.back (B.o - m) = B.turned.D m := by rw [B.out_turned (by omega), show B.o - (B.o - m) = m by omega]
  exact ⟨B.o - m, by omega, Or.inr (Or.inr ⟨by rw [e2, e3]; exact ne, by rw [e1]; exact p1, by rw [e1, e2]; exact p2⟩)⟩

/-- the hypotheses of Lemma R hold on every board of (8.1) -/
theorem Good.around {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.Good l r T N J₀) (hJ : 26 * 616177 ≤ J₀) (h2 : 2 ≤ l.length) :
    ∃ s, (s = B.o - r ∧ r < B.o - B.a ∨ s = B.o - 4 ∧ r = B.o - B.a) ∧ B.turned.Around B.gt B.a s B.o (l.headD 0) := by
  obtain ⟨L, L', q, rfl⟩ : ∃ L L' q, l = L :: L' :: q := by
    match l, h2 with
    | L :: L' :: q, _ => exact ⟨L, L', q, rfl⟩
  have len : 1 ≤ L ∧ Rest (L' :: q) := h.lengths
  have hL := len.1
  have hR := rest_ge len.2
  have hL' : 2 ≤ L' := hR L' (by simp)
  have h34 := h.far
  have ao := B.a_le
  have on := B.o_lt
  have num := h.rays.1
  obtain ⟨s, rel, as, so, old⟩ : ∃ s, (s = B.o - r ∧ r < B.o - B.a ∨ s = B.o - 4 ∧ r = B.o - B.a) ∧ B.a < s ∧ s ≤ B.o ∧ ∀ j, s ≤ j → j < B.o → B.turned.D j = 0 := by
    have st : ∀ j, j < r → B.back j = 0 := by
      rcases h.cls with ⟨-, C⟩ | ⟨-, C, -⟩
      · exact C.straight
      · exact C
    have old : ∀ j, B.o - r ≤ j → B.a ≤ j → j < B.o → B.turned.D j = 0 := fun j j1 j0 j2 => by
      have := st (B.o - 1 - j) (by omega)
      rwa [B.back_turned (by omega), show B.o - (B.o - 1 - j + 1) = j by omega] at this
    rcases h.cls with ⟨hr, -⟩ | ⟨hr, -⟩
    · exact ⟨B.o - r, Or.inl ⟨rfl, hr⟩, by omega, by omega, fun j j1 j2 => old j j1 (by omega) j2⟩
    · exact ⟨B.o - 4, Or.inr ⟨rfl, hr⟩, by omega, by omega, fun j j1 j2 => old j (by omega) (by omega) j2⟩
  have lenl : (dirs 0 (L :: L' :: q)).length = L + (L' + (dirs (0 - 1 - 1) q).length) := by simp [dirs]
  have dir : ∀ t, t < B.n - B.o → B.turned.D (B.o + t) = (dirs 0 (L :: L' :: q)).getD t 0 := fun t ht => by
    have := h.rays.2 t ht
    change B.Γ.D (B.o + t) - B.Γ.D B.o = _
    omega
  have g0 : ∀ t, t < L → (dirs 0 (L :: L' :: q)).getD t 0 = 0 := fun t ht => by
    simp [dirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, ht]
  have g1 : (dirs 0 (L :: L' :: q)).getD L 0 = -1 := by
    simp [dirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, show 0 < L' by omega]
  have g2 : (dirs 0 (L :: L' :: q)).getD (L + 1) 0 = -1 := by
    simp [dirs, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate, show 1 < L' by omega]
  have flat : ∀ j, s ≤ j → j < B.o + L → B.turned.D j = 0 := by
    intro j j1 j2
    by_cases hj : j < B.o
    · exact old j j1 hj
    · obtain ⟨t, rfl⟩ : ∃ t, j = B.o + t := ⟨j - B.o, by omega⟩
      rw [dir t (by omega), g0 t (by omega)]
  have ps : B.turned.p s = ((s : ℤ) - B.o, 0) := by
    have st := B.turned.straight (i := s) (q := B.o - s) (e := 0) (by omega) (fun j hj => flat _ (by omega) (by omega)) (B.o - s) le_rfl
    rw [show s + (B.o - s) = B.o by omega, B.turned_front, show ku (B.o - s) 0 = (((B.o - s : ℕ) : ℤ), 0) by unfold ku; norm_num [ux, uy]] at st
    have b1 := congrArg Prod.fst st
    have b2 := congrArg Prod.snd st
    simp only [Prod.fst_add, Prod.snd_add] at b1 b2
    exact pt.2 ⟨by omega, by omega⟩
  -- the older line at a corner of the chain ends neither on the plan nor on the chain in front of it
  have key : ∀ k, B.a < k → k ≤ B.o → B.turned.D (k - 1) ≠ B.turned.D k → ∀ j, k ≤ j → j ≤ B.n → B.turned.p j ≠ B.turned.p k + u (B.turned.D (k - 1)) := by
    intro k k1 k2 ne j j1 j2 c
    have li := (h.chain (B.o - k) (by omega)).line
    rw [B.nd_turned _ (by omega), B.back_turned (by omega), B.out_turned (by omega), show B.o - (B.o - k + 1) = k - 1 by omega, show B.o - (B.o - k) = k by omega] at li
    refine li ne ?_
    rw [← c]
    by_cases hj : j ≤ B.o
    · exact Or.inr (Or.inl ⟨B.o - j, by omega, by rw [B.nd_turned _ (by omega), show B.o - (B.o - j) = j by omega]⟩)
    · left
      obtain ⟨t, rfl⟩ : ∃ t, j = B.o + t := ⟨j - B.o, by omega⟩
      have ht : t ≤ (dirs 0 (L :: L' :: q)).length := by omega
      rw [plan_node h.rays ht]
      exact List.mem_filter.2 ⟨List.mem_append_left _ (nodes_prefix ⟨_, rfl⟩ (mem_nodes _ _ _ ht)), decide_eq_true (Or.inl rfl)⟩
  refine ⟨s, rel, ?_⟩
  show B.turned.Around B.gt B.a s B.o L
  refine
    { tail := { lt := by omega, low := ?_, high := ?_, right := ?_, last := ?_ }
      a_lt := by omega
      so := by omega
      front := B.turned_front
      flat := flat
      K1 := hL
      long := by omega
      turn1 := by rw [dir L (by omega), g1]
      two := by rw [show B.o + L + 1 = B.o + (L + 1) by omega, dir (L + 1) (by omega), g2]
      typ := ?_
      tips := turned_tips h.tips
      older := ?_
      olders := ?_
      away := ?_ }
  · intro i hi
    rw [turned_adv, turned_adv]; have := B.base i hi; omega
  · intro i hi
    rw [turned_adv, turned_adv]; have := B.target i hi; omega
  · intro k k1 k2
    by_cases hk : k + 1 < B.o + L
    · left; rw [flat _ (by omega) hk, flat _ k1 (by omega)]
    · have := B.right k (by omega) k2
      change B.Γ.D (k + 1) - B.Γ.D B.o = B.Γ.D k - B.Γ.D B.o ∨ B.Γ.D (k + 1) - B.Γ.D B.o = B.Γ.D k - B.Γ.D B.o - 1
      omega
  · intro k hk
    have := B.last k hk
    change B.Γ.D k - B.Γ.D B.o = B.g - B.Γ.D B.o
    omega
  · rcases rel with ⟨e, hr⟩ | ⟨e, hr⟩
    · rcases h.cls with ⟨-, C⟩ | ⟨hr', -⟩
      · subst e
        have back : B.back r = B.turned.D (B.o - r - 1) := by rw [B.back_turned (by omega)]; rfl
        have t := (h.chain r hr).turn
        have c := C.corner
        rw [B.out_turned (by omega), flat _ le_rfl (by omega), back] at t
        rw [back] at c
        omega
      · omega
    · rcases h.cls with ⟨hr', -⟩ | ⟨-, C, -⟩
      · omega
      · have := C (B.o - 1 - (s - 1)) (by omega)
        rw [B.back_turned (by omega), show B.o - (B.o - 1 - (s - 1) + 1) = s - 1 by omega] at this
        exact Or.inr (Or.inr (Or.inr ⟨this, by omega⟩))
  · intro hD j j1 j2
    have := key s (by omega) (by omega) (by rw [hD, flat _ le_rfl (by omega)]; norm_num) j j1 j2
    rw [ps, hD, show u (-2) = (0, -1) by decide] at this
    intro c
    exact this (by rw [c]; exact Prod.ext (by dsimp only [Prod.fst_add]; omega) (by simp))
  · intro k k1 k2 ne j j1 j2
    exact key k k1 (by omega) ne j (by omega) j2
  · intro i hi
    have c := h.cheap
    have hT : T = 0 ∨ T = 1 := by exact h.cls.type
    have oc := old_ge ⟨true, L :: L' :: q, 0⟩ (T := T) (N := N) hT (fun x hx => hR x hx)
    have su := dirs_length (L :: L' :: q) 0
    have lp := (B.Γ.lip B.g B.o (B.n - B.o) (by omega)).2
    rw [show B.o + (B.n - B.o) = B.n by omega] at lp
    have sl := B.slit i hi
    rw [turned_adv]
    dsimp only at oc
    push_cast at c
    have oc' : 616177 * ((L :: L' :: q).sum : ℤ) ≤ (oldCost ⟨true, L :: L' :: q, 0⟩ T N : ℤ) + 14 * 616177 := by exact_mod_cast oc
    omega

end Board

/-- **Lemma R for boards**: the rest of the old plan behind its `k`-th corner is usable -/
theorem rest_usable {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.Good l r T N J₀) (hJ : 26 * 616177 ≤ J₀) {k : ℕ} (h1 : 1 ≤ k) (hkl : k < l.length) (hk : 2 ≤ k ∨ 6 ≤ l.headD 0)
    {i : ℕ} (hi : i < 6) (e : ℤ) :
    ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [e]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q := by
  intro q hq ⟨d1, d2, d3, d4⟩
  obtain ⟨s, rel, A⟩ := h.around hJ (by omega)
  have hso := A.so
  have has := A.a_lt
  have h34 := h.far
  have hK1 := A.K1
  obtain ⟨t, ht, c, hc, hq'⟩ := rest_mem hq
  have app : dirs 0 l = dirs 0 (l.take k) ++ dirs (-k) (l.drop k) := by
    have := dirs_append (l.take k) (l.drop k) 0
    rwa [List.take_append_drop, List.length_take, min_eq_left (by omega), zero_sub] at this
  have hX : l.headD 0 ≤ (dirs 0 (l.take k)).length := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    cases l with
    | nil => simp
    | cons L l' => simp [dirs]
  have dz := dirs_le (l.drop k) (-k) t ht
  have num := h.rays.1
  rw [app, List.length_append] at num
  have hp : B.turned.p (B.o + ((dirs 0 (l.take k)).length + t)) = node (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k)) t := by
    rw [Board.plan_node h.rays (by rw [app, List.length_append]; omega), app, node_append_right, lastNode_eq]
  have hD : B.turned.D (B.o + ((dirs 0 (l.take k)).length + t)) = (dirs (-k) (l.drop k)).getD t 0 := by
    have := h.rays.2 ((dirs 0 (l.take k)).length + t) (by omega)
    rw [app, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left] at this
    change B.Γ.D _ - B.Γ.D B.o = _
    omega
  rw [← hp, ← hD] at hq'
  rw [← hD] at dz
  obtain ⟨E1, E2, E3, E4, E5, E6, E7⟩ := dead_near hi d1
  rcases A.rest_point (h := B.o + ((dirs 0 (l.take k)).length + t)) (by omega) (by omega) (by omega) hc hi (by omega) hq' d1 with b | ⟨b1, b2⟩ | ⟨b1, b2, k', k1, k2, k3, k4, k5, k6⟩
  · rcases rel with ⟨e, hr⟩ | ⟨e, hr⟩
    · subst e
      have back : B.back r = B.turned.D (B.o - r - 1) := by rw [B.back_turned (by omega)]; rfl
      rw [show (B.o : ℤ) - ((B.o - r : ℕ) : ℤ) = r by omega, ← back] at b; exact d2 b
    · exfalso
      unfold Behind at b
      split_ifs at b <;> dsimp only at b <;> omega
  · refine d3 ⟨b1, fun x x1 x2 => ?_⟩
    have x3 : x ≤ 2 := by split_ifs at x2 <;> omega
    have x4 : ((i / 3 : ℕ) : ℤ) + x ≤ (l.headD 0 : ℕ) + 1 := by split_ifs at x2 <;> omega
    obtain ⟨m, m1, m2, m3⟩ := b2 ((i / 3 : ℕ) + x) (by omega) x4 (by omega) (by omega)
    rcases m3 with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c0, c1, c2, c3⟩
    · exact (B.cut_a m1 (by omega) c1 c2).1
    · exact (B.cut_a m1 (by omega) c1 c2).2
    · exact B.cut_b c0 (by omega) c2 c1 c3
  · have eE : i / 3 = 1 := by omega
    refine d4 ⟨b1, by omega, ?_⟩
    rw [eE]
    exact (B.cut_a (m := k') (by omega) (by omega) k4 k5).1

/-- the base path stays more than twelve steps behind every node of the old plan (hypothesis (G3)) -/
theorem Board.Good.base_far {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (h : B.Good l r T N J₀) (hJ : 26 * 616177 ≤ J₀) {i j : ℕ} (hi : i ≤ B.a) (h1 : B.o ≤ j) (h2 : j ≤ B.n) :
    advance B.g (B.Γ.p i) + 12 ≤ advance B.g (B.Γ.p j) := by
  have hT : T = 0 ∨ T = 1 := by exact h.cls.type
  have hR : ∀ x ∈ l.tail, 2 ≤ x := by
    intro x hx
    match l, h.lengths with
    | [_], _ => simp at hx
    | _ :: L' :: q, le => exact rest_ge le.2 x hx
  have oc : 616177 * (l.sum : ℤ) ≤ (oldCost ⟨true, l, 0⟩ T N : ℤ) + 14 * 616177 := by exact_mod_cast old_ge ⟨true, l, 0⟩ (T := T) (N := N) hT hR
  have su := dirs_length l 0
  have num := h.rays.1
  have c := h.cheap
  have on := B.o_lt
  have lp := (B.Γ.lip B.g j (B.n - j) (by omega)).2
  rw [show j + (B.n - j) = B.n by omega] at lp
  have sl := B.slit i hi
  push_cast at c
  omega

end KagomeFront
