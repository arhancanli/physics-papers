/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeLeft
import KagomeFront.LegalPicture
import KagomeFront.ReduceMain
import KagomeFront.Spiral

/-! # The hypotheses of `unit` from the invariant

`Board.lengths`: a plan whose front is nine steps before the target line has `Lengths` (statement `LengthsOfSafe`, for every number of rays).  `Board.Fine.picture`: the chain of a board with `Fine` has
all local properties `Far`.  `Board.Fine.good`: the hypotheses `Board.Good` of (8.1).  One hypothesis cannot come from `Fine`: `low`, the last 34 edges of the chain have directions `≥ g - 1`; it says that these edges
were cut in the present phase or in the one before (`Board.Tagged`). -/

namespace KagomeFront

open Pic

/-- behind a part `z` of the plan the direction is lower than on it -/
theorem dirs_high : ∀ (z : List ℕ) (d : ℤ) (t : ℕ), t < z.sum → d - z.length < (dirs d z).getD t 0
  | [], _, _, h => by simp at h
  | q :: z, d, t, h => by
    change _ < (List.replicate q d ++ dirs (d - 1) z).getD t 0
    rw [List.sum_cons] at h
    rcases Nat.lt_or_ge t q with c | c
    · rw [List.getD_append _ _ _ _ (by rw [List.length_replicate]; exact c)]
      have : (List.replicate q d).getD t 0 = d := by simp [List.getD, List.getElem?_replicate, c]
      rw [this, List.length_cons]; push_cast; omega
    · rw [List.getD_append_right _ _ _ _ (by rw [List.length_replicate]; exact c), List.length_replicate]
      have := dirs_high z (d - 1) (t - q) (by omega)
      rw [List.length_cons]; push_cast; linarith

theorem rest_mk {M : ℕ} (hM : 7 ≤ M) : ∀ z : List ℕ, (∀ q ∈ z, 2 ≤ q) → Rest (z ++ [M])
  | [], _ => hM
  | [q], h => ⟨h q (by simp), hM⟩
  | q :: q' :: z, h => ⟨h q (by simp), rest_mk hM (q' :: z) (fun x hx => h x (List.mem_cons_of_mem _ hx))⟩

theorem lengths_mk {M : ℕ} (hM : 8 ≤ M) : ∀ z : List ℕ, (∀ q ∈ z ++ [M], 1 ≤ q) → (∀ q ∈ (z ++ [M]).tail, 2 ≤ q) → Lengths (z ++ [M])
  | [], _, _ => hM
  | [q], h, _ => ⟨h q (by simp), (show 7 ≤ M by omega)⟩
  | q :: q' :: z, h, h' => ⟨h q (by simp), rest_mk (by omega) (q' :: z) (fun x hx => h' x (by
      change x ∈ (q' :: z) ++ [M]
      exact List.mem_append_left _ hx))⟩

/-- **(U2)** the last ray has at least nine edges, if the front is nine steps before the target line -/
theorem Board.lengths {B : Board} {l : List ℕ} (hl : B.Rays l) (h1 : ∀ q ∈ l, 1 ≤ q) (h2 : ∀ q ∈ l.tail, 2 ≤ q) (rm : 9 ≤ B.rr) : Lengths l := by
  have len := hl.1
  rw [dirs_sum] at len
  have on := B.o_lt
  obtain ⟨c, c1, c2, c3, c4, -⟩ := B.corner
  by_cases h0 : l = []
  · subst h0; simp at len; omega
  obtain ⟨z, M, rfl⟩ : ∃ z M, l = z ++ [M] := ⟨l.dropLast, l.getLast h0, (List.dropLast_append_getLast h0).symm⟩
  refine lengths_mk ?_ z h1 h2
  by_contra hM
  have s : (z ++ [M]).sum = z.sum + M := by simp
  have t : B.n - 9 - B.o < z.sum := by omega
  have a := hl.2 (B.n - 9 - B.o) (by omega)
  rw [show B.o + (B.n - 9 - B.o) = B.n - 9 by omega, c3 (B.n - 9) (by omega) (by omega), dirs_append, getD_left _ _ (by rw [dirs_sum]; exact t)] at a
  have b := dirs_high z 0 _ t
  have e := hl.2 (B.n - B.o - 1) (by omega)
  have f := dirs_last (z ++ [M]) 0 h0 h1
  rw [hl.1] at f
  rw [show B.o + (B.n - B.o - 1) = B.n - 1 by omega, B.last (B.n - 1) (by omega), f, List.length_append, List.length_singleton] at e
  push_cast at e
  omega

theorem adv_rep (e : ℤ) : ∀ (n : ℕ) (P : ℤ × ℤ) (s : ℕ), s ≤ n → advance e (node P (List.replicate n e) s) = advance e P + s
  | n, P, 0, _ => by cases n <;> simp [node]
  | 0, _, s + 1, h => absurd h (by omega)
  | n + 1, P, s + 1, h => by
    rw [List.replicate_succ]
    change advance e (node (P + u e) (List.replicate n e) s) = _
    rw [adv_rep e n _ s (by omega), advance_add, (adv_unit e).1]; push_cast; ring

namespace Board

theorem turned_fin (B : Board) (k : ℕ) : B.turned.fin k = turnV (B.Γ.D B.o) (B.Γ.fin k - B.Γ.p B.o) := by
  change turnV _ (B.Γ.p (k + 1) - B.Γ.p B.o) + u (B.Γ.D k - B.Γ.D B.o) = turnV _ (B.Γ.p (k + 1) + u (B.Γ.D k) - B.Γ.p B.o)
  rw [← turnV_u, ← turnV_add]; congr 1; abel

theorem Fine.tfree {B : Board} (F : B.Fine) {k i : ℕ} (k1 : B.a ≤ k) (k2 : k + 1 < B.n) (k3 : B.turned.D (k + 1) ≠ B.turned.D k) (hi : i ≤ B.n) : B.turned.p i ≠ B.turned.fin k := by
  rw [turned_fin]
  intro h
  have h : turnV _ (B.Γ.p i - B.Γ.p B.o) = turnV _ (B.Γ.fin k - B.Γ.p B.o) := h
  exact F.ends_ k k1 k2 (fun e => k3 (by change _ - _ = _ - _; rw [e])) i hi (sub_left_inj.1 (turnV_inj h))

theorem Fine.tne {B : Board} (F : B.Fine) {k k' : ℕ} (k1 : B.a ≤ k) (kk : k < k') (k2 : k' + 1 < B.n) (c : B.turned.D (k + 1) ≠ B.turned.D k) (c' : B.turned.D (k' + 1) ≠ B.turned.D k') :
    B.turned.fin k ≠ B.turned.fin k' := by
  rw [turned_fin, turned_fin]
  intro h
  exact F.ends_ne k k' k1 kk k2 (fun e => c (by change _ - _ = _ - _; rw [e])) (fun e => c' (by change _ - _ = _ - _; rw [e])) (sub_left_inj.1 (turnV_inj h))

/-- what is known in the picture: a node of the board, a node behind the target line, or the end of the older line at a corner -/
theorem known_split {B : Board} {l : List ℕ} (hl : B.Rays l) (hL : Lengths l) {j : ℕ} (hj : j ≤ B.o) {q : ℤ × ℤ} (k : Known ⟨true, l, 0⟩ B.back j q) :
    (∃ i, B.o - j ≤ i ∧ i ≤ B.n ∧ q = B.turned.p i) ∨ advance B.gt (B.turned.p B.n) ≤ advance B.gt q ∨
      ∃ i, B.o - j ≤ i ∧ i + 1 < B.n ∧ B.turned.D (i + 1) ≠ B.turned.D i ∧ q = B.turned.fin i := by
  have len := hl.1
  have on := B.o_lt
  have g := Board.gt_eq hl hL
  have hp : Beg.path ⟨true, l, 0⟩ = dirs 0 l ++ List.replicate 25 B.gt := by rw [g]; rfl
  have dir : ∀ t, t < (dirs 0 l).length → (dirs 0 l).getD t 0 = B.turned.D (B.o + t) := fun t ht => by
    have := hl.2 t (by omega)
    change _ = B.Γ.D (B.o + t) - B.Γ.D B.o
    rw [this]; ring
  rcases k with k | ⟨i, i1, rfl⟩ | ⟨i, i1, i2, rfl⟩
  · have k := (List.mem_filter.1 k).1
    rcases List.mem_append.1 k with k | k
    · obtain ⟨t, t1, rfl⟩ := mem_nodes_iff.1 k
      rw [hp] at t1 ⊢
      rcases Nat.lt_or_ge (dirs 0 l).length t with c | c
      · right; left
        obtain ⟨s, rfl⟩ : ∃ s, t = (dirs 0 l).length + s := ⟨t - (dirs 0 l).length, by omega⟩
        rw [List.length_append, List.length_replicate] at t1
        rw [node_append_right, ← Board.plan_node hl le_rfl, show B.o + (dirs 0 l).length = B.n by omega, adv_rep _ _ _ _ (by omega)]
        omega
      · left
        exact ⟨B.o + t, by omega, by omega, by rw [node_append_left _ _ _ _ c, Board.plan_node hl c]⟩
    · obtain ⟨s, s1, s2, rfl⟩ := mem_tips_iff.1 k
      rw [hp] at s1 s2 ⊢
      have far : ∀ t, (dirs 0 l).length ≤ t → t < (dirs 0 l ++ List.replicate 25 B.gt).length → (dirs 0 l ++ List.replicate 25 B.gt).getD t 0 = B.gt := fun t a b => by
        rw [List.length_append, List.length_replicate] at b
        rw [List.getD_append_right _ _ _ _ a, List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
      have c : s + 1 < (dirs 0 l).length := by
        by_contra c
        have e1 := far (s + 1) (by omega) s1
        rcases Nat.lt_or_ge s (dirs 0 l).length with c' | c'
        · rw [e1, getD_left _ _ c', dir s c'] at s2
          have := B.last (B.o + s) (by omega)
          have e : B.turned.D (B.o + s) = B.gt := by change B.Γ.D (B.o + s) - _ = B.g - _; rw [this]
          omega
        · rw [e1, far s c' (by omega)] at s2; omega
      right; right
      rw [getD_left _ _ c, getD_left _ _ (by omega), dir _ c, dir _ (by omega)] at s2
      refine ⟨B.o + s, by omega, by omega, by rw [show B.o + s + 1 = B.o + (s + 1) by omega]; omega, ?_⟩
      rw [node_append_left _ _ _ _ (by omega), ← Board.plan_node hl (by omega), getD_left _ _ (by omega), dir _ (by omega)]
      rfl
  · exact Or.inl ⟨B.o - i, by omega, by omega, Board.nd_turned B i (by omega)⟩
  · right; right
    refine ⟨B.o - (i + 1), by omega, by omega, ?_, ?_⟩
    · rw [show B.o - (i + 1) + 1 = B.o - i by omega, ← Board.back_turned B (by omega), ← Board.out_turned B (by omega)]; exact i2.symm
    · exact (Board.fin_back B (by omega)).symm

/-- **(U1) without `low`**: the chain of a board that keeps the invariant has all local properties of the pictures, over its whole length -/
theorem Fine.picture {B : Board} {l : List ℕ} (F : B.Fine) (hl : B.Rays l) (hL : Lengths l) : ∀ j, j < B.o - B.a → Far ⟨true, l, 0⟩ B.back j := by
  intro j hj
  have on := B.o_lt
  have ej := Board.back_turned B (j := j) (by omega)
  have oj := Board.out_turned B (j := j) (by omega)
  have k1 : B.o - (j + 1) + 1 = B.o - j := by omega
  have dd : ∀ i, B.turned.D i = B.Γ.D i - B.Γ.D B.o := fun _ => rfl
  have tg : ∀ i, i < B.o → advance B.gt (B.turned.p i) + 8 ≤ advance B.gt (B.turned.p B.n) := fun i hi => by
    rw [Board.turned_adv, Board.turned_adv]; have := F.far i hi; omega
  have T := F.turns (B.o - (j + 1)) (by omega) (by omega)
  rw [k1] at T
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ej, oj, dd, dd]; omega
  · rw [Board.nd_turned B _ (by omega)]
    intro k
    rcases known_split hl hL (by omega) k with ⟨i, i1, i2, e⟩ | e | ⟨i, i1, i2, i3, e⟩
    · exact B.turned.simple (B.o - (j + 1)) i (by omega) i2 e
    · have := tg (B.o - (j + 1)) (by omega); omega
    · exact F.tfree (by omega) i2 i3 (by omega) e
  · intro ne k
    rw [← Board.fin_back B (by omega)] at k
    have ne' : B.turned.D (B.o - (j + 1) + 1) ≠ B.turned.D (B.o - (j + 1)) := by rw [k1, ← ej, ← oj]; exact ne.symm
    rcases known_split hl hL (by omega) k with ⟨i, i1, i2, e⟩ | e | ⟨i, i1, i2, i3, e⟩
    · exact F.tfree (by omega) (by omega) ne' i2 e.symm
    · have a0 := tg (B.o - (j + 1)) (by omega)
      have a1 : advance B.gt (B.turned.fin (B.o - (j + 1))) = advance B.gt (B.turned.p (B.o - (j + 1))) + advance B.gt (u (B.turned.D (B.o - (j + 1)))) + advance B.gt (u (B.turned.D (B.o - (j + 1)))) := by
        unfold Walk.fin; rw [advance_add, B.turned.step _ (by omega), advance_add]
      have a2 := (adv_unit_le B.gt (B.turned.D (B.o - (j + 1)))).2
      omega
    · exact F.tne (by omega) (by omega) i2 ne' i3 e
  · intro c
    rw [ej, oj, dd, dd] at c
    have tw := F.two (B.o - (j + 1)) (by omega)
    constructor
    · rintro rfl
      by_cases lo : Beg.lone ⟨true, l, 0⟩ = true
      · exact Or.inr lo
      left
      intro h
      rcases l with _ | ⟨x, _ | ⟨y, q⟩⟩
      · simp at h
      · exact lo rfl
      · have h : x = 1 := h
        subst h
        have y1 := (lengths_pos hL).2 y (by simp)
        obtain ⟨y', rfl⟩ : ∃ y', y = y' + 1 := ⟨y - 1, by omega⟩
        have ln := hl.1
        rw [dirs_sum, List.sum_cons, List.sum_cons] at ln
        have d1 := hl.2 1 (by omega)
        have d2 : (dirs 0 (1 :: (y' + 1) :: q)).getD 1 0 = -1 := by simp [dirs, List.replicate_succ]
        rw [d2] at d1
        have := tw (by omega)
        rw [show B.o - (0 + 1) + 1 = B.o by omega, show B.o - (0 + 1) + 2 = B.o + 1 by omega] at this
        rw [Nat.sub_zero] at c
        exact this (by omega) (by omega)
    · intro i hi e
      subst hi
      rw [Board.back_turned B (by omega), Board.out_turned B (by omega), dd, dd] at e
      have := tw (by omega)
      rw [show B.o - (i + 1 + 1) + 1 = B.o - (i + 1) by omega, show B.o - (i + 1 + 1) + 2 = B.o - i by omega] at this
      exact this (by omega) (by omega)
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · have e : Beg.g ⟨true, l, 0⟩ = B.gt := (Board.gt_eq hl hL).symm
      have h : advance (Beg.g ⟨true, l, 0⟩) (lastNode (0, 0) (dirs 0 l)) < advance (Beg.g ⟨true, l, 0⟩) (nd B.back (j + 1)) + 8 := h
      rw [e, ← Board.plan_end hl, Board.nd_turned B _ (by omega)] at h
      have := tg (B.o - (j + 1)) (by omega)
      omega
    · exact h rfl

theorem kind_cls {B : Board} {T N : ℕ} (K : B.Kind T N) : ∃ r, B.Cls r T N := by
  unfold Board.Cls
  rcases K with ⟨r, hr, C⟩ | ⟨h1, h2, h3⟩
  · exact ⟨r, Or.inl ⟨hr, C⟩⟩
  · exact ⟨B.o - B.a, Or.inr ⟨rfl, h1, h2, h3⟩⟩

/-- a plan that is cheap enough to stay in front of the base path: the chain has at least 34 edges -/
theorem chain34 {B : Board} {l : List ℕ} {T N J : ℕ} (hl : B.Rays l) (h2 : ∀ q ∈ l.tail, 2 ≤ q) (K : B.Kind T N) (hJ : 64 * 616177 ≤ J)
    (cheap : ((oldCost ⟨true, l, 0⟩ T N + J : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : B.a + 34 ≤ B.o := by
  have ao := B.a_le
  have on := B.o_lt
  have oc : 616177 * (l.sum : ℤ) ≤ (oldCost ⟨true, l, 0⟩ T N : ℤ) + 14 * 616177 := by exact_mod_cast old_ge ⟨true, l, 0⟩ (T := T) (N := N) K.small.1 h2
  have num := hl.1
  rw [dirs_sum] at num
  have lp := (B.Γ.lip B.g B.o (B.n - B.o) (by omega)).2
  have lq := (B.Γ.lip B.g B.a (B.o - B.a) (by omega)).2
  rw [show B.o + (B.n - B.o) = B.n by omega] at lp
  rw [show B.a + (B.o - B.a) = B.o by omega] at lq
  push_cast at cheap
  omega

/-- **All hypotheses of (8.1) from the invariant.**  `low`: the last 34 edges were cut in this phase or in the one before; `cheap`: from `Rule.safe`.  Without `low` the statement is false (`LeftA.GoodA`, as written on 1 Jan 2027, 00:14). -/
theorem Fine.good {B : Board} {l : List ℕ} {T N J : ℕ} (hJ : 64 * 616177 ≤ J) (F : B.Fine) (rm : 9 ≤ B.rr) (hl : B.Rays l) (h1 : ∀ q ∈ l, 1 ≤ q) (h2 : ∀ q ∈ l.tail, 2 ≤ q) (K : B.Kind T N)
    (low : ∀ j, j < 34 → B.g - 1 ≤ B.Γ.D (B.o - 1 - j)) (cheap : ((oldCost ⟨true, l, 0⟩ T N + J : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : ∃ r, B.Good l r T N J := by
  have hL := Board.lengths hl h1 h2 rm
  have P := F.picture hl hL
  obtain ⟨r, C⟩ : ∃ r, B.Cls r T N := kind_cls K
  have ao := B.a_le
  have on := B.o_lt
  have far := chain34 hl h2 K hJ cheap
  refine ⟨r, hl, F.tips, hL, far, fun j hj => ?_, P, C, cheap⟩
  have f := P j (by omega)
  refine ⟨f.turn, f.free, f.line, f.two, fun _ => ?_, f.open_⟩
  have e : Beg.g ⟨true, l, 0⟩ = B.gt := (Board.gt_eq hl hL).symm
  rw [e]
  have := low j hj
  change B.g - B.Γ.D B.o - 1 ≤ B.Γ.D (B.o - 1 - j) - B.Γ.D B.o
  omega

end Board

end KagomeFront
