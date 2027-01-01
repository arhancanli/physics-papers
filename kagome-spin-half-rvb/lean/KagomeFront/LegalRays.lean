/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LegalBoard

/-! # Lemmas 7.3 and 7.4 between boards

`Board.Fine.done`: from the last plan of the procedure (`Done1`) to the new board, with its plan and its cost in the form of the pictures (`Rays`, `Kind`, `oldCost`).  `Legalise`: the statement that `Steps`
needs, with the bounds on the costs; what is left of it: LegalLost.lean. -/

namespace KagomeFront

open Cost Pic

theorem dirs_off : ∀ (l : List ℕ) (d e : ℤ) (t : ℕ), t < l.sum → (dirs (d + e) l).getD t 0 = d + (dirs e l).getD t 0
  | [], _, _, _, h => by simp at h
  | q :: l, d, e, t, h => by
    change (List.replicate q (d + e) ++ dirs (d + e - 1) l).getD t 0 = d + (List.replicate q e ++ dirs (e - 1) l).getD t 0
    rcases Nat.lt_or_ge t q with c | c
    · rw [getD_left _ _ (by rw [List.length_replicate]; exact c), getD_left _ _ (by rw [List.length_replicate]; exact c), getD_replicate' _ c, getD_replicate' _ c]
    · have e1 := getD_right (List.replicate q (d + e)) (dirs (d + e - 1) l) (t - q)
      have e2 := getD_right (List.replicate q e) (dirs (e - 1) l) (t - q)
      rw [List.length_replicate, show q + (t - q) = t by omega] at e1 e2
      rw [e1, e2, show d + e - 1 = d + (e - 1) by ring]
      exact dirs_off l d (e - 1) (t - q) (by rw [List.sum_cons] at h; omega)

theorem Strokes.at_dir {m : ℕ} {w : Walk m} {l : List ℕ} : ∀ {s : ℕ} {d : ℤ}, Strokes w s d l → ∀ t, t < l.sum → w.D (s + t) = (KagomeFront.dirs d l).getD t 0 := by
  induction l with
  | nil => intro s d _ t h; simp at h
  | cons q l ih =>
    intro s d A t h
    change _ = (List.replicate q d ++ KagomeFront.dirs (d - 1) l).getD t 0
    rcases Nat.lt_or_ge t q with c | c
    · rw [getD_left _ _ (by rw [List.length_replicate]; exact c), getD_replicate' _ c]; exact A.2.1 _ (by omega) (by omega)
    · have e1 := getD_right (List.replicate q d) (KagomeFront.dirs (d - 1) l) (t - q)
      rw [List.length_replicate, show q + (t - q) = t by omega] at e1
      rw [e1, ← ih A.2.2 (t - q) (by rw [List.sum_cons] at h; omega)]; congr 1; omega

theorem Strokes.rays {t : Board} {l : List ℕ} (A : Strokes t.Γ t.o (t.Γ.D t.o) l) : t.Rays l := by
  have s := A.sum
  refine ⟨by rw [dirs_sum]; omega, fun r hr => ?_⟩
  have h := dirs_off l (t.Γ.D t.o) 0 r (by omega)
  rw [add_zero] at h
  rw [A.at_dir r (by omega), h]

/-- the plan behind the first edge -/
theorem Strokes.next {m : ℕ} {w : Walk m} {s q : ℕ} {d : ℤ} {l : List ℕ} (A : Strokes w s d ((q + 1) :: l)) (hq : 1 ≤ q) : Strokes w (s + 1) d (q :: l) :=
  ⟨hq, fun r r1 r2 => A.2.1 r (by omega) (by omega), by have := A.2.2; rwa [show s + (q + 1) = s + 1 + q by omega] at this⟩

theorem rest_old : ∀ t : List ℕ, restCost true 0 t = rest wA t
  | [] => rfl
  | [_] => rfl
  | L :: L' :: Ls => by
    change runCost (0 == 1) (X wA false 1) L + restCost true (0 - 1) (L' :: Ls) = X wA false 1 L + rest wA (L' :: Ls)
    rw [Nat.zero_sub, rest_old (L' :: Ls)]; rfl

theorem old_zero (b : ℕ) (t : List ℕ) : oldCost ⟨true, b :: t, 0⟩ 0 0 = plan wA 0 b t := by
  cases t with
  | nil => rfl
  | cons p t => change _ + restCost true 0 (p :: t) = X wA false 0 b + rest wA (p :: t); rw [rest_old]; rfl

theorem old_tip {T N : ℕ} (hT : T = 0 ∨ T = 1) (hN : N = 2 ∨ N = 3) : ∃ z : Fin 6, 2 ≤ z.val ∧ ∀ q t, oldCost ⟨true, q :: t, 0⟩ T N = plan wA z q t := by
  rcases hT with rfl | rfl <;> rcases hN with rfl | rfl
  · refine ⟨2, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + restCost true 0 (p :: t) = X wA false 2 q + rest wA (p :: t); rw [rest_old]; rfl
  · refine ⟨3, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + restCost true 0 (p :: t) = X wA false 3 q + rest wA (p :: t); rw [rest_old]; rfl
  · refine ⟨4, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + restCost true 0 (p :: t) = X wA false 4 q + rest wA (p :: t); rw [rest_old]; rfl
  · refine ⟨5, by decide, fun q t => ?_⟩
    cases t with
    | nil => rfl
    | cons p t => change _ + restCost true 0 (p :: t) = X wA false 5 q + rest wA (p :: t); rw [rest_old]; rfl

/-- the class `(T, N)` of a board, as the cost of its plan sees it.  The second case (no corner on the whole chain) can occur after a loss: the chain is cut at its only corner and goes on over the tip.  Then
both values of `T` are possible, and the bound on the cost holds for both. -/
def Board.Kind (B : Board) (T N : ℕ) : Prop := (∃ r, r < B.o - B.a ∧ Class B.back r T N) ∨ ((∀ j, j < B.o - B.a → B.back j = 0) ∧ T ≤ 1 ∧ N = min (B.o - B.a) 3)

theorem Board.Kind.small {B : Board} {T N : ℕ} (K : B.Kind T N) : (T = 0 ∨ T = 1) ∧ N ≤ 3 := by
  rcases K with ⟨r, -, K⟩ | ⟨-, h1, h2⟩
  · exact ⟨by rw [K.T]; split_ifs <;> simp, by rw [K.N]; omega⟩
  · exact ⟨by omega, by omega⟩

/-- the good result of a loss: a new board that keeps the invariant, with a plan of cost at most `v` (line A).  `N ≠ 1`: the new ray begins at the front or goes on behind a tip; so the unit that has
no costs (`K = 3`, `N = 1`) never comes (`Board.Sound`) -/
def Board.Next (B : Board) (v : ℕ) : Prop := ∃ t : Board, Renew B t ∧ t.g = B.g ∧ t.Fine ∧
  ∃ l T N, t.Rays l ∧ (∀ q ∈ l, 1 ≤ q) ∧ (∀ q ∈ l.tail, 2 ≤ q) ∧ t.Kind T N ∧ N ≠ 1 ∧ oldCost ⟨true, l, 0⟩ T N ≤ v

/-- **From the last plan of the procedure to the new board.** -/
theorem Board.Fine.done {B : Board} (hB : B.Fine) {o' σ c : ℕ} {Dead : ℤ × ℤ → Prop} (L : Lost B.Γ B.g B.a o' Dead) (o2 : o' ≤ B.o + 1) (H : Done1 B.Γ B.g B.a o' Dead σ wA c) : B.Next c := by
  obtain ⟨m, w, y, F, cl, ⟨lf, b, l, A, big, co⟩ | ⟨e, q, l, A, q1, big, co⟩⟩ := H
  · obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.board hB L o2 cl A (by simpa using big) (ex := 0) (Or.inl ⟨rfl, lf⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (b :: l) := A.move (by omega) (fun k _ => by rw [o1, D1, Nat.add_zero])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (b :: l) := by rw [D1 t.o, o1, Nat.add_zero]; rwa [o1, Nat.add_zero] at A1
    have bk : t.back 0 < 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o < 0
      rw [D1, D1, o1, show y + 0 - 1 - 0 = y - 1 by omega, Nat.add_zero, F.same_D (y - 1) (by omega)]; omega
    exact ⟨t, ⟨y, R⟩, g1, Ft, b :: l, 0, 0, A2.rays, A.pos, by simpa using big,
      Or.inl ⟨0, by omega, ⟨fun j h => absurd h (by omega), bk.ne, rfl, by rw [if_neg (by omega)]⟩⟩, by omega, by rw [old_zero]; exact co⟩
  · have hm := A.sum
    rw [List.sum_cons] at hm
    have d1 := A.2.1 (y + 1) (by omega) (by omega)
    obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.board hB L o2 cl A (by simpa using big) (ex := 1) (Or.inr ⟨rfl, e, by omega, d1⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (q :: l) := (A.next q1).move (by omega) (fun k _ => by rw [o1, D1])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (q :: l) := by rw [D1 t.o, o1, d1]; rwa [o1] at A1
    have b0 : t.back 0 = 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 0 = y by omega, d1]; ring
    have b1 : t.back 1 = 0 := by
      change t.Γ.D (t.o - 1 - 1) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 1 = y - 1 by omega, d1, F.same_D (y - 1) (by omega), e]; ring
    have fin : ∀ T N, t.Kind T N → (T = 0 ∨ T = 1) → (N = 2 ∨ N = 3) → B.Next c := fun T N K hT hN => by
      obtain ⟨z, hz, hc⟩ := old_tip hT hN
      exact ⟨t, ⟨y, R⟩, g1, Ft, q :: l, T, N, A2.rays, A2.pos, by simpa using big, K, by omega, by rw [hc]; exact co z hz⟩
    classical
    by_cases h : ∀ j, j < t.o - t.a → t.back j = 0
    · exact fin 0 (min (t.o - t.a) 3) (Or.inr ⟨h, by omega, rfl⟩) (Or.inl rfl) (by omega)
    · push_neg at h
      have h1 := Nat.find_spec h
      have h2 : ∀ j, j < Nat.find h → t.back j = 0 := fun j hj => by
        by_contra h'
        exact Nat.find_min h hj ⟨by omega, h'⟩
      have h3 : 2 ≤ Nat.find h := by
        by_contra h'
        rcases (show Nat.find h = 0 ∨ Nat.find h = 1 by omega) with h'' | h''
        · exact h1.2 (by rw [h'']; exact b0)
        · exact h1.2 (by rw [h'']; exact b1)
      refine fin (if t.back (Nat.find h) = 1 then 1 else 0) (min (Nat.find h) 3) (Or.inl ⟨_, h1.1, ⟨h2, h1.2, rfl, rfl⟩⟩) ?_ (by omega)
      split_ifs <;> simp

/-- **A loss on a board**: the hypotheses under which a new plan is taken.  `m` nodes of the chain are known; the plan of the picture has the start `P`, the first direction `d`, rays of the lengths `R` and the
cost `x`.  `rays`: no ray between two corners has one edge only; this is not part of `Pic.Plan`, and the cost of such a ray in
the table is meaningless.  `cheap`, `cheap'`: neither plan can reach the base path (`safe` in the rule). -/
structure Board.Loss (B : Board) (J : ℕ) (l : List ℕ) (T N i x : ℕ) : Prop where
  fine : B.Fine
  room : 9 ≤ B.rr
  plan : B.Rays l
  pos : ∀ q ∈ l, 1 ≤ q
  pos' : ∀ q ∈ l.tail, 2 ≤ q
  cheap : ((oldCost ⟨true, l, 0⟩ T N + J : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))
  cheap' : ((x + J : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))
  /-- the step is one of the first or of the second edge of the unit -/
  step : i < 6
  picture : ∃ m kd P d R, B.Kind T N ∧ m ≤ B.o - B.a ∧ Plan ⟨true, l, 0⟩ B.back m T N i x kd P d R

/-- **Lemmas 7.3 and 7.4 between boards.** -/
def Legalise : Prop := ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (T N i x : ℕ), B.Loss J l T N i x → B.Next (x + allow)

end KagomeFront
