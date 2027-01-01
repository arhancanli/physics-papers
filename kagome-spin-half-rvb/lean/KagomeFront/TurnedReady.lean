/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.BaseLaw

/-! # Step (b) for every board that is `Ready`

`Board.turn_first_fine` (0 to 1) and `Board.turn_h_fine` (3 to 4): the new board is `Fine` also when the base path is new.  `Board.Ready.seen`: a start before the front is a start at the last corner of the same path
with the front one node earlier (`Board.rearOne`).  `ready_move`: `turned_move` for `g = 0, 1, 2, 3, 4` and both starts, with `Fine` for the new board and with the directions of its plan.
Only the directions of the base path are used (`Board.Base`), no distance between chain and base path. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

namespace Board

variable (B : Board)

/-- **0 to 1:** the new board is `Fine`. -/
theorem turn_first_fine (F : B.Fine) (g0 : B.g = 0) (str : ∀ i, i < B.a → B.Γ.D i = 0) (up : ∀ i, B.a ≤ i → i < B.o → 0 ≤ B.Γ.D i) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n)
    (z3 : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1)
    (tips : ∀ k t : ℕ, B.a ≤ k → k + 1 < z → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p z + ku t (B.g + 1)) {r q M : ℕ} (hr : B.n ≤ r) (hq : 1 ≤ q) (hM : B.n + 8 ≤ M) :
    ∃ T : B.Turn (upPath (B.Γ.p B.a) r q) B.a (z - B.a) M, T.board.Fine := by
  have a1 := B.a_pos; have ao := F.a_lt
  have g1 : B.g + 1 = 1 := by rw [g0]; rfl
  have ez : B.a + (z - B.a) = z := by omega
  have ups : ∀ i, B.a ≤ i → i < B.n → 0 ≤ B.Γ.D i := fun i i1 i2 => by
    rcases Nat.lt_or_ge i B.o with q | q
    · exact up i i1 q
    · have := B.plan_ge (B.n - i - 1) i (by omega) q; omega
  have Up := B.Γ.upper (d := 0) a1 str (fun i hi => by have := B.base i hi; rwa [g0] at this) ups
  have Uy : ∀ j, B.a ≤ j → j ≤ B.n → (B.Γ.p B.a).2 ≤ (B.Γ.p j).2 := fun j j1 j2 => by
    have := Up j j1 j2
    rw [show (0 : ℤ) + 2 = 2 by norm_num, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at this
    exact this
  refine ⟨B.turn_first g0 str ao up z1 z2 z3 z4 (by omega) b2 hr hq (by omega), ?_⟩
  refine Board.Turn.fine F _ le_rfl ao (by rw [ez]; exact z3 z le_rfl z2) (by rw [ez]; exact b1) (by rw [ez]; exact b2) hM (fun j hj => ?_) (fun k t k1 k2 => ?_) (fun i k hi k1 k2 tu => ?_) (fun i hi _ => ?_)
  · have e0 : (upPath (B.Γ.p B.a) r q).p 0 = ((B.Γ.p B.a).1 + q, (B.Γ.p B.a).2 - ((r : ℤ) + q)) := by
      change upP (B.Γ.p B.a) r q 0 = _
      unfold upP
      rw [if_pos (Nat.zero_le _), Nat.cast_zero, add_zero]
    have l := (B.Γ.lip 1 B.a j (by omega)).1
    rw [(adv_xy _).2.1, (adv_xy _).2.1] at l
    rw [g1, e0, (adv_xy _).2.1, (adv_xy _).2.1]
    dsimp only
    omega
  · rw [ez] at k2 ⊢; exact tips k t k1 k2
  · exact under_tips0 B g0 str up hq hi k1 (by omega) (F.ends_ k k1 (by omega) tu)
  · intro e
    rw [ez] at e
    have h2 := congrArg Prod.snd e
    change (B.Γ.p B.a).2 - ((r : ℤ) + q) + i = _ at h2
    have := Uy (z + 1) (by omega) (by omega)
    omega

/-- **3 to 4:** the new board is `Fine`. -/
theorem turn_h_fine (F : B.Fine) (g3 : B.g = 3) {a' : ℕ} (a0 : B.a ≤ a') (a2 : a' < B.o) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n) (z3 : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g)
    (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1) (x0 : (B.Γ.p a').1 = 0) (left : ∀ i, a' < i → i ≤ B.n → (B.Γ.p i).1 < 0)
    (dir : 2 ≤ B.Γ.D a' ∧ B.Γ.D a' ≤ 3) (up : ∀ i, a' ≤ i → i < B.o → 2 ≤ B.Γ.D i) (s3 : ∀ i t : ℕ, a' ≤ i → i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1))
    (tips : ∀ k t : ℕ, a' ≤ k → k + 1 < z → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p z + ku t (B.g + 1)) {A M : ℕ} (hA : B.n ≤ A) (hM : B.n + 8 ≤ M) :
    ∃ T : B.Turn (downPath (B.Γ.p a').2 A) a' (z - a') M, T.board.Fine := by
  have g4 : B.g + 1 = 4 := by rw [g3]; rfl
  have ez : a' + (z - a') = z := by omega
  have on := B.o_lt
  refine ⟨B.turn_h g3 a2 z1 z2 z4 (by omega) b2 x0 (fun i i1 i2 => left i i1 (by omega)) ⟨dir.1, by omega⟩ s3 hA (by omega), ?_⟩
  refine Board.Turn.fine F _ a0 a2 (by rw [ez]; exact z3 z le_rfl z2) (by rw [ez]; exact b1) (by rw [ez]; exact b2) hM (fun j hj => ?_) (fun k t k1 k2 => ?_) (fun i k hi k1 k2 tu => ?_) (fun i hi _ => ?_)
  · have e0 : (downPath (B.Γ.p a').2 A).p 0 = ((0 : ℤ), (B.Γ.p a').2 + A) := by
      change ((0 : ℤ), (B.Γ.p a').2 + A - ((0 : ℕ) : ℤ)) = _
      rw [Nat.cast_zero, sub_zero]
    have l := (B.Γ.lip 4 a' j (by omega)).1
    rw [(adv_xy _).2.2.2.2.1, (adv_xy _).2.2.2.2.1, x0] at l
    rw [g4, e0, (adv_xy _).2.2.2.2.1, (adv_xy _).2.2.2.2.1]
    dsimp only
    omega
  · rw [ez] at k2 ⊢; exact tips k t k1 k2
  · exact under_tips3 B g3 a2 x0 left up dir.2 hi k1 (by omega) (F.ends_ k (by omega) (by omega) tu)
  · intro e
    rw [ez] at e
    have h1 := congrArg Prod.fst e
    change (0 : ℤ) = _ at h1
    have := left (z + 1) (by omega) (by omega)
    omega

variable {B}

/-- **Both starts are one:** a board that is `Ready` is, with its front at the start or before it, a `Fine` board whose last corner is the start `z` of the new last ray. -/
theorem Ready.seen (rd : B.Ready) (F : B.Fine) (a2 : B.a < B.o - 1) : ∃ (B₁ : Board) (z : ℕ), B₁.Fine ∧ (∀ i, B₁.Γ.p i = B.Γ.p i) ∧ (∀ i, B₁.Γ.D i = B.Γ.D i) ∧ B₁.g = B.g ∧ B₁.a = B.a ∧ B₁.n = B.n ∧
    B₁.o ≤ B.o ∧ B.o ≤ B₁.o + 1 ∧ B₁.o ≤ z ∧ z < B.n ∧ B.o ≤ z + 1 ∧ (∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g) ∧ (B₁.o < z → B₁.o = B.o) ∧ (B₁.o < z → B.Γ.D (z - 1) = B.g + 1) ∧
    B.g ≤ B.Γ.D (z - 1) ∧ B.Γ.D (z - 1) ≤ B.g + 1 := by
  obtain ⟨z, c1, c2, c3, c4, c5⟩ := rd.node
  rcases Nat.lt_or_ge z B.o with q | q
  · obtain rfl : z = B.o - 1 := by omega
    have e1 := c3 (B.o - 1) le_rfl c2
    have e0 := c3 B.o (by omega) B.o_lt
    exact ⟨B.rearOne F.a_lt e1 e0, B.o - 1, F.rearOne F.a_lt e1 e0 a2, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, Nat.sub_le _ _, c1, le_rfl, c2, c1, c3, fun x => absurd x (lt_irrefl _), fun x => absurd x (lt_irrefl _),
      by omega, by omega⟩
  · exact ⟨B, z, F, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, le_rfl, Nat.le_succ _, q, c2, c1, c3, fun _ => rfl, fun _ => c5 q, by omega, by omega⟩

end Board

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] {C : Coins (State c K Kf Λ) ι} (h : Room c K Kf)

include h

/-- behind the last crossing of `h` the chain has directions of at least 2: there a node was cut in the phases 2 or 3 -/
theorem after_cross {s : State c K Kf Λ} (R : Round s) (E : s.B.Tagged s.tag) (p3 : s.ph = 3) {a' : ℕ} (a1 : s.B.a ≤ a') (after : ∀ i, a' < i → i ≤ s.B.n → (s.B.Γ.p i).1 < 0) :
    ∀ i, a' ≤ i → i < s.B.o → 2 ≤ s.B.Γ.D i := by
  intro i i1 i2
  have on := s.B.o_lt
  rcases E i (by omega) i2 with q | q
  · by_contra hh
    have tl := s.tag_le (i + 1) (by omega) (by omega)
    have x := after (i + 1) (by omega) (by omega)
    obtain ⟨r1, r2⟩ := R (i + 1) (by omega) (by omega) (by omega)
    have hn := h.n; have hf := h.Kf2
    have key : c.n / 1048576 ≤ av 0 (s.B.Γ.p (i + 1)) := by
      rcases (show s.tag (i + 1) = 0 ∨ s.tag (i + 1) = 1 by omega) with t | t
      · rw [t, Nat.cast_zero] at r2; exact r2
      · rw [t, Nat.cast_one, sub_self] at r1; exact r1
    unfold av at key
    rw [(adv_xy _).1] at key
    have : ((s.B.Γ.p (i + 1)).1 : ℝ) < 0 := by exact_mod_cast x
    linarith
  · omega

/-- **The new board of step (b) is there and `Fine`**, for `g = 0, 1, 2, 3, 4`, whenever the board is `Ready`; `B₁`: the old board, seen from the front or from the node before it. -/
theorem ready_board (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s)
    (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) (F : s.B.Fine) (rd : s.B.Ready) (N : ℕ) :
    ∃ (B₁ : Board) (z A : ℕ) (b : Walk A) (a' M : ℕ) (T : B₁.Turn b a' (z - a') M), T.board.Fine ∧ (∀ i, B₁.Γ.p i = s.B.Γ.p i) ∧ (∀ i, B₁.Γ.D i = s.B.Γ.D i) ∧ B₁.g = s.B.g ∧ B₁.n = s.B.n ∧
      B₁.o ≤ s.B.o ∧ s.B.o ≤ B₁.o + 1 ∧ B₁.o ≤ z ∧ z < s.B.n ∧ (∀ k, z ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) ∧ c.η * ((z : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K ∧ (B₁.o < z → B₁.o = s.B.o ∧ s.B.Γ.D (z - 1) = s.B.g + 1) ∧ s.B.a ≤ a' ∧
      a' + 1 < s.B.o ∧ a' < B₁.o ∧ N ≤ M ∧
      (s.ph ≤ 2 → a' = s.B.a) ∧ (3 ≤ s.ph → ∃ i i' : ℕ, s.B.Γ.p a' = (-(i' : ℤ), (i : ℤ) + i')) ∧
      (s.ph ≤ 2 → ∀ i, i < A → b.D i = 1 ∨ b.D i = 2) ∧ (3 ≤ s.ph → ∀ i, i < A → b.D i = 4) := by
  have al := F.a_lt
  have on := s.B.o_lt
  have a2 : s.B.a < s.B.o - 1 := by
    have ga := plan_off' h K3 ns (by omega) sf (k := s.B.o - 1) (by omega) (by omega)
    rcases Nat.eq_or_lt_of_le (show s.B.a ≤ s.B.o - 1 by omega) with e | e
    · rw [← e] at ga; exact absurd ga (lt_irrefl _)
    · exact e
  obtain ⟨B₁, z, F₁, hp, hD, hg, ha, hn', o1, o2, z1, z2, z0, z3, zo, z4, b1, b2⟩ := rd.seen F a2
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have sh : c.η * ((z : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K := by
    rcases Nat.eq_or_lt_of_le z1 with e | e
    · have := short_before h ns (by omega) le_rfl on (fun q => absurd q (lt_irrefl _))
      rw [sub_self, mul_zero] at this
      rw [← e, sub_self, mul_zero]; exact this
    · rw [zo e]; exact short_before h ns (by omega) (by omega) z2 (fun _ => z4 e)
  have zz : B₁.o < z → B₁.o = s.B.o ∧ s.B.Γ.D (z - 1) = s.B.g + 1 := fun x => ⟨zo x, z4 x⟩
  have a0 := s.B.a_pos
  have chain' : ∀ i t : ℕ, s.B.a ≤ i → i < z → 1 ≤ t → B₁.Γ.p i ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun i t i1 i2 ht => by
    rw [hp, hp, hg]; exact ray_chain h hK (by omega) ns S d R E z0 z2 z3 (by omega) b2 i1 i2 ht
  have base' : ∀ i t : ℕ, i < B₁.a → 1 ≤ t → B₁.Γ.p i ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun i t hi _ => by
    rw [hp, hp, hg]; exact ray_base h K3 ns (by omega) sf z0 z2 (by omega)
  have tips' : ∀ k t : ℕ, s.B.a ≤ k → k + 1 < z → B₁.Γ.D (k + 1) ≠ B₁.Γ.D k → 1 ≤ t → B₁.Γ.fin k ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun k t k1 k2 tu ht => by
    have tu' : s.B.Γ.D (k + 1) ≠ s.B.Γ.D k := fun e => tu (by rw [hD, hD]; exact e)
    have f : B₁.Γ.fin k = s.B.Γ.fin k := by
      show B₁.Γ.p (k + 1) + u (B₁.Γ.D k) = s.B.Γ.p (k + 1) + u (s.B.Γ.D k)
      rw [hp, hD]
    rw [f, hp, hg]
    exact tip_off h hK (by omega) ns S d R E z0 z2 z3 b1 b2 k1 k2 tu' (fun i hi => F.ends_ k k1 (by omega) tu' i hi) ht
  have b1' : B₁.g ≤ B₁.Γ.D (z - 1) := by rw [hg, hD]; exact b1
  have b2' : B₁.Γ.D (z - 1) ≤ B₁.g + 1 := by rw [hg, hD]; exact b2
  have z3' : ∀ k, z ≤ k → k < B₁.n → B₁.Γ.D k = B₁.g := fun k k1 k2 => by rw [hD, hg]; exact z3 k k1 (by omega)
  have z4' : B₁.o < z → B₁.Γ.D (z - 1) = B₁.g + 1 := fun e => by rw [hD, hg]; exact z4 e
  have z2' : z < B₁.n := by omega
  have a1 := F₁.a_lt
  rcases (show s.ph = 0 ∨ (s.ph = 1 ∨ s.ph = 2) ∨ s.ph = 3 ∨ s.ph = 4 by omega) with p | p | p | p
  · have g0 : B₁.g = 0 := by rw [hg, g, p]; rfl
    obtain ⟨T, FT⟩ := B₁.turn_first_fine F₁ g0 (fun i hi => by rw [hD]; exact U.1 p i (by omega)) (fun i i1 i2 => by rw [hD]; have := E i (by omega) (by omega); omega) z1 z2' z3' z4' b1' b2'
      (fun k t k1 k2 => tips' k t (by omega) k2) (r := B₁.n) (q := 1) (M := B₁.n + 8 + N) le_rfl le_rfl (by omega)
    refine ⟨B₁, z, _, _, B₁.a, _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, zz, by omega, by omega, a1, by omega, fun _ => ha, fun _ => by omega, fun _ i _ => ?_, fun _ => by omega⟩
    show (if i < B₁.n then (1 : ℤ) else 2) = 1 ∨ (if i < B₁.n then (1 : ℤ) else 2) = 2
    split_ifs <;> simp
  · have D := U.2.1 (by omega) (by omega)
    have g1 : B₁.g = 1 ∨ B₁.g = 2 := by omega
    have d0 := D 0 (by omega)
    obtain ⟨A, b, T, FT, bD⟩ := B₁.turn_long_fine F₁ z1 z2' (z3' z le_rfl z2') z4' b1' b2' (by rcases g1 with e | e <;> rw [e] <;> decide) (by rw [hD]; omega)
      (fun i hi => by rw [hD]; rcases g1 with e | e <;> rcases D i (by omega) with f | f <;> rw [e, f] <;> decide) base' (fun i t i1 => chain' i t (by omega)) (fun k t k1 => tips' k t (by omega)) (M := B₁.n + 8 + N) (by omega)
    refine ⟨B₁, z, A, b, B₁.a, _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, zz, by omega, by omega, a1, by omega, fun _ => ha, fun _ => by omega, fun _ i hi => ?_, fun _ => by omega⟩
    rcases bD i hi with f | ⟨i', i1, f⟩
    · rw [f]; exact g1
    · rw [f, hD]; exact D i' (by omega)
  · have g3 : B₁.g = 3 := by rw [hg, g, p]; rfl
    obtain ⟨a', a3, a4, x0, y0, after, e1, e2⟩ := last_cross h hK p ns S d R
    have a5 : a' < s.B.o - 1 := by
      have pp := plan_pos' h hK (by omega) ns S d (k := s.B.o - 1) (by omega) (by omega)
      rw [← hg, g3, (adv_xy _).2.2.2.1] at pp
      rcases Nat.eq_or_lt_of_le (show a' ≤ s.B.o - 1 by omega) with e | e
      · rw [← e, x0] at pp; omega
      · exact e
    have up := after_cross h R E p a3 after
    obtain ⟨T, FT⟩ := B₁.turn_h_fine F₁ g3 (a' := a') (by omega) (by omega) z1 z2' z3' z4' b1' b2' (by rw [hp]; exact x0) (fun i i1 i2 => by rw [hp]; exact after i i1 (by omega)) (by rw [hD]; exact ⟨e1, e2⟩)
      (fun i i1 i2 => by rw [hD]; exact up i i1 (by omega)) (fun i t i1 => chain' i t (by omega)) (fun k t k1 => tips' k t (by omega)) (A := B₁.n) (M := B₁.n + 8 + N) le_rfl (by omega)
    refine ⟨B₁, z, _, _, a', _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, zz, a3, by omega, by omega, by omega, fun _ => by omega, fun _ => ⟨(s.B.Γ.p a').2.toNat, 0, ?_⟩, fun _ => by omega, fun _ _ _ => rfl⟩
    apply Prod.ext
    · change (s.B.Γ.p a').1 = -((0 : ℕ) : ℤ); rw [x0]; rfl
    · change (s.B.Γ.p a').2 = (((s.B.Γ.p a').2.toNat : ℕ) : ℤ) + ((0 : ℕ) : ℤ); omega
  · have D := U.2.2 (by omega)
    have g1 : B₁.g = 4 := by omega
    have d0 := D 0 (by omega)
    obtain ⟨A, b, T, FT, bD⟩ := B₁.turn_long_fine F₁ z1 z2' (z3' z le_rfl z2') z4' b1' b2' (by rw [g1]; decide) (by rw [hD]; omega) (fun i hi => by rw [hD, g1, D i (by omega)]; decide) base'
      (fun i t i1 => chain' i t (by omega)) (fun k t k1 => tips' k t (by omega)) (M := B₁.n + 8 + N) (by omega)
    refine ⟨B₁, z, A, b, B₁.a, _, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, zz, by omega, by omega, a1, by omega, fun _ => by omega, fun _ => ?_, fun _ => by omega, fun _ i hi => ?_⟩
    · rw [ha]; exact s.above (by omega) (by omega)
    · rcases bD i hi with f | ⟨i', i1, f⟩
      · rw [f]; exact g1
      · rw [f, hD]; exact D i' (by omega)

/-- **`At.turned`, the geometry, for every board that is `Ready`:** `turned_move` for both starts, and the new board is `Fine`.  `y` (the front or the node before it) is the new front in the old path; the plan of the new
board has the `e` directions of the old plan before its last ray, then only the new final direction; `m`: length of the new chain. -/
theorem ready_move (K3 : 0 ≤ c.K₃) (hK : K ≤ c.η * Kf) {K' : ℝ} (hK' : 0 ≤ K') (hK2 : 2 + K' / c.η + K ≤ c.K₂) {s : State c K Kf Λ} (h4 : s.ph ≤ 4) (tn : s.turn) (ns : ¬ s.start) (sf : (ruleOf C).safe c s)
    (S : (ruleOf C).Sector c s) (R : Round s) (d : Due s) (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) (F : s.B.Fine) (rd : s.B.Ready) :
    ∃ (B' : Board) (tag' : ℕ → ℕ) (e y : ℕ), B'.Fine ∧ B'.g = s.B.g + 1 ∧ B'.o + e < B'.n ∧ (∀ k, B'.o + e ≤ k → k < B'.n → B'.Γ.D k = B'.g) ∧ B'.Tagged tag' ∧ B'.Base (s.ph + 1) ∧
      (y ≤ s.B.o ∧ s.B.o ≤ y + 1 ∧ y + e < s.B.n ∧ (∀ i, i < e → B'.Γ.D (B'.o + i) = s.B.Γ.D (y + i)) ∧ (∀ k, y + e ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g) ∧
        (0 < e → y = s.B.o ∧ s.B.Γ.D (y + e - 1) = s.B.g + 1) ∧ B'.Γ.p B'.o = s.B.Γ.p y ∧ ∃ m, B'.o = B'.a + m ∧ m ≤ y - s.B.a ∧ (0 < e → 2 ≤ m) ∧ ∀ j, j < m → B'.Γ.D (B'.o - 1 - j) = s.B.Γ.D (y - 1 - j)) ∧
      ∀ (V' : ℝ) (late' : Prop) (mk : Λ.Mark), c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K + K' * e →
        ((∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K) →
        (late' ↔ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o)) → Λ.legal (s.ph + 1) (s.clock + 1) False late' False V' B' tag' mk →
        ∃ t : State c K Kf Λ, TurnMove s t ∧ t.B = B' ∧ t.tag = tag' ∧ t.V = V' := by
  obtain ⟨k, hk⟩ := exists_nat_ge (c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))| + ((s.B.n : ℕ) : ℝ))
  obtain ⟨B₁, z, A, b, a', M, T, FT, hp, hD, hg, hn', o1, o2, z1, z2, z3, sh, zz, a1, a5, a2, NM, low2, hi3, new2, new3⟩ := ready_board h K3 hK h4 ns sf S R d E U F rd k
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have hη := h.η; have hn := h.n; have hf := h.Kf2; have k1 := h.K₁; have k0 := h.K0; have kJ := h.J
  have az : a' + (z - a') = z := by omega
  have front : T.board.Γ.p T.board.o = s.B.Γ.p B₁.o := by
    change (T.sp.walk M).p (A + (B₁.o - a')) = _
    rw [T.mid (by omega), show a' + (B₁.o - a') = B₁.o by omega, hp]
  have goal : T.board.Γ.p T.board.n = s.B.Γ.p z + ku M (s.B.g + 1) := by
    change (T.sp.walk M).p (A + (z - a') + M) = _
    rw [T.ray M, az, hp, hg]
  have foot : T.board.Γ.p T.board.a = s.B.Γ.p a' := by
    change (T.sp.walk M).p A = _
    rw [T.old le_rfl, T.sp.join, hp]
  have nodes : ∀ i, i ≤ B₁.o - a' → T.board.Γ.p (T.board.a + i) = s.B.Γ.p (a' + i) := fun i hi => (T.mid (by omega)).trans (hp _)
  have numb : ((T.board.n : ℕ) : ℝ) - ((T.board.o : ℕ) : ℝ) = M + ((z : ℝ) - B₁.o) := by
    have : (T.board.n : ℤ) - T.board.o = M + ((z : ℤ) - B₁.o) := by
      change ((A + (z - a') + M : ℕ) : ℤ) - ((A + (B₁.o - a') : ℕ) : ℤ) = _; omega
    exact_mod_cast this
  have e0 : (((z - B₁.o : ℕ) : ℕ) : ℝ) = (z : ℝ) - B₁.o := by rw [Nat.cast_sub z1]
  have reach : av (s.B.g + 1) (s.B.Γ.p B₁.o) - ((z : ℝ) - B₁.o) + M ≤ av (s.B.g + 1) (T.board.Γ.p T.board.n) := by
    have l := (abs_le.mp (s.B.Γ.near (s.B.g + 1) z1 (show z ≤ B₁.o + (z - B₁.o) by omega) z2.le)).1
    rw [e0] at l
    have q : av (s.B.g + 1) (T.board.Γ.p T.board.n) = av (s.B.g + 1) (s.B.Γ.p z) + M := by
      rw [goal]; unfold av; rw [(adv_ku_self (s.B.g + 1) (s.B.Γ.p z) M).1]; push_cast; ring
    linarith
  have zn : (z : ℝ) ≤ s.B.n := by exact_mod_cast z2.le
  have o0 : (0 : ℝ) ≤ B₁.o := Nat.cast_nonneg _
  have zo : (0 : ℝ) ≤ (z : ℝ) - B₁.o := by have : (B₁.o : ℝ) ≤ z := by exact_mod_cast z1
                                           linarith
  have n1 : -(|av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))|) ≤ av (s.B.g + 1) (s.B.Γ.p B₁.o) := by
    have q1 := neg_abs_le (av (s.B.g + 1) (s.B.Γ.p s.B.o)); have q2 := neg_abs_le (av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1)))
    have q3 := abs_nonneg (av (s.B.g + 1) (s.B.Γ.p s.B.o)); have q4 := abs_nonneg (av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1)))
    rcases (show B₁.o = s.B.o ∨ B₁.o = s.B.o - 1 by omega) with e | e <;> rw [e] <;> linarith
  have tg : T.board.Tagged (fun i => s.tag (a' + (i - A))) := by
    refine E.part (a' := a') (m := B₁.o - a') a1 rfl (by omega) (fun i hi => (T.midD (by omega)).trans (hD _)) (fun i _ => ?_)
    change s.tag (a' + (A + i - A)) = _
    rw [show A + i - A = i by omega]
  have BB : T.board.Base (s.ph + 1) := by
    refine ⟨fun p => absurd p (Nat.succ_ne_zero _), fun _ p i hi => ?_, fun p i hi => ?_⟩
    · have q := new2 (by omega) i hi
      have e := spD_base B₁.Γ b a' (z - a') (B₁.g + 1) hi
      change spD B₁.Γ b a' (z - a') (B₁.g + 1) i = 1 ∨ spD B₁.Γ b a' (z - a') (B₁.g + 1) i = 2
      rw [e]; exact q
    · have q := new3 (by omega) i hi
      have e := spD_base B₁.Γ b a' (z - a') (B₁.g + 1) hi
      change spD B₁.Γ b a' (z - a') (B₁.g + 1) i = 4
      rw [e]; exact q
  refine ⟨T.board, fun i => s.tag (a' + (i - A)), z - B₁.o, B₁.o, FT, by change B₁.g + 1 = _; rw [hg], ?_, ?_, tg, BB, ⟨o1, o2, by omega, fun i hi => ?_, fun i j1 j2 => z3 i (by omega) j2,
    fun x => ⟨(zz (by omega)).1, by rw [show B₁.o + (z - B₁.o) - 1 = z - 1 by omega]; exact (zz (by omega)).2⟩, front, ⟨B₁.o - a', rfl, by omega, fun x => by have := (zz (by omega)).1; omega, fun j hj => ?_⟩⟩, fun V' late' mk v1 v2 v3 hl leg => ?_⟩
  · have := T.M1; change A + (B₁.o - a') + (z - B₁.o) < A + (z - a') + M; omega
  · intro i j1 j2
    change A + (B₁.o - a') + (z - B₁.o) ≤ i at j1
    obtain ⟨t, rfl⟩ : ∃ t, i = A + (z - a') + t := ⟨i - (A + (z - a')), by omega⟩
    exact T.rayD t
  · change (T.sp.walk M).D (A + (B₁.o - a') + i) = _
    rw [show A + (B₁.o - a') + i = A + (B₁.o - a' + i) by omega, T.midD (by omega), hD, show a' + (B₁.o - a' + i) = B₁.o + i by omega]
  · change (T.sp.walk M).D (A + (B₁.o - a') - 1 - j) = _
    rw [show A + (B₁.o - a') - 1 - j = A + (B₁.o - a' - 1 - j) by omega, T.midD (by omega), hD, show a' + (B₁.o - a' - 1 - j) = B₁.o - 1 - j by omega]
  · refine ⟨⟨s.ph + 1, s.clock + 1, False, late', False, V', T.board, fun i => s.tag (a' + (i - A)), ?_, fun p => ?_, fun p _ => ?_, fun _ _ => v1, fun _ _ => v3, fun _ _ => hl.mpr, False.elim,
      fun i j1 j2 => ?_, fun i j j1 j2 j3 => ?_, mk, leg, fun p => by omega⟩, ⟨tn, h4, rfl, fun x => x, ⟨a', B₁.o - a', a1, rfl, by omega, by omega, fun i hi => ⟨nodes i hi, ?_⟩⟩, ?_, ?_, fun x => ?_⟩, rfl, rfl, rfl⟩
    · change B₁.g + 1 = _; rw [if_pos (by omega), hg, g]; push_cast; ring
    · obtain ⟨i, i', e, -⟩ := s.below (by omega)
      rw [foot, low2 (by omega)]; exact ⟨i, i', e, fun p' => by omega⟩
    · rw [foot]; exact hi3 (by omega)
    · change A ≤ i at j1; change i ≤ A + (B₁.o - a') at j2
      have := s.tag_le (a' + (i - A)) (by omega) (by omega); omega
    · change A ≤ i at j1; change j ≤ A + (B₁.o - a') at j3
      exact s.tag_mono _ _ (by omega) (by omega) (by omega)
    · change s.tag (a' + (A + i - A)) = _
      rw [show A + i - A = i by omega]
    · change c.n ≤ av (s.B.g + 1) (T.board.Γ.p T.board.n)
      have : (k : ℝ) ≤ M := by exact_mod_cast NM
      linarith
    · change V' ≤ c.η * (av (s.B.g + 1) (T.board.Γ.p T.board.n) - av (s.B.g + 1) (T.board.Γ.p T.board.o)) + c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
      rw [front]
      rw [numb, e0] at v2
      have r1 := mul_le_mul_of_nonneg_left reach hη.le
      set X := s.V - c.η * ((s.B.rr : ℤ) : ℝ)
      set y := (z : ℝ) - B₁.o
      have y1 : 0 ≤ c.η * y := mul_nonneg hη.le zo
      have r2 : K' * y = K' / c.η * (c.η * y) := by field_simp
      have r3 : K' / c.η * (c.η * y) ≤ K' / c.η * (X + K) := mul_le_mul_of_nonneg_left sh (div_nonneg hK' hη.le)
      have r4 : (2 + K' / c.η + K) * (1 + X + c.K₁) ≤ c.K₂ * (1 + X + c.K₁) := mul_le_mul_of_nonneg_right hK2 (by linarith)
      have r5 : 0 ≤ K' / c.η * (1 + c.K₁ - K) := mul_nonneg (div_nonneg hK' hη.le) (by linarith)
      have r6 : 0 ≤ K * (X + c.K₁) := mul_nonneg k0 (by linarith)
      nlinarith
    · have := hl.mp x
      change 2 * av (B₁.g + 1 - 1) (T.board.Γ.p T.board.o) ≤ av (B₁.g + 1) (T.board.Γ.p T.board.o) at this
      rw [show B₁.g + 1 - 1 = s.B.g by rw [hg]; ring, show B₁.g + 1 = s.B.g + 1 by rw [hg]] at this
      have := div_nonneg hK' hη.le
      linarith

end

end KagomeFront
