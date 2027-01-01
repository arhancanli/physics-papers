/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TurnedMove

/-! # Steps (a) and (f): the boards of `At.begins`, `At.fails` and `At.last`

`start_state`, `fresh_state`: from every node of `K'` there is a start state and the state after the first `lam` edges of the first ray (`Rule.Fresh`).  The board is one straight line.
`Board.cut`: the target line is put nearer, the path stays.  `last_move`: this is step (f) (`LastMove`).
The new cost and the legal mark are arguments: they come from the weights and from the law of the walk.  Nothing is said here about probabilities. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

/-- a straight board: base path, first ray and plan on one line of direction 0; `P` is the first node of the chain -/
def Board.straight (P : ℤ × ℤ) (a o n : ℕ) (a1 : 1 ≤ a) (ao : a ≤ o) (on : o < n) : Board where
  g := 0
  n := n
  a := a
  o := o
  Γ :=
    { p := fun i => (P.1 + (i : ℤ) - a, P.2)
      D := fun _ => 0
      step := fun i _ => by
        have u0 : u 0 = ((1 : ℤ), (0 : ℤ)) := by decide
        rw [u0]
        apply Prod.ext
        · change P.1 + ((i + 1 : ℕ) : ℤ) - a = P.1 + (i : ℤ) - a + 1; push_cast; ring
        · change P.2 = P.2 + 0; ring
      simple := fun i j hij _ e => by
        have := congrArg Prod.fst e
        change P.1 + (i : ℤ) - a = P.1 + (j : ℤ) - a at this
        omega
      turn := fun _ _ => by omega }
  a_pos := a1
  a_le := ao
  o_lt := on
  right := fun _ _ _ => Or.inl rfl
  last := fun _ _ => rfl
  target := fun i hi => by
    rw [(adv_xy _).1, (adv_xy _).1]; change P.1 + (i : ℤ) - a < P.1 + (n : ℤ) - a; omega
  base := fun i _ => by
    rw [(adv_xy _).1, (adv_xy _).1]; change P.1 + ((0 : ℕ) : ℤ) - a ≤ P.1 + (i : ℤ) - a; omega
  slit := fun i hi => by
    rw [(adv_xy _).1, (adv_xy _).1]; change P.1 + (i : ℤ) - a ≤ P.1 + (a : ℤ) - a; omega

/-- the target line at the height `l`, nearer than before -/
theorem Board.cut (B : Board) {l : ℤ} (l1 : B.top < l) (l2 : l ≤ advance B.g (B.Γ.p B.n)) :
    ∃ (B' : Board) (z : ℕ), B'.g = B.g ∧ B'.a = B.a ∧ B'.o = B.o ∧ (∀ i, B'.Γ.p i = B.Γ.p i) ∧ (∀ i, B'.Γ.D i = B.Γ.D i) ∧ advance B.g (B.Γ.p B'.n) = l ∧ B.o ≤ z ∧ z < B'.n ∧
      (∀ k, z ≤ k → k < B'.n → B'.Γ.D k = B'.g) ∧ (z : ℤ) + B.rr ≤ B.n ∧ (B'.n : ℤ) = z + (l - advance B.g (B.Γ.p z)) := by
  obtain ⟨z, z1, z2, z3, z4, z5⟩ := B.corner
  have low : ∀ i, B.o ≤ i → i ≤ z → advance B.g (B.Γ.p i) ≤ B.top := by
    intro i i1 i2
    rcases Nat.eq_or_lt_of_le i1 with e | e
    · rw [← e]; exact B.le_top B.a_le le_rfl
    · by_contra hh
      have := z5 (i - 1) (by omega) (by omega) (by rw [show i - 1 + 1 = i by omega]; omega)
      omega
  have low' : ∀ i, i ≤ z → advance B.g (B.Γ.p i) ≤ B.top := by
    intro i i2
    rcases Nat.lt_or_ge B.o i with e | e
    · exact low i e.le i2
    · rcases Nat.lt_or_ge i B.a with f | f
      · exact (B.slit i f.le).trans (B.le_top le_rfl B.a_le)
      · exact B.le_top f e
  have lz := low z z1 le_rfl
  have ray : ∀ m, z + m ≤ B.n → advance B.g (B.Γ.p (z + m)) = advance B.g (B.Γ.p z) + m := fun m hm => (B.Γ.ray_adv z m hm (fun k k1 k2 => z3 k k1 (by omega))).1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = l - advance B.g (B.Γ.p z) := ⟨(l - advance B.g (B.Γ.p z)).toNat, by omega⟩
  have top := ray (B.n - z) (by omega)
  rw [show z + (B.n - z) = B.n by omega] at top
  have mn : z + m ≤ B.n := by omega
  have goal := ray m mn
  refine ⟨⟨B.g, z + m, B.a, B.o, B.Γ.first (z + m) mn, B.a_pos, B.a_le, by omega, fun k k1 k2 => B.right k k1 (by omega), fun k hk => z3 k (by omega) (by omega), fun i hi => ?_,
    fun i hi => B.base i (by omega), B.slit⟩, z, rfl, rfl, rfl, fun _ => rfl, fun _ => rfl, by change advance B.g (B.Γ.p (z + m)) = l; omega, z1, by change z < z + m; omega,
    fun k k1 k2 => z3 k k1 (by change k < z + m at k2; omega), z4, by change ((z + m : ℕ) : ℤ) = _; push_cast; omega⟩
  change advance B.g (B.Γ.p i) < advance B.g (B.Γ.p (z + m))
  rcases Nat.lt_or_ge z i with e | e
  · have := ray (i - z) (by omega)
    rw [show z + (i - z) = i by omega] at this
    omega
  · have := low' i e; omega

section

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι] (h : Room c K Kf)

omit [Fintype ι] in
/-- **(a), a start** at the node `-(i u_1 + i' u_2)` of `K'` -/
theorem start_state {i i' : ℕ} (hi : |(i : ℝ) - i'| ≤ c.K₂) :
    ∃ B' : Board, B'.Γ.p B'.a = ((i' : ℤ), -(i : ℤ) - i') ∧ ∀ (V' : ℝ) (mk : Λ.Mark), Λ.legal 0 0 True False False V' B' (fun _ => 0) mk →
      ∃ t : State c K Kf Λ, t.start ∧ t.ph = 0 ∧ t.B = B' := by
  refine ⟨Board.straight ((i' : ℤ), -(i : ℤ) - i') 1 1 2 le_rfl le_rfl (by omega), ?_, fun V' mk leg => ?_⟩
  · apply Prod.ext
    · change (i' : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = i'; ring
    · rfl
  · refine ⟨⟨0, 0, True, False, False, V', _, fun _ => 0, rfl, fun _ => ⟨i, i', ?_, fun _ => hi⟩, fun p _ => by omega, fun n _ => (n trivial).elim, fun n _ => (n trivial).elim, fun _ n => (n trivial).elim,
      id, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, mk, leg, fun _ n => (n trivial).elim⟩, trivial, rfl, rfl⟩
    apply Prod.ext
    · change (i' : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = i'; ring
    · rfl

include h

/-- **(a), the first `lam` edges are cut.** -/
theorem fresh_state {i i' : ℕ} (hi : |(i : ℝ) - i'| ≤ c.K₂) (l1 : 1 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (sm : ∀ j, -c.n + c.lam ≤ av j ((i' : ℤ), -(i : ℤ) - i')) :
    ∃ B' : Board, B'.Γ.p B'.a = ((i' : ℤ), -(i : ℤ) - i') ∧ B'.g = 0 ∧ B'.a + c.lam = B'.o ∧ (∀ k, B'.Γ.D k = 0) ∧ B'.Tagged (fun _ => 0) ∧ ∀ (V' : ℝ) (late' : Prop) (mk : Λ.Mark),
      c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + c.K₀ →
        (late' ↔ 2 * av (-1) (B'.Γ.p B'.o) ≤ av 0 (B'.Γ.p B'.o)) → Λ.legal 0 0 False late' False V' B' (fun _ => 0) mk →
        ∃ t : State c K Kf Λ, t.B = B' ∧ t.V = V' ∧ Under t ∧ ∀ (C : Coins (State c K Kf Λ) ι) (s : State c K Kf Λ), s.B.Γ.p s.B.a = ((i' : ℤ), -(i : ℤ) - i') → (ruleOf C).Fresh c s t := by
  obtain ⟨M, hM⟩ := exists_nat_ge c.n
  obtain ⟨B, hB⟩ : ∃ B, B = Board.straight ((i' : ℤ), -(i : ℤ) - i') 1 (1 + c.lam) (1 + c.lam + (M + 1)) le_rfl (by omega) (by omega) := ⟨_, rfl⟩
  have bg : B.g = 0 := by rw [hB]; rfl
  have ba : B.a = 1 := by rw [hB]; rfl
  have bo : B.o = 1 + c.lam := by rw [hB]; rfl
  have bn : B.n = 1 + c.lam + (M + 1) := by rw [hB]; rfl
  have bD : ∀ k, B.Γ.D k = 0 := fun k => by rw [hB]; rfl
  have bp : ∀ k, B.Γ.p k = ((i' : ℤ) + (k : ℤ) - ((1 : ℕ) : ℤ), -(i : ℤ) - i') := fun k => by rw [hB]; rfl
  clear hB
  have foot : B.Γ.p B.a = ((i' : ℤ), -(i : ℤ) - i') := by
    rw [bp, ba]; apply Prod.ext
    · change (i' : ℤ) + ((1 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) = i'; ring
    · rfl
  have a0 : ∀ k, advance 0 (B.Γ.p k) = (i' : ℤ) + k - 1 := fun k => by rw [bp, (adv_xy _).1]; push_cast; ring
  have top : B.top = (i' : ℤ) + c.lam := by
    obtain ⟨k, k1, k2, k3⟩ := B.top_at
    have k4 := B.le_top B.a_le le_rfl
    rw [bg, a0] at k3 k4
    rw [bo] at k2 k4
    push_cast at k4
    omega
  have rr : B.rr = (M : ℤ) + 1 := by
    have : B.rr = advance B.g (B.Γ.p B.n) - B.top := rfl
    rw [this, bg, a0, top, bn]; push_cast; ring
  have len : (B.n : ℝ) - B.o = (M : ℝ) + 1 := by rw [bn, bo]; push_cast; ring
  have near : ∀ k, B.a ≤ k → k ≤ B.o → ∀ j, |av j (B.Γ.p k) - av j (B.Γ.p B.a)| ≤ c.lam := fun k k1 k2 j => B.Γ.near j k1 (by omega) (by have := B.o_lt; omega)
  have near' : ∀ k, B.a ≤ k → k ≤ B.o → ∀ j, |av j (B.Γ.p k) - av j (B.Γ.p B.o)| ≤ c.lam := fun k k1 k2 j => by
    rw [abs_sub_comm]; exact B.Γ.near j k2 (by omega) B.o_lt.le
  have hf := h.K₂
  refine ⟨B, foot, bg, by omega, bD, fun k _ _ => Or.inl (by rw [bD]; exact le_rfl), fun V' late' mk v1 v2 v3 hl leg => ?_⟩
  refine ⟨⟨0, 0, False, late', False, V', B, fun _ => 0, by rw [bg]; rfl, fun _ => ⟨i, i', foot, fun _ => hi⟩, fun p _ => by omega, fun _ _ => v1, fun _ _ _ => v2, fun _ _ x => ?_,
    False.elim, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, mk, leg, fun _ _ _ k k1 k2 => ⟨rfl, fun j => (near' k k1 k2 j).trans lf⟩⟩, rfl, rfl, ?_, fun C s hs => ?_⟩
  · refine hl.mpr ?_
    rw [bg] at x; exact x
  · refine ⟨fun _ k _ => bD k, fun p => ?_, fun p => ?_, fun p => ?_, fun p => ?_, fun k k1 k2 j => ?_⟩
    · change 1 ≤ 0 at p; omega
    · change 4 ≤ 0 at p; omega
    · change 1 ≤ 0 at p; omega
    · change 4 ≤ 0 at p; omega
    · change -c.n ≤ av j (B.Γ.p k)
      have q := (abs_le.mp (near k k1 k2 j)).1
      rw [foot] at q
      have := sm j
      linarith
  · have g0 : B.g = 0 := bg
    refine ⟨rfl, fun x => x, rfl, ?_, ?_, ?_, ?_, fun j => ?_, fun x => ?_⟩
    · change B.Γ.p B.a = s.B.Γ.p s.B.a; rw [foot, hs]
    · change V' - c.η * ((B.rr : ℤ) : ℝ) ≤ c.K₀
      rw [rr]; rw [len] at v3; push_cast; linarith
    · unfold Rule.depth
      rw [dir_g]
      change (c.lam : ℝ) ≤ av B.g (B.Γ.p B.n) - ((B.rr : ℤ) : ℝ) - av B.g (B.Γ.p B.a)
      unfold av
      rw [bg, a0, a0, rr, bn, ba]; push_cast; linarith
    · change c.n ≤ av 0 (B.Γ.p B.n)
      unfold av
      rw [a0, bn]; push_cast
      have : (0 : ℝ) ≤ i' := Nat.cast_nonneg _
      have : (0 : ℝ) ≤ c.lam := Nat.cast_nonneg _
      linarith
    · change |av j (B.Γ.p B.o) - av j (B.Γ.p B.a)| ≤ c.K₂
      have := near B.o B.a_le le_rfl j
      linarith
    · change late' at x
      change 2 * av (-1) (B.Γ.p B.o) ≤ av 0 (B.Γ.p B.o) + c.K₂
      have := hl.mp x
      have := h.Kf2
      linarith

/-- **(f)** The target line at the height `l`: every `l` in front of the chain, not farther than the old line, with `η (l - top) ≤ Q (1 + X + K₁)`.  (The text takes the highest line that is eight steps
behind the chain and behind the place where the plan meets `K'`; that this place is near is not said here.) -/
theorem last_move {C : Coins (State c K Kf Λ) ι} {K' Q : ℝ} (hK' : 0 ≤ K') (hQ : 0 ≤ Q) (hK2 : 2 + K' / c.η + K + Q ≤ c.K₂) {s : State c K Kf Λ} (p5 : s.ph = 5) (tn : s.turn) (ns : ¬ s.start)
    (E : s.B.Tagged s.tag) (U : Under s) (sf : (ruleOf C).safe c s) {l : ℤ} (l1 : s.B.top < l) (l2 : l ≤ advance s.B.g (s.B.Γ.p s.B.n))
    (l3 : c.η * ((l : ℝ) - ((s.B.top : ℤ) : ℝ)) ≤ Q * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)) :
    ∃ (B' : Board) (e : ℕ), B'.g = 5 ∧ B'.rr = l - s.B.top ∧ B'.o + e < B'.n ∧ (∀ k, B'.o + e ≤ k → k < B'.n → B'.Γ.D k = B'.g) ∧ B'.Tagged s.tag ∧ ∀ (V' : ℝ) (mk : Λ.Mark),
      c.η * ((B'.n : ℝ) - B'.o) ≤ V' + K → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K + K' * e → ((∀ k, B'.o + 1 ≤ k → k < B'.n → B'.Γ.D k = B'.g) → V' ≤ c.η * ((B'.n : ℝ) - B'.o) + K) →
        Λ.legal 6 (s.clock + 1) False False False V' B' s.tag mk → ∃ t : State c K Kf Λ, LastMove s t ∧ t.B = B' ∧ t.tag = s.tag ∧ t.V = V' ∧ Under t := by
  obtain ⟨B', z, e1, e2, e3, e4, e5, e6, z1, z2, z3, z4, z5⟩ := s.B.cut l1 l2
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_pos (by omega), p5]; rfl
  have hη := h.η; have k1 := h.K₁; have k0 := h.K0; have kJ := h.J
  have top : B'.top = s.B.top := by
    obtain ⟨i, i1, i2, i3⟩ := B'.top_at
    obtain ⟨j, j1, j2, j3⟩ := s.B.top_at
    have q1 := B'.le_top (i := j) (by omega) (by omega)
    have q2 := s.B.le_top (i := i) (by omega) (by omega)
    rw [e1, e4] at i3 q1
    omega
  have tg : B'.Tagged s.tag := fun i i1 i2 => by rw [e5]; exact E i (by omega) (by omega)
  have p6 : s.ph ≤ 6 := by omega
  have n1 : (s.B.n : ℤ) - s.B.o ≥ (z : ℤ) - s.B.o + s.B.rr := by omega
  have v := s.cost_ge ns p6
  have sh : c.η * ((z : ℝ) - s.B.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K := by
    have q : (z : ℝ) + ((s.B.rr : ℤ) : ℝ) ≤ s.B.n := by exact_mod_cast z4
    have := mul_le_mul_of_nonneg_left q hη.le
    linarith
  have zo : (0 : ℝ) ≤ (z : ℝ) - s.B.o := by
    have : (s.B.o : ℝ) ≤ z := by exact_mod_cast z1
    linarith
  have zn : z ≤ s.B.n := by have := s.B.rr_pos; omega
  have back := plan_adv h ns p6 z1 zn
  refine ⟨B', z - s.B.o, by rw [e1, g5], ?_, by omega, fun k j1 j2 => z3 k (by omega) j2, tg, fun V' mk v1 v2 v3 leg => ?_⟩
  · have : B'.rr = advance B'.g (B'.Γ.p B'.n) - B'.top := rfl
    rw [this, e1, e4, e6, top]
  · refine ⟨⟨6, s.clock + 1, False, False, False, V', B', s.tag, by rw [e1, g5]; rfl, fun p => by omega, fun _ _ => ?_, fun _ _ => v1, fun _ _ => v3, fun p => by omega, False.elim,
      fun i i1 i2 => ?_, fun i j i1 i2 i3 => s.tag_mono i j (by omega) i2 (by omega), mk, leg, fun p => by omega⟩, ⟨tn, p5, rfl, fun x => x, e2, e3, fun i _ _ => ⟨e4 i, rfl⟩, ?_, ?_⟩, rfl, rfl, rfl, ?_⟩
    · rw [e4, e2]; exact s.above (by omega) p6
    · have := s.tag_le i (by omega) (by omega); omega
    · change s.B.top ≤ advance 5 (B'.Γ.p B'.n)
      rw [e4, ← g5, e6]; exact l1.le
    · change V' ≤ c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
      have len : (B'.n : ℝ) - B'.o = ((z : ℝ) - s.B.o) + ((l : ℝ) - av s.B.g (s.B.Γ.p z)) := by
        have : (B'.n : ℤ) - B'.o = ((z : ℤ) - s.B.o) + (l - advance s.B.g (s.B.Γ.p z)) := by omega
        unfold av; exact_mod_cast this
      rw [len, Nat.cast_sub z1] at v2
      set X := s.V - c.η * ((s.B.rr : ℤ) : ℝ)
      set y := (z : ℝ) - s.B.o
      have y1 : 0 ≤ c.η * y := mul_nonneg hη.le zo
      have r1 : c.η * (y + ((l : ℝ) - av s.B.g (s.B.Γ.p z))) = c.η * y + c.η * ((l : ℝ) - ((s.B.top : ℤ) : ℝ)) + (c.η * ((s.B.top : ℤ) : ℝ) - c.η * av s.B.g (s.B.Γ.p z)) := by ring
      have r2 : K' * y = K' / c.η * (c.η * y) := by field_simp
      have r3 : K' / c.η * (c.η * y) ≤ K' / c.η * (X + K) := mul_le_mul_of_nonneg_left sh (div_nonneg hK' hη.le)
      have r4 : (2 + K' / c.η + K + Q) * (1 + X + c.K₁) ≤ c.K₂ * (1 + X + c.K₁) := mul_le_mul_of_nonneg_right hK2 (by linarith)
      have r5 : 0 ≤ K' / c.η * (1 + c.K₁ - K) := mul_nonneg (div_nonneg hK' hη.le) (by linarith)
      have r6 : 0 ≤ K * (X + c.K₁) := mul_nonneg k0 (by linarith)
      have r7 : (2 + K' / c.η + K + Q) * (1 + X + c.K₁) = 2 * (1 + X + c.K₁) + K' / c.η * (X + K) + K' / c.η * (1 + c.K₁ - K) + K + K * (X + c.K₁) + Q * (1 + X + c.K₁) := by ring
      linarith
    · refine ⟨fun p => ?_, fun _ p => ?_, fun _ => ?_, fun _ p => ?_, fun _ => ?_, fun i i1 i2 j => ?_⟩
      · change 6 = 0 at p; omega
      · change 6 ≤ 3 at p; omega
      · change ∀ i, i < B'.a → B'.Γ.D i = 4
        intro i hi; rw [e5]; exact U.b4 (by omega) i (by omega)
      · change 6 ≤ 3 at p; omega
      · change av 5 (B'.Γ.p 0) ≤ _; rw [e4]; exact U.d4 (by omega)
      · change B'.a ≤ i at i1; change i ≤ B'.o at i2
        change -c.n ≤ av j (B'.Γ.p i)
        rw [e4]; exact U.small i (by omega) (by omega) j

end

end KagomeFront
