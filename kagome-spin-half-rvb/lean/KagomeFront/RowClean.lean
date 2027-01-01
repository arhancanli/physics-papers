/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.QuietField
import KagomeFront.StartLost

/-! # The first ray leaves the clean part clean

PAPER (l. 302, 308).  An edge with both ends left of or on `K'` that does not belong to `K'`: each of its three steps has an end strictly on the left (`clean_edge`), so its windows begin on the left (`seed_left`) and do not pass `K'`, which is cut (`left_pass`): `win_clean`.
The windows of the first ray begin at `A` or right of it and stay on the right (`win_rightK`).  A triangle on the left and one on the right have a common side only on `K'`.  Near row 0, where `K'` ends, the distance to the row of `A` is large enough.
The steps of the ray itself lie strictly right of `A` in the row of `A` (`row_out`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic

variable {x : ℕ → ℤ} {w : ℤ}

theorem onK_up {N j d : ℕ} (hj : j < N) (d6 : d < 6) (e : kn x (j + 1) + U d = kn x j) : OnK (kSteps x N) (kn x (j + 1)) d := fun _ hs => ⟨j, d, hj, d6, e, hs⟩

theorem onK_down {N j d : ℕ} (hj : j < N) (d6 : d < 6) (e : kn x (j + 1) + U d = kn x j) : OnK (kSteps x N) (kn x j) ((d + 3) % 6) := fun s hs => by
  obtain ⟨r, r3, e'⟩ := fine_iff.1 hs
  refine ⟨j, d, hj, d6, e, fine_iff.2 ⟨2 - r, by omega, ?_⟩⟩
  have q := stp_back (kn x (j + 1)) d6 (show 2 - r < 3 by omega)
  rw [e, show 2 - (2 - r) = r by omega] at q
  rw [q, e']

theorem clean_edge (k : KLine x w) {N : ℕ} {X : ℤ × ℤ} {d t : ℕ} (d6 : d < 6) (t3 : t < 3) (h1 : X ∈ NearK0 x) (h2 : X + U d ∈ NearK0 x) (low : X.2 ≤ -2) (big : -(N : ℤ) < X.2) (nk : ¬ OnK (kSteps x N) X d) :
    LeftPt x (org X d t) ∨ LeftPt x (org X d (t + 1)) := by
  obtain ⟨b, hb⟩ : ∃ b : ℕ, X.2 = -((b : ℤ) + 1) := ⟨(-X.2 - 1).toNat, by omega⟩
  have p0 : X.1 ≤ x (b + 1) := nearK0_le h1 (by push_cast; omega)
  have s0 := k.step b
  have s1 := k.step (b + 1)
  have L : ∀ (t j r : ℕ) (α β : ℤ), U d = (α, β) → r ≤ 3 → 0 < 3 * j + r → 3 * X.2 + (t : ℤ) * β = -((3 * j + r : ℕ) : ℤ) → 3 * X.1 + (t : ℤ) * α < 3 * x j + (r : ℤ) * (x (j + 1) - x j) → LeftPt x (org X d t) := by
    intro t j r α β u r3 pos e1 e2
    have o : org X d t = (3 * X.1 + (t : ℤ) * (U d).1, 3 * X.2 + (t : ℤ) * (U d).2) := rfl
    rw [o, u]
    refine ⟨by change 3 * X.2 + (t : ℤ) * β < 0; rw [e1]; omega, fun m hm => ?_⟩
    have hm : 3 * X.2 + (t : ℤ) * β = -(m : ℤ) := hm
    obtain rfl : m = 3 * j + r := by rw [e1] at hm; omega
    rw [kf_col x j r3]; exact e2
  have Xe : ∀ j : ℕ, X.1 = x j → X.2 = -(j : ℤ) → X = kn x j := fun j a b => Prod.ext a b
  interval_cases d
  · have p1 : X.1 + 1 ≤ x (b + 1) := nearK0_le (v := X + U 0) h2 (b := b + 1) (by change X.2 + 0 = _; push_cast; omega)
    exact Or.inl (L t (b + 1) 0 1 0 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
  · have p1 : X.1 + 0 ≤ x b := nearK0_le (v := X + U 1) h2 (b := b) (by change X.2 + 1 = _; omega)
    have ne : ¬ (X.1 = x (b + 1) ∧ X.1 = x b) := fun ⟨a1, a2⟩ => nk (by
      rw [Xe (b + 1) a1 (by push_cast; omega)]
      exact onK_up (by omega) (by norm_num) (Prod.ext (by change x (b + 1) + 0 = x b; omega) (by change -((b + 1 : ℕ) : ℤ) + 1 = -(b : ℤ); push_cast; ring)))
    interval_cases t
    · exact Or.inl (L 0 b 3 0 1 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
    · exact Or.inl (L 1 b 2 0 1 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
    · exact Or.inl (L 2 b 1 0 1 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
  · have p1 : X.1 + -1 ≤ x b := nearK0_le (v := X + U 2) h2 (b := b) (by change X.2 + 1 = _; omega)
    have ne : ¬ (X.1 = x (b + 1) ∧ X.1 - 1 = x b) := fun ⟨a1, a2⟩ => nk (by
      rw [Xe (b + 1) a1 (by push_cast; omega)]
      exact onK_up (by omega) (by norm_num) (Prod.ext (by change x (b + 1) + -1 = x b; omega) (by change -((b + 1 : ℕ) : ℤ) + 1 = -(b : ℤ); push_cast; ring)))
    have l1 : LeftPt x (org X 2 1) := L 1 b 2 (-1) 1 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega)
    interval_cases t
    · exact Or.inr l1
    · exact Or.inl l1
    · exact Or.inl (L 2 b 1 (-1) 1 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
  · have l1 : LeftPt x (org X 3 1) := L 1 (b + 1) 0 (-1) 0 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega)
    interval_cases t
    · exact Or.inr l1
    · exact Or.inl l1
    · exact Or.inl (L 2 (b + 1) 0 (-1) 0 rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
  · have p1 : X.1 + 0 ≤ x (b + 1 + 1) := nearK0_le (v := X + U 4) h2 (b := b + 1 + 1) (by change X.2 + -1 = _; push_cast; omega)
    have ne : ¬ (X.1 = x (b + 1) ∧ X.1 = x (b + 1 + 1)) := fun ⟨a1, a2⟩ => nk (by
      rw [Xe (b + 1) a1 (by push_cast; omega)]
      exact onK_down (d := 1) (by omega) (by norm_num) (Prod.ext (by change x (b + 1 + 1) + 0 = x (b + 1); omega) (by change -((b + 1 + 1 : ℕ) : ℤ) + 1 = -((b + 1 : ℕ) : ℤ); push_cast; ring)))
    have l1 : LeftPt x (org X 4 1) := L 1 (b + 1) 1 0 (-1) rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega)
    interval_cases t
    · exact Or.inr l1
    · exact Or.inl l1
    · exact Or.inl (L 2 (b + 1) 2 0 (-1) rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
  · have p1 : X.1 + 1 ≤ x (b + 1 + 1) := nearK0_le (v := X + U 5) h2 (b := b + 1 + 1) (by change X.2 + -1 = _; push_cast; omega)
    have ne : ¬ (X.1 = x (b + 1) ∧ X.1 + 1 = x (b + 1 + 1)) := fun ⟨a1, a2⟩ => nk (by
      rw [Xe (b + 1) a1 (by push_cast; omega)]
      exact onK_down (d := 2) (by omega) (by norm_num) (Prod.ext (by change x (b + 1 + 1) + -1 = x (b + 1); omega) (by change -((b + 1 + 1 : ℕ) : ℤ) + 1 = -((b + 1 : ℕ) : ℤ); push_cast; ring)))
    interval_cases t
    · exact Or.inl (L 0 (b + 1) 0 1 (-1) rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
    · exact Or.inl (L 1 (b + 1) 1 1 (-1) rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))
    · exact Or.inl (L 2 (b + 1) 2 1 (-1) rfl (by norm_num) (by omega) (by push_cast; omega) (by push_cast; omega))

/-- a step seen from its other end -/
theorem stp_turn (X : ℤ × ℤ) {d : ℕ} (d6 : d < 6) (t : ℕ) : Win.stp (org X d (t + 1)) ((d + 3) % 6) = Win.stp (org X d t) d := by
  interval_cases d <;> simp [Win.stp, org, Win.go, Win.U] <;> omega

/-- **a window of the clean part stays on the left** -/
theorem win_clean (k : KLine x w) {N : ℕ} {M : Set Win.Step} (inK : ∀ q ∈ kSteps x N, q ∈ M) {X : ℤ × ℤ} {d t : ℕ} (d6 : d < 6) (t3 : t < 3) (h1 : X ∈ NearK0 x) (h2 : X + U d ∈ NearK0 x) (low : X.2 ≤ -3) (big : -(N : ℤ) + 4 ≤ X.2)
    (nk : ¬ OnK (kSteps x N) X d) {T : Tri} (h : InWin M (org X d t) d T) : LeftTri x T := by
  induction h with
  | seed T a b =>
    rcases clean_edge k d6 t3 h1 h2 (by omega) (by omega) nk with l | l
    · exact seed_left k d6 l b
    · exact seed_left k (d := (d + 3) % 6) (Nat.mod_lt _ (by norm_num)) l (by rw [stp_turn X d6 t]; exact b)
  | pass T T' s h a b c e ih =>
    have q := win_at d6 t3 (InWin.pass T T' s h a b c e)
    unfold hexa at q
    simp only at q
    exact left_pass k ih a c (by omega) (by omega) fun q' => b (inK s q')

/-- a triangle is not on both sides -/
theorem left_right {T : Tri} (h : LeftTri x T) (q : rightK x T) : False := by
  obtain ⟨⟨p, r⟩, β⟩ := T
  obtain ⟨n0, l⟩ := h
  dsimp only at n0
  obtain ⟨m, hm⟩ : ∃ m : ℕ, r = -((m : ℤ) + 1) := ⟨(-r - 1).toNat, by omega⟩
  have l := l m hm
  have q := q m
  cases β
  · have a1 : p ≤ kf x m := l.2 rfl
    have a2 : kf x m + 1 ≤ p := q.2 rfl hm
    omega
  · have a1 : p + 1 ≤ kf x (m + 1) := l.1 rfl
    have a2 : kf x (m + 1) ≤ p := q.1 rfl hm
    omega

/-- **the windows of the clean part and of the first ray have nothing in common** -/
theorem row_apart (k : KLine x w) {N a j : ℕ} {R : ℤ} {z : Cell} (inK : ∀ q ∈ kSteps x N, q ∈ z.M) (a8 : 8 ≤ a) (aN : a + 2 ≤ N) (RN : R + 5 ≤ (N : ℤ)) {X : ℤ × ℤ} {d t : ℕ} (d6 : d < 6) (t3 : t < 3) (h1 : X ∈ quietN R x 0) (h2 : X + U d ∈ quietN R x 0)
    (nk : ¬ OnK (kSteps x N) X d) : z.Apart ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0) (own X d t) (org X d t, d) := by
  have rows : ∀ T ∈ z.win ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0), -(3 * (N : ℤ)) ≤ T.1.2 ∧ T.1.2 ≤ -3 * (a : ℤ) + 6 := fun T hT => by
    have n : Near (3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)) 0 T := by
      have hT : InWin z.M (3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)) 0 T := hT
      cases hT <;> assumption
    obtain ⟨-, -, q3, -, -, q6⟩ := patch_small 0 (by norm_num) _ n
    simp only at q3 q6; push_cast at q3 q6; omega
  have rt : ∀ T ∈ z.win ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0), rightK x T := win_rightK k inK (b := 3 * a) (by
    have q := col_at x a (show 0 ≤ 3 by norm_num)
    rw [Nat.add_zero] at q; rw [q]; push_cast; omega) fun T hT => by have := rows T hT; omega
  by_cases lo : X.2 ≤ -3
  · have rb : -R ≤ X.2 := h1.1.2.2.2.2.2
    have lt : ∀ T ∈ (z.add (own X d t)).win (org X d t, d), LeftTri x T := fun T hT => win_clean k (fun q hq => Or.inl (inK q hq)) d6 t3 h1.2.1 h2.2.1 lo (by omega) nk hT
    refine ⟨fun T h h' => left_right (lt T h) (rt T h'), fun T h T' h' s s1 s2 => ?_⟩
    by_contra c
    have r := rows T' h'
    exact left_right (left_pass k (lt T h) s1 s2 (by omega) r.1 fun q => c (Or.inl (inK s q))) (rt T' h')
  · have far : ∀ T ∈ (z.add (own X d t)).win (org X d t, d), ∀ T' ∈ z.win ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0), ¬ hexa 1 (T.1.1 - T'.1.1, T.1.2 - T'.1.2) := fun T h T' h' c => by
      have a1 := win_at d6 t3 (show InWin _ (org X d t) d T from h)
      have r := rows T' h'
      unfold hexa at a1 c
      simp only at a1 c
      omega
    exact ⟨fun T h h' => far T h T h' (by unfold hexa; simp), fun T h T' h' s s1 s2 => absurd (sides_near s1 s2) (far T h T' h')⟩

/-- the steps of the first ray are not steps of the clean part -/
theorem row_out {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (h1 : X ∈ NearK0 x) (h2 : X + U d ∈ NearK0 x) {a j : ℕ} {s : Win.Step} (hs : s ∈ fine X d) (e : s = Win.stp (3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)) 0) : False := by
  have e : s = ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0) := e
  obtain ⟨r, r3, e'⟩ := fine_iff.1 hs
  rw [e] at e'
  have e1 := congrArg (fun q : Win.Step => q.1.1) e'
  have e2 := congrArg (fun q : Win.Step => q.1.2) e'
  have e3 := congrArg (fun q : Win.Step => q.2) e'
  clear e' e hs
  have q1 := fun h => nearK0_le h1 (b := a) h
  have q2 := fun h => nearK0_le h2 (b := a) h
  interval_cases d <;> simp [Win.stp, org, Win.go, Win.U] at e1 e2 e3
  · have q : X.1 + 1 ≤ x a := q2 (by change X.2 + 0 = _; omega)
    omega
  · have q : X.1 ≤ x a := q1 (by omega)
    omega

/-- **the first ray: every outcome is clean where the start state was** -/
theorem row_clean (k : KLine x w) {N a lam : ℕ} {R : ℤ} {B : Board} {u : Cell} (mid : ∀ j, j < 3 * lam → B.rowStep j = ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0)) (inK : ∀ q ∈ kSteps x N, q ∈ u.M) (a8 : 8 ≤ a) (aN : a + 2 ≤ N) (RN : R + 5 ≤ (N : ℤ))
    (q : Quiet (quietN R x 0) (kSteps x N) u) : (∀ j, j < 3 * lam → Quiet (quietN R x 0) (kSteps x N) ((u.cuts (B.rowSteps j)).lose (B.rowStep j))) ∧ Quiet (quietN R x 0) (kSteps x N) (u.cuts (B.rowSteps (3 * lam))) := by
  have M : ∀ i, i ≤ 3 * lam → ∀ X d, d < 6 → X ∈ quietN R x 0 → X + U d ∈ quietN R x 0 → (∀ s ∈ fine X d, s ∉ u.M) → ∀ s ∈ fine X d, s ∉ (u.cuts (B.rowSteps i)).M := fun i hi X d d6 h1 h2 h s hs hm => by
    rcases rows_mem.1 hm with h' | ⟨r, r1, e⟩
    · exact h s hs h'
    · rw [mid r (by omega)] at e; exact row_out d6 h1.2.1 h2.2.1 hs e
  refine ⟨fun j hj X d d6 a1 b nk => ?_, fun X d d6 a1 b nk => ?_⟩
  · obtain ⟨q1, q2⟩ := q X d d6 a1 b nk
    refine ⟨fun s hs hm => M j hj.le X d d6 a1 b q1 s hs hm.1, q2.lose (Cell.cuts_U _ _) (fun s hs => rows_mem.2 (Or.inl hs)) fun t ht => ?_⟩
    rw [mid j hj]
    exact row_apart k (fun q hq => rows_mem.2 (Or.inl (inK q hq))) a8 aN RN d6 ht a1 b nk
  · obtain ⟨q1, q2⟩ := q X d d6 a1 b nk
    exact ⟨M _ le_rfl X d d6 a1 b q1, q2.cuts _⟩

end KagomeFront

#print axioms KagomeFront.row_clean
