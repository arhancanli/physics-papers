/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ExampleF
import KagomeFront.BeginProof
import KagomeFront.Invariant

/-! # A lost triangle of a clean start state hangs on a point to the right of `K'` and below the row of `A`

PAPER (l. 291, 308, 564).  Every fine triangle lies in exactly one coarse triangle, and this has a horizontal side `X, X + u_0`.  `tri_seen`: when cuts lie on coarse edges only, all nine fine triangles of both coarse triangles at a horizontal edge belong to the window of its middle
step (one reaches them through inner steps, which are never cut).  So the horizontal side of the coarse triangle of a lost triangle is not open (`lost_row`).  `clean_lost`: horizontal edges do not belong to `K'`; an edge that is not open lies below the row of `A` (`Beneath`) and not
with both ends left of or on `K'` (`Quiet`); so the right end of the horizontal side of the lost triangle is strictly right of `K'` and below the row of `A`, or it is far away. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic

/-- where the steps of coarse edges lie -/
theorem coarse_mod {X : ℤ × ℤ} {e : ℕ} (e6 : e < 6) {s : Win.Step} (h : s ∈ fine X e) : (s.2 = 0 → s.1.2 % 3 = 0) ∧ (s.2 = 1 → s.1.1 % 3 = 0) ∧ (s.2 = 2 → (s.1.1 + s.1.2) % 3 = 0) := by
  interval_cases e <;> simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> simp [Win.stp, org, Win.go, Win.U] <;> omega

/-- **the eighteen triangles at a horizontal coarse edge are in the window of its middle step** -/
theorem tri_seen {z : Cell} (co : z.Coarse) {X : ℤ × ℤ} (op : z.Open X 0) :
    (∀ i j : ℤ, 0 ≤ i → 0 ≤ j → i + j ≤ 2 → ((3 * X.1 + i, 3 * X.2 + j), true) ∉ z.U ∧ (1 ≤ i → ((3 * X.1 + i, 3 * X.2 + j), false) ∉ z.U)) ∧
      ∀ i j : ℤ, 1 ≤ j → j ≤ i → (i ≤ 2 → ((3 * X.1 + i, 3 * X.2 - j), true) ∉ z.U) ∧ (i ≤ 3 → ((3 * X.1 + i, 3 * X.2 - j), false) ∉ z.U) := by
  have W : ∀ T, InWin (z.add (own X 0 1)).M (org X 0 1) 0 T → T ∉ z.U := fun T h => (op 1 (by norm_num)).tri T h
  have cs : ∀ s ∈ (z.add (own X 0 1)).M, (s.2 = 0 → s.1.2 % 3 = 0) ∧ (s.2 = 1 → s.1.1 % 3 = 0) ∧ (s.2 = 2 → (s.1.1 + s.1.2) % 3 = 0) := fun s hs => by
    rcases hs with q | q
    · obtain ⟨X', e, e6, q⟩ := co s q; exact coarse_mod e6 q
    · exact coarse_mod (X := X) (by norm_num) (List.mem_of_mem_take q)
  have o1 : org X 0 1 = (3 * X.1 + 1, 3 * X.2) := Prod.ext (by change 3 * X.1 + ((1 : ℕ) : ℤ) * 1 = _; push_cast; ring) (by change 3 * X.2 + ((1 : ℕ) : ℤ) * 0 = _; ring)
  have sd : Win.stp (org X 0 1) 0 = ((3 * X.1 + 1, 3 * X.2), 0) := by rw [o1]; rfl
  have go : ∀ {T : Tri} (s : Win.Step) (a b : ℤ) (β : Bool), InWin (z.add (own X 0 1)).M (org X 0 1) 0 T → s ∈ sides T → ¬ ((s.2 = 0 → s.1.2 % 3 = 0) ∧ (s.2 = 1 → s.1.1 % 3 = 0) ∧ (s.2 = 2 → (s.1.1 + s.1.2) % 3 = 0)) → s ∈ sides ((3 * X.1 + a, 3 * X.2 + b), β) →
      ((a - 1, b), β) ∈ patch 0 → InWin (z.add (own X 0 1)).M (org X 0 1) 0 ((3 * X.1 + a, 3 * X.2 + b), β) := fun s a b β h1 h2 h3 h4 h5 =>
    InWin.pass _ _ s h1 h2 (fun q => h3 (cs s q)) h4 (near_of (a - 1) b β h5 (by rw [o1]; exact Prod.ext (Prod.ext (by change 3 * X.1 + a = 3 * X.1 + 1 + (a - 1); ring) rfl) rfl))
  have u10 : InWin (z.add (own X 0 1)).M (org X 0 1) 0 ((3 * X.1 + 1, 3 * X.2 + 0), true) := InWin.seed _ (near_of 0 0 true (by decide) (by rw [o1]; simp)) (by rw [sd]; simp [sides])
  have d10 := go ((3 * X.1 + 1, 3 * X.2 + 0), 1) 1 0 false u10 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have d20 := go ((3 * X.1 + 2, 3 * X.2 + 0), 2) 2 0 false u10 (by simp [sides]; try ring) (by simp; try omega) (by simp [sides]) (by decide)
  have u00 := go ((3 * X.1 + 1, 3 * X.2 + 0), 2) 0 0 true d10 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have u20 := go ((3 * X.1 + 2, 3 * X.2 + 0), 1) 2 0 true d20 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have u01 := go ((3 * X.1 + 0, 3 * X.2 + 1), 0) 0 1 true d10 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have u11 := go ((3 * X.1 + 1, 3 * X.2 + 1), 0) 1 1 true d20 (by simp [sides]; try ring) (by simp; try omega) (by simp [sides]) (by decide)
  have d11 := go ((3 * X.1 + 1, 3 * X.2 + 1), 2) 1 1 false u01 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have u02 := go ((3 * X.1 + 0, 3 * X.2 + 2), 0) 0 2 true d11 (by simp [sides]; try ring) (by simp; try omega) (by simp [sides]) (by decide)
  have e21 : InWin (z.add (own X 0 1)).M (org X 0 1) 0 ((3 * X.1 + 2, 3 * X.2 + -1), false) := InWin.seed _ (near_of 1 (-1) false (by decide) (by rw [o1]; exact Prod.ext (Prod.ext (by change 3 * X.1 + 2 = 3 * X.1 + 1 + 1; ring) rfl) rfl)) (by rw [sd]; simp [sides]; try ring)
  have v21 := go ((3 * X.1 + 2, 3 * X.2 + -1), 1) 2 (-1) true e21 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have v11 := go ((3 * X.1 + 2, 3 * X.2 + -1), 2) 1 (-1) true e21 (by simp [sides]) (by simp; try omega) (by simp [sides]; try ring) (by decide)
  have e22 := go ((3 * X.1 + 1, 3 * X.2 + -1), 0) 2 (-2) false v11 (by simp [sides]) (by simp; try omega) (by simp [sides]; try constructor <;> ring) (by decide)
  have e11 := go ((3 * X.1 + 1, 3 * X.2 + -1), 1) 1 (-1) false v11 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have e32 := go ((3 * X.1 + 2, 3 * X.2 + -1), 0) 3 (-2) false v21 (by simp [sides]) (by simp; try omega) (by simp [sides]; try constructor <;> ring) (by decide)
  have e31 := go ((3 * X.1 + 3, 3 * X.2 + -1), 2) 3 (-1) false v21 (by simp [sides]; try ring) (by simp; try omega) (by simp [sides]) (by decide)
  have v22 := go ((3 * X.1 + 2, 3 * X.2 + -2), 1) 2 (-2) true e22 (by simp [sides]) (by simp; try omega) (by simp [sides]) (by decide)
  have e33 := go ((3 * X.1 + 2, 3 * X.2 + -2), 0) 3 (-3) false v22 (by simp [sides]) (by simp; try omega) (by simp [sides]; try constructor <;> ring) (by decide)
  refine ⟨fun i j i0 j0 ij => ⟨?_, fun i1 => ?_⟩, fun i j j1 ji => ⟨fun i2 => ?_, fun i3 => ?_⟩⟩
  · have i2 : i ≤ 2 := by omega
    have j2 : j ≤ 2 := by omega
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (apply W; assumption)
  · have i2 : i ≤ 2 := by omega
    have j2 : j ≤ 1 := by omega
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (apply W; assumption)
  · have j2 : j ≤ 2 := by omega
    have i1 : 1 ≤ i := by omega
    rw [sub_eq_add_neg]
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (apply W; assumption)
  · have j3 : j ≤ 3 := by omega
    have i1 : 1 ≤ i := by omega
    rw [sub_eq_add_neg]
    interval_cases i <;> interval_cases j <;> first | (exfalso; omega) | (apply W; assumption)

/-- **the horizontal side of the coarse triangle of a lost triangle is not open**; the numbers say where the lost triangle lies -/
theorem lost_row {z : Cell} (co : z.Coarse) {T : Tri} (hT : T ∈ z.U) : ∃ X : ℤ × ℤ, ¬ z.Open X 0 ∧
    ((3 * X.2 ≤ T.1.2 ∧ 3 * X.1 ≤ T.1.1 ∧ T.1.1 + T.1.2 ≤ 3 * X.1 + 3 * X.2 + 2 ∧ (T.2 = false → 3 * X.1 + 1 ≤ T.1.1)) ∨
      (T.1.2 ≤ 3 * X.2 - 1 ∧ 3 * X.1 + 3 * X.2 ≤ T.1.1 + T.1.2 ∧ T.1.1 ≤ 3 * X.1 + 3 ∧ (T.2 = true → T.1.1 ≤ 3 * X.1 + 2))) := by
  obtain ⟨⟨a, b⟩, β⟩ := T
  have upc : ∀ X : ℤ × ℤ, ∀ i j : ℤ, 3 * X.1 + i = a → 3 * X.2 + j = b → 0 ≤ i → 0 ≤ j → i + j ≤ 2 → (β = false → 1 ≤ i) → ¬ z.Open X 0 := fun X i j e1 e2 i0 j0 ij k op => by
    have q := (tri_seen co op).1 i j i0 j0 ij
    rw [e1, e2] at q
    cases β
    · exact q.2 (k rfl) hT
    · exact q.1 hT
  have dnc : ∀ X : ℤ × ℤ, ∀ i j : ℤ, 3 * X.1 + i = a → 3 * X.2 - j = b → 1 ≤ j → j ≤ i → i ≤ 3 → (β = true → i ≤ 2) → ¬ z.Open X 0 := fun X i j e1 e2 j1 ji i3 k op => by
    have q := (tri_seen co op).2 i j j1 ji
    rw [e1, e2] at q
    cases β
    · exact q.2 i3 hT
    · exact q.1 (k rfl) hT
  dsimp only
  cases β
  · by_cases h : 1 ≤ a % 3 ∧ a % 3 + b % 3 ≤ 2
    · exact ⟨(a / 3, b / 3), upc _ (a % 3) (b % 3) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) (by omega) (fun _ => h.1), Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega⟩⟩
    · by_cases a0 : a % 3 = 0
      · exact ⟨(a / 3 - 1, b / 3 + 1), dnc _ 3 (3 - b % 3) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) (by omega) (fun q => absurd q (by decide)), Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun q => absurd q (by decide)⟩⟩
      · exact ⟨(a / 3, b / 3 + 1), dnc _ (a % 3) (3 - b % 3) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) (by omega) (fun q => absurd q (by decide)), Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun q => absurd q (by decide)⟩⟩
  · by_cases h : a % 3 + b % 3 ≤ 2
    · exact ⟨(a / 3, b / 3), upc _ (a % 3) (b % 3) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) (by omega) (fun q => absurd q (by decide)), Or.inl ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun q => absurd q (by decide)⟩⟩
    · exact ⟨(a / 3, b / 3 + 1), dnc _ (a % 3) (3 - b % 3) (by dsimp only; omega) (by dsimp only; omega) (by omega) (by omega) (by omega) (fun _ => by omega), Or.inr ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun _ => by dsimp only; omega⟩⟩

theorem nearK0_of {x : ℕ → ℤ} {v : ℤ × ℤ} {b : ℕ} (e : v.2 = -(b : ℤ)) (h : v.1 ≤ x b) : v ∈ NearK0 x := by
  refine ⟨by omega, ?_⟩
  rcases h.lt_or_eq with l | l
  · exact Or.inl fun j ej => by obtain rfl : j = b := by omega
                                exact l
  · exact Or.inr ⟨b, Prod.ext l e⟩

theorem nearK0_le {x : ℕ → ℤ} {v : ℤ × ℤ} (h : v ∈ NearK0 x) {b : ℕ} (e : v.2 = -(b : ℤ)) : v.1 ≤ x b := by
  rcases h.2 with l | ⟨b', e'⟩
  · exact (l b e).le
  · have e2 : v.2 = -(b' : ℤ) := congrArg Prod.snd e'
    obtain rfl : b' = b := by omega
    exact (congrArg Prod.fst e').le

theorem kf_col (x : ℕ → ℤ) (j : ℕ) {r : ℕ} (hr : r ≤ 3) : kf x (3 * j + r) = 3 * x j + (r : ℤ) * (x (j + 1) - x j) := col_at x j hr

/-- the points of a start state: strictly right of `K'` and below the row of `A = (x_a, -a)` -/
def startL (x : ℕ → ℤ) (a : ℕ) : Set (ℤ × ℤ) := {y | PtRight x y ∧ y.2 ≤ -3 * (a : ℤ) - 1}

/-- **a lost triangle of a clean start state has a corner in `startL`, or it is far away** -/
theorem clean_lost {x : ℕ → ℤ} {w : ℤ} (k : KLine x w) {n : ℝ} {R : ℤ} (hR : n + 2 ≤ (R : ℝ)) {N a : ℕ} {u : Cell} (co : u.Coarse) (Fl : Beneath (ball R) (kSteps x N) (-(a : ℤ)) u) (q : Quiet (quietN R x 0) (kSteps x N) u) {T : Tri} (hT : T ∈ u.U) :
    ∃ y ∈ corners T, y ∈ startL x a ∨ ∃ j, 3 * n < av j y := by
  by_contra hh
  have far : ∀ y ∈ corners T, ∀ j, av j y ≤ 3 * n := fun y hy j => by by_contra c; exact hh ⟨y, hy, Or.inr ⟨j, not_le.1 c⟩⟩
  have nr : ∀ y ∈ corners T, ¬ (PtRight x y ∧ y.2 ≤ -3 * (a : ℤ) - 1) := fun y hy c => hh ⟨y, hy, Or.inl c⟩
  obtain ⟨X, nop, pos⟩ := lost_row co hT
  obtain ⟨⟨p, r⟩, β⟩ := T
  have C : ∀ j, advance j ((p, r) : ℤ × ℤ) ≤ 3 * (R - 2) := fun j => by
    have f := far _ (Or.inl rfl) j
    unfold av at f
    have g : ((advance j ((p, r) : ℤ × ℤ) : ℤ) : ℝ) ≤ ((3 * (R - 2) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast g
  have c0 := C 0; have c1 := C 1; have c2 := C 2; have c3 := C 3; have c4 := C 4; have c5 := C 5
  simp only [advance, adv] at c0 c1 c2 c3 c4 c5
  norm_num at c0 c1 c2 c3 c4 c5
  dsimp only at pos nr
  have b1 : X ∈ ball R := by change hexa R X; unfold hexa; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases pos with ⟨s1, s2, s3, -⟩ | ⟨s1, s2, s3, -⟩ <;> omega
  have b2 : X + U 0 ∈ ball R := by
    change hexa R (X + U 0); unfold hexa
    have e1 : (X + U 0).1 = X.1 + 1 := rfl
    have e2 : (X + U 0).2 = X.2 := by change X.2 + 0 = X.2; ring
    rw [e1, e2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rcases pos with ⟨s1, s2, s3, -⟩ | ⟨s1, s2, s3, -⟩ <;> omega
  have nk : ¬ OnK (kSteps x N) X 0 := fun o => kSteps_dir _ (o (Win.stp (org X 0 0) 0) (fine_iff.2 ⟨0, by norm_num, rfl⟩)) rfl
  have low : X.2 < -(a : ℤ) := by
    rcases Fl.opn X 0 (by norm_num) b1 b2 nk nop with h | h
    · exact h
    · have e2 : (X + U 0).2 = X.2 := by change X.2 + 0 = X.2; ring
      rwa [e2] at h
  obtain ⟨b, hb⟩ : ∃ b : ℕ, X.2 = -(b : ℤ) := ⟨(-X.2).toNat, by omega⟩
  have rt : x b ≤ X.1 := by
    by_contra c
    exact nop (q X 0 (by norm_num) ⟨b1, nearK0_of hb (by omega), Or.inl (by norm_num)⟩ ⟨b2, nearK0_of (b := b) (by change X.2 + 0 = _; omega) (by change X.1 + 1 ≤ _; omega), Or.inl (by norm_num)⟩ nk).2
  have st := k.step b
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  have st' := k.step b'
  -- the column of `K'` in the rows around
  have up : ∀ m t : ℕ, t ≤ 3 → m = 3 * b' + t → kf x m ≤ 3 * x (b' + 1) := fun m t t3 e => by
    rw [e, kf_col x b' t3]
    rcases st' with h | h <;> rw [h] <;> interval_cases t <;> push_cast <;> omega
  have dn : ∀ m t : ℕ, t ≤ 3 → m = 3 * (b' + 1) + t → kf x m ≤ 3 * x (b' + 1) + t := fun m t t3 e => by
    rw [e, kf_col x (b' + 1) t3]
    rcases st with h | h <;> rw [h] <;> interval_cases t <;> push_cast <;> omega
  push_cast at hb
  rcases pos with ⟨s1, s2, s3, s4⟩ | ⟨s1, s2, s3, s4⟩
  · cases β
    · have s4 := s4 rfl
      refine nr (p, r + 1) (Or.inr (Or.inl rfl)) ⟨fun m hm => ?_, by dsimp only; omega⟩
      dsimp only at hm ⊢
      have := up m (m - 3 * b') (by omega) (by omega); omega
    · refine nr (p + 1, r) (Or.inr (Or.inr rfl)) ⟨fun m hm => ?_, by dsimp only; omega⟩
      dsimp only at hm ⊢
      have := up m (m - 3 * b') (by omega) (by omega); omega
  · cases β
    · refine nr (p, r + 1) (Or.inr (Or.inl rfl)) ⟨fun m hm => ?_, by dsimp only; omega⟩
      dsimp only at hm ⊢
      have := dn m (m - 3 * (b' + 1)) (by omega) (by omega); push_cast [Nat.cast_sub (show 3 * (b' + 1) ≤ m by omega)] at this; omega
    · have s4 := s4 rfl
      refine nr (p + 1, r) (Or.inr (Or.inr rfl)) ⟨fun m hm => ?_, by dsimp only; omega⟩
      dsimp only at hm ⊢
      have := dn m (m - 3 * (b' + 1)) (by omega) (by omega); push_cast [Nat.cast_sub (show 3 * (b' + 1) ≤ m by omega)] at this; omega

end KagomeFront

#print axioms KagomeFront.clean_lost
