/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.ReduceTurn
import KagomeFront.Contact

/-! # A path with right corners only that ends on its target line winds outwards (Lemmas P and O of the repaired Lemma 8.2)

`Tail`: from the node `s` on the walk has right corners only; its last direction is `g` and it ends on the target line.
`Tail.ahead_free` (Lemma P): the half-line that prolongs an edge of the tail meets no earlier node of the tail.
`Tail.outward` (Lemma O, for all pairs of rays): every earlier node of the tail lies strictly to the right of the line of a later ray.
`Tail.ray`: which points a ray covers. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic

theorem adv_k (c : ℤ) : advance c (u c) = 1 ∧ advance (c + 1) (u c) = 1 ∧ advance (c + 2) (u c) = 0 ∧ advance (c + 3) (u c) = -1 := by
  have e1 : (c + 1) % 6 = (c % 6 + 1) % 6 := by omega
  have e2 : (c + 2) % 6 = (c % 6 + 2) % 6 := by omega
  have e3 : (c + 3) % 6 = (c % 6 + 3) % 6 := by omega
  unfold advance u adv
  dsimp only
  rw [e1, e2, e3]
  rcases u_cases c with ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ <;> rw [h, hx, hy] <;> norm_num

theorem adv_unit (d : ℤ) : advance d (u d) = 1 ∧ advance (d + 2) (u d) = 0 ∧ advance (d + 1) (u d) = 1 ∧ advance d (u (d - 1)) = 1 ∧ advance (d + 2) (u (d - 1)) = -1 := by
  have h := adv_k d
  have k := adv_k (d - 1)
  rw [show d - 1 + 1 = d by ring, show d - 1 + 3 = d + 2 by ring] at k
  exact ⟨h.1, h.2.2.1, h.2.1, k.2.1, k.2.2.2⟩

theorem adv_unit_le (g d : ℤ) : -1 ≤ advance g (u d) ∧ advance g (u d) ≤ 1 := by
  unfold advance u adv
  dsimp only
  rcases u_cases d with ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ | ⟨h, hx, hy⟩ <;> rw [hx, hy] <;> split_ifs <;> norm_num

theorem advance_mid (d : ℤ) (v : ℤ × ℤ) : advance (d + 1) v = advance d v + advance (d + 2) v := by
  unfold advance adv
  split_ifs <;> omega

theorem advance_opp3 (d : ℤ) (v : ℤ × ℤ) : advance (d + 3) v = -advance d v := by
  unfold advance adv
  split_ifs <;> omega

theorem ku_head (t : ℕ) (e : ℤ) (P : ℤ × ℤ) : P + ku (t + 1) e = P + u e + ku t e := by
  apply Prod.ext
  · change P.1 + ((t + 1 : ℕ) : ℤ) * ux e = P.1 + ux e + (t : ℤ) * ux e
    push_cast; ring
  · change P.2 + ((t + 1 : ℕ) : ℤ) * uy e = P.2 + uy e + (t : ℤ) * uy e
    push_cast; ring

theorem ku_nil (e : ℤ) (P : ℤ × ℤ) : P + ku 0 e = P := by
  apply Prod.ext
  · change P.1 + ((0 : ℕ) : ℤ) * ux e = P.1
    push_cast; ring
  · change P.2 + ((0 : ℕ) : ℤ) * uy e = P.2
    push_cast; ring

theorem adv_ku (g e : ℤ) (P : ℤ × ℤ) : ∀ t : ℕ, advance g (P + ku t e) = advance g P + t * advance g (u e)
  | 0 => by rw [ku_nil]; simp
  | t + 1 => by rw [← ku_succ, advance_add, adv_ku g e P t]; push_cast; ring

/-- along its own direction -/
theorem adv_ku_self (e : ℤ) (P : ℤ × ℤ) (t : ℕ) : advance e (P + ku t e) = advance e P + t ∧ advance (e + 2) (P + ku t e) = advance (e + 2) P := by
  have h := adv_unit e
  rw [adv_ku, adv_ku, h.1, h.2.1]; constructor <;> ring

/-- along the next direction to the right -/
theorem adv_ku_next (e : ℤ) (P : ℤ × ℤ) (t : ℕ) : advance e (P + ku t (e - 1)) = advance e P + t ∧ advance (e + 2) (P + ku t (e - 1)) = advance (e + 2) P - t := by
  have h := adv_unit e
  rw [adv_ku, adv_ku, h.2.2.2.1, h.2.2.2.2]; constructor <;> ring

theorem on_line_ku {d : ℤ} {P X : ℤ × ℤ} (h1 : advance (d + 2) X = advance (d + 2) P) (h2 : advance d P ≤ advance d X) :
    ∃ t : ℕ, X = P + ku t d ∧ (t : ℤ) = advance d X - advance d P := by
  refine ⟨(advance d X - advance d P).toNat, point_eq (e := d) ?_ ?_, by omega⟩
  · rw [(adv_ku_self d P _).1]; omega
  · rw [(adv_ku_self d P _).2]; exact h1

/-- the class of a chord in the frame of the direction `d` -/
theorem dc_frame {P Q : ℤ × ℤ} (h : P ≠ Q) (d : ℤ) : ∃ a b : ℤ, a = advance d Q - advance d P ∧ b = advance (d + 2) Q - advance (d + 2) P ∧
    ¬(a = 0 ∧ b = 0) ∧ (dc P Q - 2 * d - cls a b) % 12 = 0 := by
  have h1 : ¬(advance d Q - advance d P = 0 ∧ advance (d + 2) Q - advance (d + 2) P = 0) := fun c =>
    h (point_eq (e := d) (by omega) (by omega))
  refine ⟨_, _, rfl, rfl, h1, ?_⟩
  have e1 : advance d Q - advance d P = adv d (Q.1 - P.1) (Q.2 - P.2) := (adv_sub _ _ _ _ _).symm
  have e2 : advance (d + 2) Q - advance (d + 2) P = adv (d + 2) (Q.1 - P.1) (Q.2 - P.2) := (adv_sub _ _ _ _ _).symm
  have h0 : ¬(Q.1 - P.1 = 0 ∧ Q.2 - P.2 = 0) := fun c => h (Prod.ext (by omega) (by omega))
  rw [e1, e2] at h1 ⊢
  unfold dc
  generalize Q.1 - P.1 = x at *
  generalize Q.2 - P.2 = y at *
  clear e1 e2
  unfold adv at h1 ⊢
  split_ifs at h1 ⊢ <;> first
    | (exfalso; omega)
    | (rcases cls_cases x y h0 with k | k | k | k | k | k | k | k | k | k | k | k <;>
        rcases cls_cases _ _ h1 with r | r | r | r | r | r | r | r | r | r | r | r <;> omega)

/-- the same, coarse: left of the line, on it, right of it -/
theorem dc_side {P Q : ℤ × ℤ} (h : P ≠ Q) (d : ℤ) : ∃ ρ : ℤ, (dc P Q - 2 * d - ρ) % 12 = 0 ∧
    ((advance (d + 2) P < advance (d + 2) Q ∧ 1 ≤ ρ ∧ ρ ≤ 5) ∨ (advance (d + 2) Q = advance (d + 2) P ∧ advance d P < advance d Q ∧ ρ = 0) ∨
      (advance (d + 2) Q = advance (d + 2) P ∧ advance d Q < advance d P ∧ ρ = 6) ∨ (advance (d + 2) Q < advance (d + 2) P ∧ 7 ≤ ρ ∧ ρ ≤ 11)) := by
  obtain ⟨a, b, ea, eb, z, c⟩ := dc_frame h d
  refine ⟨cls a b, c, ?_⟩
  rcases cls_cases a b z with k | k | k | k | k | k | k | k | k | k | k | k <;> omega

namespace Walk

variable {n : ℕ} (w : Walk n)

theorem adv1 (g : ℤ) {i : ℕ} (h : i < n) : advance g (w.p (i + 1)) = advance g (w.p i) + advance g (u (w.D i)) := by rw [w.step i h, advance_add]

variable {w}

/-- a chord from a node of a path with right corners is never to the left of the first edge -/
theorem lift_le {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {s : ℕ} (right : ∀ k, s ≤ k → k + 1 < n → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1) {j : ℕ} (hj : j ≤ n) :
    ∀ m i, i + 1 + m = j → s ≤ i → Θ i j ≤ 2 * w.D i
  | 0, i, e, _ => by
    have := L.1 i (by omega)
    rw [show j = i + 1 by omega]; omega
  | m + 1, i, e, hs => by
    have ih := lift_le L right hj m (i + 1) (by omega) (by omega)
    have r := right i hs (by omega)
    have s4 := L.2.2.2 i j (by omega) hj
    have m1 := L.2.1 i j (by omega) hj
    have m2 := L.2.1 (i + 1) j (by omega) hj
    obtain ⟨ρ, c1, d1⟩ := dc_side (w.simple i j (by omega) hj) (w.D i)
    obtain ⟨ρ', c2, d2⟩ := dc_side (w.simple (i + 1) j (by omega) hj) (w.D i)
    have q2 := w.adv1 (w.D i + 2) (i := i) (by omega)
    rw [(adv_unit (w.D i)).2.1] at q2
    rcases d1 with d1 | d1 | d1 | d1 <;> rcases d2 with d2 | d2 | d2 | d2 <;> omega

/-- and never to the right of the last edge -/
theorem lift_ge {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {s : ℕ} (right : ∀ k, s ≤ k → k + 1 < n → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1) {i : ℕ} (hi : s ≤ i) :
    ∀ m, i + m + 1 ≤ n → 2 * w.D (i + m) ≤ Θ i (i + m + 1)
  | 0, h => by have := L.1 i (by omega); simp only [Nat.add_zero]; omega
  | m + 1, h => by
    have ih := lift_ge L right hi m (by omega)
    have r := right (i + m) (by omega) (by omega)
    have h' : i + m + 1 + 1 ≤ n := by omega
    rw [show i + (m + 1) = i + m + 1 by omega]
    have hq : i < i + m + 1 := by omega
    clear h
    rename' h' => h
    generalize i + m = q at *
    have s3 := L.2.2.1 i (q + 1) hq h
    have m1 := L.2.1 i (q + 1) hq (by omega)
    have m2 := L.2.1 i (q + 1 + 1) (by omega) h
    obtain ⟨ρ, c1, d1⟩ := dc_side (w.simple i (q + 1) hq (by omega)) (w.D (q + 1))
    obtain ⟨ρ', c2, d2⟩ := dc_side (w.simple i (q + 1 + 1) (by omega) h) (w.D (q + 1))
    have q2 := w.adv1 (w.D (q + 1) + 2) (i := q + 1) (by omega)
    rw [(adv_unit (w.D (q + 1))).2.1] at q2
    rcases d1 with d1 | d1 | d1 | d1 <;> rcases d2 with d2 | d2 | d2 | d2 <;> omega

/-- the nodes `i, ..., i + c`, prolonged by a straight line -/
theorem exists_prolong (w : Walk n) {i c : ℕ} (M : ℕ) {e : ℤ} (hc : 1 ≤ c) (hn : i + c ≤ n) (tr : -2 ≤ e - w.D (i + c - 1) ∧ e - w.D (i + c - 1) ≤ 2)
    (free : ∀ m, m < c → ∀ t : ℕ, 1 ≤ t → w.p (i + m) ≠ w.p (i + c) + ku t e) :
    ∃ v : Walk (c + M), (∀ m, m ≤ c → v.p m = w.p (i + m)) ∧ (∀ t, v.p (c + t) = w.p (i + c) + ku t e) ∧ (∀ m, m < c → v.D m = w.D (i + m)) ∧ ∀ m, c ≤ m → v.D m = e := by
  refine ⟨{
    p := fun m => if m ≤ c then w.p (i + m) else w.p (i + c) + ku (m - c) e
    D := fun m => if m < c then w.D (i + m) else e
    step := ?_
    simple := ?_
    turn := ?_ }, ?_, ?_, ?_, ?_⟩
  · intro m hm
    try dsimp only
    rcases Nat.lt_trichotomy m c with h | h | h
    · rw [if_pos (show m + 1 ≤ c by omega), if_pos (show m ≤ c by omega), if_pos h]; exact w.step (i + m) (by omega)
    · subst h
      rw [if_neg (show ¬ m + 1 ≤ m by omega), if_pos le_rfl, if_neg (lt_irrefl m), show m + 1 - m = 0 + 1 by omega, ← ku_succ, ku_nil]
    · rw [if_neg (show ¬ m + 1 ≤ c by omega), if_neg (show ¬ m ≤ c by omega), if_neg (show ¬ m < c by omega), show m + 1 - c = m - c + 1 by omega, ← ku_succ]
  · intro a b hab hb
    try dsimp only
    by_cases h1 : b ≤ c
    · rw [if_pos (show a ≤ c by omega), if_pos h1]; exact w.simple _ _ (by omega) (by omega)
    · rw [if_neg h1]
      by_cases h2 : a < c
      · rw [if_pos (show a ≤ c by omega)]; exact free a h2 _ (by omega)
      · intro q
        have e1 : (if a ≤ c then w.p (i + a) else w.p (i + c) + ku (a - c) e) = w.p (i + c) + ku (a - c) e := by
          by_cases h3 : a ≤ c
          · rw [if_pos h3, show a = c by omega, Nat.sub_self, ku_nil]
          · rw [if_neg h3]
        rw [e1] at q
        have q' := congrArg (advance e) q
        rw [(adv_ku_self e _ _).1, (adv_ku_self e _ _).1] at q'
        omega
  · intro m hm
    try dsimp only
    rcases Nat.lt_trichotomy (m + 1) c with h | h | h
    · rw [if_pos h, if_pos (show m < c by omega)]; exact w.turn (i + m) (by omega)
    · rw [if_neg (show ¬ m + 1 < c by omega), if_pos (show m < c by omega), show i + m = i + c - 1 by omega]; exact tr
    · rw [if_neg (show ¬ m + 1 < c by omega), if_neg (show ¬ m < c by omega)]; omega
  · intro m hm
    try dsimp only
    rw [if_pos hm]
  · intro t
    try dsimp only
    by_cases h : t = 0
    · subst h; rw [if_pos (show c + 0 ≤ c by omega), ku_nil]; rfl
    · rw [if_neg (show ¬ c + t ≤ c by omega), show c + t - c = t by omega]
  · intro m hm
    try dsimp only
    rw [if_pos hm]
  · intro m hm
    try dsimp only
    rw [if_neg (by omega)]

/-- from the node `s` on right corners only, up to the target line -/
structure Tail {n : ℕ} (w : Walk n) (g : ℤ) (s : ℕ) : Prop where
  lt : s < n
  low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)
  high : ∀ i, i < n → advance g (w.p i) < advance g (w.p n)
  right : ∀ k, s ≤ k → k + 1 < n → w.D (k + 1) = w.D k ∨ w.D (k + 1) = w.D k - 1
  last : ∀ k, k + 1 = n → w.D k = g

namespace Tail

variable {g : ℤ} {s : ℕ}

theorem anti (T : w.Tail g s) {i : ℕ} (hi : s ≤ i) : ∀ m, i + m < n → w.D (i + m) ≤ w.D i
  | 0, _ => le_rfl
  | m + 1, h => by
    have a := T.anti hi m (by omega)
    have b := T.right (i + m) (by omega) (by omega)
    rw [show i + (m + 1) = i + m + 1 by omega]; omega

theorem mono (T : w.Tail g s) {i j : ℕ} (hi : s ≤ i) (hij : i ≤ j) (hj : j < n) : w.D j ≤ w.D i := by
  have := T.anti hi (j - i) (by omega)
  rwa [show i + (j - i) = j by omega] at this

/-- **Lemma P**: no way back -/
theorem ahead_free (T : w.Tail g s) : ∀ m k, k + 1 + m = n → s ≤ k → ∀ i, s ≤ i → i < k → ∀ t : ℕ, 1 ≤ t → w.p i ≠ w.p k + ku t (w.D k)
  | 0, k, e, _, i, _, hik, t, ht, c => by
    have l := T.last k (by omega)
    have h1 := T.high i (by omega)
    have h2 := w.adv1 g (i := k) (by omega)
    rw [show k + 1 = n by omega, l, (adv_unit g).1] at h2
    rw [c, l, (adv_ku_self g _ t).1] at h1
    omega
  | m + 1, k, e, hs, i, hi, hik, t, ht, c => by
    have IH := T.ahead_free m (k + 1) (by omega) (by omega)
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    rw [ku_head, ← w.step k (by omega)] at c
    have t1 : 1 ≤ t' := by
      rcases Nat.eq_zero_or_pos t' with z | z
      · subst z; rw [ku_nil] at c; exact absurd c (w.simple i (k + 1) (by omega) (by omega))
      · exact z
    rcases T.right k hs (by omega) with r | r
    · exact IH i hi (by omega) t' t1 (by rw [r]; exact c)
    · obtain ⟨c0, hc0⟩ : ∃ c0, i + c0 = k + 1 := ⟨k + 1 - i, by omega⟩
      obtain ⟨v, v1, v2, v3, v4⟩ := w.exists_prolong (i := i) (c := c0) (n + 1) (e := w.D k - 1) (by omega) (by omega)
        (by rw [show i + c0 - 1 = k by omega]; omega) (fun m hm t ht q => by
          rw [hc0] at q; exact IH (i + m) (by omega) (by omega) t ht (by rw [r]; exact q))
      obtain ⟨Θ, L⟩ := v.exists_lift
      have R : ∀ q, 0 ≤ q → q + 1 < c0 + (n + 1) → v.D (q + 1) = v.D q ∨ v.D (q + 1) = v.D q - 1 := by
        intro q _ hq
        rcases Nat.lt_trichotomy (q + 1) c0 with h | h | h
        · rw [v3 _ h, v3 q (by omega)]; exact T.right (i + q) (by omega) (by omega)
        · rw [v4 _ (by omega), v3 q (by omega), show i + q = k by omega]; right; rfl
        · left; rw [v4 _ (by omega), v4 _ (by omega)]
      have g1 : 2 * w.D k ≤ Θ 0 c0 := by
        have := lift_ge L R (le_refl 0) (c0 - 1) (by omega)
        rw [show 0 + (c0 - 1) + 1 = c0 by omega, v3 _ (by omega), show i + (0 + (c0 - 1)) = k by omega] at this
        exact this
      have p0 : v.p 0 = w.p (k + 1) + ku t' (w.D k) := by rw [v1 0 (by omega)]; exact c
      rw [hc0] at v2
      generalize hd : w.D k = d at *
      generalize w.p (k + 1) = P at *
      have a0 := adv_ku_self d P t'
      rw [← p0] at a0
      have cl : ∀ j, j ≤ n + 1 → ∃ ρ : ℤ, 6 ≤ ρ ∧ ρ ≤ 9 ∧ (j = 0 → ρ = 6) ∧ (Θ 0 (c0 + j) - 2 * d - ρ) % 12 = 0 := by
        intro j hj
        obtain ⟨a, b, ea, eb, z, m1⟩ := dc_frame (v.simple 0 (c0 + j) (by omega) (by omega)) d
        have m2 := L.2.1 0 (c0 + j) (by omega) (by omega)
        have a1 := adv_ku_next d P j
        rw [← v2 j] at a1
        refine ⟨cls a b, ?_⟩
        rcases cls_cases a b z with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      have pos : ∀ j, j ≤ n + 1 → 2 * d + 6 ≤ Θ 0 (c0 + j) := by
        intro j
        induction j with
        | zero => intro hj; obtain ⟨ρ, _, _, z, m1⟩ := cl 0 hj; have := z rfl; simp only [Nat.add_zero] at *; omega
        | succ j ih =>
          intro hj
          have ih := ih (by omega)
          obtain ⟨ρ, _, _, _, m1⟩ := cl j (by omega)
          obtain ⟨ρ', _, _, _, m2⟩ := cl (j + 1) hj
          have s3 := L.2.2.1 0 (c0 + j) (by omega) (by omega)
          rw [show c0 + (j + 1) = c0 + j + 1 by omega] at *
          omega
      have far : ∀ m, m < c0 → ∃ ρ : ℤ, 9 ≤ ρ ∧ ρ ≤ 11 ∧ (Θ m (c0 + (n + 1)) - 2 * d - ρ) % 12 = 0 := by
        intro m hm
        obtain ⟨a, b, ea, eb, z, m1⟩ := dc_frame (v.simple m (c0 + (n + 1)) (by omega) (by omega)) d
        have m2 := L.2.1 m (c0 + (n + 1)) (by omega) (by omega)
        have a1 := adv_ku_next d P (n + 1)
        rw [← v2 (n + 1)] at a1
        have l1 := v.lip d m (c0 - m) (by omega)
        have l2 := v.lip (d + 2) m (c0 - m) (by omega)
        have e0 : v.p c0 = P := by have := v2 0; rw [ku_nil] at this; exact this
        rw [show m + (c0 - m) = c0 by omega, e0] at l1 l2
        have b1 : ((c0 - m : ℕ) : ℤ) ≤ n := by omega
        push_cast at a1
        refine ⟨cls a b, ?_⟩
        rcases cls_cases a b z with h | h | h | h | h | h | h | h | h | h | h | h <;> omega
      have dn : ∀ q m, m + q + 1 = c0 → Θ m (c0 + (n + 1)) ≤ 2 * d - 1 := by
        intro q
        induction q with
        | zero =>
          intro m hm
          obtain ⟨ρ, _, _, m1⟩ := far m (by omega)
          have := lift_le L R (j := c0 + (n + 1)) le_rfl (n + 1) m (by omega) (by omega)
          rw [v3 m (by omega), show i + m = k by omega, hd] at this
          omega
        | succ q ih =>
          intro m hm
          obtain ⟨ρ, _, _, m1⟩ := far m (by omega)
          obtain ⟨ρ', _, _, m2⟩ := far (m + 1) (by omega)
          have := ih (m + 1) (by omega)
          have s4 := L.2.2.2 m (c0 + (n + 1)) (by omega) le_rfl
          omega
      have f1 := dn (c0 - 1) 0 (by omega)
      have f2 := pos (n + 1) le_rfl
      omega

theorem lift_low (T : w.Tail g s) {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {i k : ℕ} (hi : s ≤ i) (hik : i < k) (hk : k ≤ n) : 2 * w.D (k - 1) ≤ Θ i k := by
  have := lift_ge L T.right hi (k - 1 - i) (by omega)
  rwa [show i + (k - 1 - i) + 1 = k by omega, show i + (k - 1 - i) = k - 1 by omega] at this

/-- an earlier node is seen from a node of the tail between straight behind and 30 degrees to the right of straight ahead -/
theorem window (T : w.Tail g s) {Θ : ℕ → ℕ → ℤ} (L : IsLift w Θ) {k : ℕ} (hk : k < n) : ∀ m i, i + 1 + m = k → s ≤ i → Θ i k ≤ 2 * w.D k + 5
  | 0, i, e, hs => by
    have a := L.1 i (by omega)
    have b := T.right i hs (by omega)
    rw [show i + 1 = k by omega] at a b; omega
  | m + 1, i, e, hs => by
    have ih := T.window L hk m (i + 1) (by omega) (by omega)
    have l1 := T.lift_low L hs (show i < k by omega) (by omega)
    have l2 := T.right (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at l2
    have s4 := L.2.2.2 i k (by omega) (by omega)
    have m1 := L.2.1 i k (by omega) (by omega)
    have m2 := L.2.1 (i + 1) k (by omega) (by omega)
    obtain ⟨ρ, c1, d1⟩ := dc_side (w.simple i k (by omega) (by omega)) (w.D k)
    obtain ⟨ρ', c2, d2⟩ := dc_side (w.simple (i + 1) k (by omega) (by omega)) (w.D k)
    have q2 := w.adv1 (w.D k + 2) (i := i) (by omega)
    have q3 := adv_unit_le (w.D k + 2) (w.D i)
    rcases d1 with d1 | d1 | d1 | d1
    · omega
    · omega
    · exfalso
      obtain ⟨t, t1, t2⟩ := on_line_ku (d := w.D k) d1.1.symm (by omega)
      exact T.ahead_free (n - 1 - k) k (by omega) (by omega) i hs (by omega) t (by omega) t1
    · rcases d2 with d2 | d2 | d2 | d2 <;> omega

/-- earlier nodes of the tail are never to the left of a later ray -/
theorem right_side (T : w.Tail g s) {i k : ℕ} (hi : s ≤ i) (hik : i ≤ k) (hk : k < n) : advance (w.D k + 2) (w.p i) ≤ advance (w.D k + 2) (w.p k) := by
  rcases Nat.eq_or_lt_of_le hik with e | hik
  · rw [e]
  obtain ⟨Θ, L⟩ := w.exists_lift
  have a := T.window L hk (k - i - 1) i (by omega) hi
  have b := T.lift_low L hi hik (by omega)
  have c := T.right (k - 1) (by omega) (by omega)
  rw [show k - 1 + 1 = k by omega] at c
  have m1 := L.2.1 i k (by omega) (by omega)
  obtain ⟨ρ, c1, d1⟩ := dc_side (w.simple i k (by omega) (by omega)) (w.D k)
  rcases d1 with d1 | d1 | d1 | d1 <;> omega

/-- **Lemma O**, for all rays: the nodes of earlier rays are strictly to the right of the line of a later ray -/
theorem outward (T : w.Tail g s) : ∀ m i k, i + 1 + m = k → s ≤ i → k < n → w.D k < w.D i → advance (w.D k + 2) (w.p i) < advance (w.D k + 2) (w.p k) := by
  intro m
  induction m with
  | zero =>
    intro i k e hi hk hd
    have c := T.right i hi (by omega)
    have q := w.adv1 (w.D k + 2) (i := i) (by omega)
    rw [show i + 1 = k by omega] at c q
    rw [show w.D i = w.D k + 1 by omega, show w.D k + 2 = w.D k + 1 + 1 by ring, (adv_unit (w.D k + 1)).2.2.1] at q
    rw [show w.D k + 2 = w.D k + 1 + 1 by ring]; omega
  | succ m ih =>
    intro i k e hi hk hd
    have c := T.right (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at c
    rcases c with c | c
    · have a := ih i (k - 1) (by omega) hi (by omega) (by omega)
      have q := w.adv1 (w.D k + 2) (i := k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega, ← c, (adv_unit (w.D k)).2.1] at q
      rw [← c] at a; omega
    · obtain ⟨Θ, L⟩ := w.exists_lift
      have a := T.window L hk (m + 1) i e hi
      have b := T.lift_low L hi (show i < k by omega) (by omega)
      have m1 := L.2.1 i k (by omega) (by omega)
      obtain ⟨ρ, c1, d1⟩ := dc_side (w.simple i k (by omega) (by omega)) (w.D k)
      rcases d1 with d1 | d1 | d1 | d1 <;> omega

theorem out (T : w.Tail g s) {i k : ℕ} (hi : s ≤ i) (hik : i < k) (hk : k < n) (hd : w.D k < w.D i) : advance (w.D k + 2) (w.p i) < advance (w.D k + 2) (w.p k) :=
  T.outward (k - i - 1) i k (by omega) hi hk hd

theorem start (T : w.Tail g s) : ∀ m k, s + m = k → k < n → w.D k < w.D s → ∃ f, s < f ∧ f ≤ k ∧ w.D (f - 1) = w.D k + 1 ∧ ∀ j, f ≤ j → j ≤ k → w.D j = w.D k
  | 0, k, e, _, hd => absurd hd (by rw [← e]; simp)
  | m + 1, k, e, hk, hd => by
    have c := T.right (k - 1) (by omega) (by omega)
    rw [show k - 1 + 1 = k by omega] at c
    rcases c with c | c
    · obtain ⟨f, f1, f2, f3, f4⟩ := T.start m (k - 1) (by omega) (by omega) (by omega)
      refine ⟨f, f1, by omega, by omega, fun j h1 h2 => ?_⟩
      rcases Nat.eq_or_lt_of_le h2 with h | h
      · rw [h]
      · rw [f4 j h1 (by omega), c]
    · exact ⟨k, by omega, le_rfl, by omega, fun j h1 h2 => by rw [show j = k by omega]⟩

theorem stop (T : w.Tail g s) : ∀ m k, k + 1 + m = n → s ≤ k → ∃ e, k < e ∧ e ≤ n ∧ (∀ j, k ≤ j → j < e → w.D j = w.D k) ∧ (e = n ∨ e < n ∧ w.D e = w.D k - 1)
  | 0, k, e, _ => ⟨n, by omega, le_rfl, fun j h1 h2 => by rw [show j = k by omega], Or.inl rfl⟩
  | m + 1, k, e, hs => by
    rcases T.right k hs (by omega) with c | c
    · obtain ⟨f, f1, f2, f3, f4⟩ := T.stop m (k + 1) (by omega) (by omega)
      refine ⟨f, by omega, f2, fun j h1 h2 => ?_, by rwa [c] at f4⟩
      rcases Nat.eq_or_lt_of_le h1 with h | h
      · rw [h]
      · rw [f3 j h h2, c]
    · exact ⟨k + 1, by omega, by omega, fun j h1 h2 => by rw [show j = k by omega], Or.inr ⟨by omega, c⟩⟩

/-- **the points of a ray**: it begins to the left of everything before the previous ray, it ends to the left of (on the next line, or on the target line, ahead of) everything before it -/
theorem ray (T : w.Tail g s) {k : ℕ} (hs : s ≤ k) (hk : k < n) (hd : w.D k < w.D s) : ∃ f e, s < f ∧ f ≤ k ∧ k < e ∧ e ≤ n ∧ w.D (f - 1) = w.D k + 1 ∧ (e = n ∧ w.D k = g ∨ e < n ∧ w.D e = w.D k - 1) ∧
    advance (w.D k + 2) (w.p e) = advance (w.D k + 2) (w.p k) ∧
    (∀ i, s ≤ i → i < f → w.D k + 1 < w.D i → advance (w.D k + 3) (w.p i) < advance (w.D k + 3) (w.p f)) ∧
    (∀ i, s ≤ i → i < k → w.D k < w.D i → advance (w.D k + 1) (w.p i) < advance (w.D k + 1) (w.p e)) ∧
    ∀ X, advance (w.D k + 2) X = advance (w.D k + 2) (w.p k) → advance (w.D k + 3) X ≤ advance (w.D k + 3) (w.p f) → advance (w.D k + 1) X ≤ advance (w.D k + 1) (w.p e) →
      ∃ j, f ≤ j ∧ j ≤ e ∧ w.p j = X := by
  obtain ⟨f, f1, f2, f3, f4⟩ := T.start (k - s) k (by omega) hk hd
  obtain ⟨e, e1, e2, e3, e4⟩ := T.stop (n - 1 - k) k (by omega) hs
  have st := w.straight (i := f) (q := e - f) (e := w.D k) (by omega) (fun j hj => by
    by_cases h : f + j ≤ k
    · exact f4 _ (by omega) h
    · exact e3 _ (by omega) (by omega))
  have pk := st (k - f) (by omega)
  have pe := st (e - f) le_rfl
  rw [show f + (k - f) = k by omega] at pk
  rw [show f + (e - f) = e by omega] at pe
  have ak := adv_ku_self (w.D k) (w.p f) (k - f)
  have ae := adv_ku_self (w.D k) (w.p f) (e - f)
  rw [← pk] at ak
  rw [← pe] at ae
  have e4' : e = n ∧ w.D k = g ∨ e < n ∧ w.D e = w.D k - 1 := by
    rcases e4 with h | h
    · exact Or.inl ⟨h, by rw [← e3 (e - 1) (by omega) (by omega)]; exact T.last _ (by omega)⟩
    · exact Or.inr h
  refine ⟨f, e, f1, f2, e1, e2, f3, e4', by rw [ae.2, ak.2], ?_, ?_, ?_⟩
  · intro i hi hif hD
    have hne : i ≠ f - 1 := fun c => by rw [c, f3] at hD; omega
    have a := T.out hi (show i < f - 1 by omega) (by omega) (by rw [f3]; exact hD)
    have q := w.adv1 (w.D (f - 1) + 2) (i := f - 1) (by omega)
    rw [(adv_unit _).2.1, show f - 1 + 1 = f by omega] at q
    rw [f3, show w.D k + 1 + 2 = w.D k + 3 by ring] at a q
    omega
  · intro i hi hik hD
    rcases e4' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have a := T.out hi hik hk hD
      have b : advance g (w.p i) < advance g (w.p e) := by rw [h1]; exact T.high i (by omega)
      rw [advance_mid, advance_mid, ae.2, ← ak.2]
      rw [← h2] at b
      omega
    · have a := T.out hi (show i < e by omega) h1 (by omega)
      rwa [h2, show w.D k - 1 + 2 = w.D k + 1 by ring] at a
  · intro X x1 x2 x3
    rw [advance_opp3, advance_opp3] at x2
    rw [advance_mid, advance_mid] at x3
    obtain ⟨t, t1, t2⟩ := on_line_ku (d := w.D k) (P := w.p f) (X := X) (by omega) (by omega)
    exact ⟨f + t, by omega, by omega, by rw [st t (by omega), t1]⟩

end Tail

end Walk

end KagomeFront
