/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.TipOff

/-! # The new base paths of step (b) do not meet the ends of older lines

`T = fin k` is the end of the older line at the corner number `k + 1`.  Walk from `T` back along the chain to its first node `p a` and then away on a ray (`Walk.backRay`): `back_from_ray` for this path says that
`D k + δ ≤ g - 3` if `T` lies on the ray from `p a` in the direction `g + 1` (`back_to_start`).  0 to 1: `T` could only be the last node of the new base path, `g = 4`, `D k ≤ -2`.  3 to 4: `T` would lie on `h`,
`g = 0`, `δ = -3`, `D k ≤ 0`.  Both are excluded by the directions of the chain. -/

namespace KagomeFront

namespace Walk

variable {n : ℕ} (w : Walk n)

def brP (a k : ℕ) (g : ℤ) (i : ℕ) : ℤ × ℤ := if i = 0 then w.fin k else if i < k + 2 - a then w.p (k + 2 - i) else w.p a + ku (i - (k + 2 - a)) g

def brD (a k : ℕ) (g δ : ℤ) (i : ℕ) : ℤ := if i = 0 then w.D k + δ else if i < k + 2 - a then w.D (k + 1 - i) + δ else g

variable {w} {a k : ℕ} {g δ : ℤ}

theorem brP_zero : w.brP a k g 0 = w.fin k := if_pos rfl

theorem brD_zero : w.brD a k g δ 0 = w.D k + δ := if_pos rfl

theorem brP_mid (ak : a ≤ k) {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ k + 2 - a) : w.brP a k g i = w.p (k + 2 - i) := by
  unfold brP
  rw [if_neg (by omega)]
  rcases Nat.lt_or_ge i (k + 2 - a) with h | h
  · rw [if_pos h]
  · rw [if_neg (by omega), show i - (k + 2 - a) = 0 by omega, ku_zero, show k + 2 - i = a by omega]

theorem brP_ray (ak : a ≤ k) (s : ℕ) : w.brP a k g (k + 2 - a + s) = w.p a + ku s g := by
  unfold brP
  rw [if_neg (by omega), if_neg (by omega), show k + 2 - a + s - (k + 2 - a) = s by omega]

theorem brD_mid {i : ℕ} (h1 : 1 ≤ i) (h2 : i < k + 2 - a) : w.brD a k g δ i = w.D (k + 1 - i) + δ := by
  unfold brD; rw [if_neg (by omega), if_pos h2]

theorem brD_ray (ak : a ≤ k) (s : ℕ) : w.brD a k g δ (k + 2 - a + s) = g := by
  unfold brD; rw [if_neg (by omega), if_neg (by omega)]

/-- from the end of the older line back along the chain to `p a`, then `N` edges in the direction `g` -/
def backRay (w : Walk n) (N : ℕ) (ak : a ≤ k) (kn : k + 1 ≤ n) (hδ : δ % 6 = 3) (tg : -2 ≤ g - (w.D a + δ) ∧ g - (w.D a + δ) ≤ 2) (f1 : ∀ i, i ≤ n → w.p i ≠ w.fin k)
    (f2 : ∀ s : ℕ, 1 ≤ s → w.fin k ≠ w.p a + ku s g) (f3 : ∀ j s : ℕ, a < j → j ≤ k + 1 → 1 ≤ s → w.p j ≠ w.p a + ku s g) : Walk (k + 2 - a + N) where
  p := w.brP a k g
  D := w.brD a k g δ
  step i hi := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [brP_zero, brP_mid (i := 0 + 1) ak (by omega) (by omega), brD_zero, show k + 2 - (0 + 1) = k + 1 by omega]
      exact (u_opp (P := w.p (k + 1)) (d := w.D k + δ) (d' := w.D k) (by omega)).symm
    · rcases Nat.lt_or_ge i (k + 2 - a) with q | q
      · rw [brP_mid (i := i + 1) ak (by omega) (by omega), brP_mid ak h q.le, brD_mid h q, show k + 2 - i = k + 1 - i + 1 by omega, w.step (k + 1 - i) (by omega), show k + 2 - (i + 1) = k + 1 - i by omega]
        exact (u_opp (by omega)).symm
      · obtain ⟨s, rfl⟩ : ∃ s, i = k + 2 - a + s := ⟨i - (k + 2 - a), by omega⟩
        rw [show k + 2 - a + s + 1 = k + 2 - a + (s + 1) by omega, brP_ray ak, brP_ray ak, brD_ray ak]
        exact (ku_succ _ _ _).symm
  simple i j hij hj := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [brP_zero]
      rcases Nat.lt_or_ge (k + 2 - a) j with q | q
      · obtain ⟨s, rfl⟩ : ∃ s, j = k + 2 - a + s := ⟨j - (k + 2 - a), by omega⟩
        rw [brP_ray ak]; exact f2 s (by omega)
      · rw [brP_mid ak hij q]; exact (f1 _ (by omega)).symm
    · rcases Nat.lt_or_ge (k + 2 - a) j with q | q
      · obtain ⟨s, rfl⟩ : ∃ s, j = k + 2 - a + s := ⟨j - (k + 2 - a), by omega⟩
        rw [brP_ray ak]
        rcases Nat.lt_or_ge i (k + 2 - a) with q' | q'
        · rw [brP_mid ak h q'.le]; exact f3 _ s (by omega) (by omega) (by omega)
        · obtain ⟨s', rfl⟩ : ∃ s', i = k + 2 - a + s' := ⟨i - (k + 2 - a), by omega⟩
          rw [brP_ray ak]; intro e; have := ku_inj e; omega
      · rw [brP_mid ak h (by omega), brP_mid ak (by omega) q]; exact (w.simple _ _ (by omega) (by omega)).symm
  turn i hi := by
    rcases Nat.eq_zero_or_pos i with rfl | h
    · rw [brD_zero, brD_mid (i := 0 + 1) (by omega) (by omega), show k + 1 - (0 + 1) = k by omega]; constructor <;> omega
    · rcases Nat.lt_or_ge i (k + 2 - a) with q | q
      · rw [brD_mid h q]
        rcases Nat.lt_or_ge (i + 1) (k + 2 - a) with q' | q'
        · rw [brD_mid (by omega) q']
          have t := w.turn (k - i) (by omega)
          rw [show k - i + 1 = k + 1 - i by omega] at t
          rw [show k + 1 - (i + 1) = k - i by omega]
          omega
        · rw [show i + 1 = k + 2 - a + 0 by omega, brD_ray ak, show k + 1 - i = a by omega]; exact tg
      · obtain ⟨s, rfl⟩ : ∃ s, i = k + 2 - a + s := ⟨i - (k + 2 - a), by omega⟩
        rw [show k + 2 - a + s + 1 = k + 2 - a + (s + 1) by omega, brD_ray ak, brD_ray ak]; omega

/-- **The end of an older line on the ray `p a + t u (g + 1)`.** -/
theorem back_to_start (w : Walk n) {t N : ℕ} (N1 : 1 ≤ N) (ak : a ≤ k) (kn : k + 1 ≤ n) (hδ : δ % 6 = 3) (t1 : g - 1 ≤ w.D a + δ) (t2 : w.D a + δ ≤ g + 1) (f1 : ∀ i, i ≤ n → w.p i ≠ w.fin k)
    (f2 : ∀ s : ℕ, 1 ≤ s → w.fin k ≠ w.p a + ku s g) (f3 : ∀ j s : ℕ, a < j → j ≤ k + 1 → 1 ≤ s → w.p j ≠ w.p a + ku s g) (hN : ∀ j, a ≤ j → j ≤ k + 1 → advance g (w.p j) < advance g (w.p a) + N) (ht : 1 ≤ t)
    (e : w.fin k = w.p a + ku t (g + 1)) (f4 : ∀ j t' : ℕ, a < j → j ≤ k + 1 → 1 ≤ t' → t' < t → w.p j ≠ w.p a + ku t' (g + 1)) : w.D k + δ ≤ g - 3 := by
  have ea : k + 2 - (k + 2 - a) = a := by omega
  have B : (w.backRay N ak kn hδ (by omega) f1 f2 f3).D 0 ≤ g - 3 := by
    refine back_from_ray (g := g) (c := k + 2 - a) (t := t) (fun i hi => ?_) (by omega) (by omega) (fun j j1 j2 => ?_) ?_ ?_ ht ?_ (fun j j1 j2 t' t1 t2 => ?_)
    · change advance g (w.brP a k g i) < advance g (w.brP a k g (k + 2 - a + N))
      rw [brP_ray ak, (adv_ku_self g (w.p a) N).1]
      rcases Nat.eq_zero_or_pos i with rfl | h
      · rw [brP_zero, e, advance_side]; omega
      · rcases Nat.lt_or_ge (k + 2 - a) i with q | q
        · obtain ⟨s, rfl⟩ : ∃ s, i = k + 2 - a + s := ⟨i - (k + 2 - a), by omega⟩
          rw [brP_ray ak, (adv_ku_self g (w.p a) s).1]; omega
        · rw [brP_mid ak h q]; exact hN _ (by omega) (by omega)
    · change w.brD a k g δ j = g
      obtain ⟨s, rfl⟩ : ∃ s, j = k + 2 - a + s := ⟨j - (k + 2 - a), by omega⟩
      exact brD_ray ak s
    · change g - 1 ≤ w.brD a k g δ (k + 2 - a - 1)
      rw [brD_mid (by omega) (by omega), show k + 1 - (k + 2 - a - 1) = a by omega]; exact t1
    · change w.brD a k g δ (k + 2 - a - 1) ≤ g + 1
      rw [brD_mid (by omega) (by omega), show k + 1 - (k + 2 - a - 1) = a by omega]; exact t2
    · change w.brP a k g 0 = w.brP a k g (k + 2 - a) + ku t (g + 1)
      rw [brP_zero, brP_mid ak (by omega) le_rfl, ea]; exact e
    · change w.brP a k g j ≠ w.brP a k g (k + 2 - a) + ku t' (g + 1)
      rw [brP_mid ak j1 j2.le, brP_mid ak (by omega) le_rfl, ea]; exact f4 _ t' (by omega) (by omega) t1 t2
  have D0 : (w.backRay N ak kn hδ (by omega) f1 f2 f3).D 0 = w.D k + δ := brD_zero (w := w) (a := a) (k := k) (g := g) (δ := δ)
  rwa [D0] at B

end Walk

/-- **3 to 4:** the new base path along `h` does not meet an end of an older line behind the last crossing `a'`. -/
theorem under_tips3 (B : Board) (g3 : B.g = 3) {a' : ℕ} (a2 : a' < B.o) (x0 : (B.Γ.p a').1 = 0) (left : ∀ i, a' < i → i ≤ B.n → (B.Γ.p i).1 < 0) (up : ∀ i, a' ≤ i → i < B.o → 2 ≤ B.Γ.D i)
    (da : B.Γ.D a' ≤ 3) {A i k : ℕ} (hi : i < A) (k1 : a' ≤ k) (k2 : k + 1 < B.n) (free : ∀ i, i ≤ B.n → B.Γ.p i ≠ B.Γ.fin k) : (downPath (B.Γ.p a').2 A).p i ≠ B.Γ.fin k := by
  intro e
  have e' : (((0 : ℤ), (B.Γ.p a').2 + A - i) : ℤ × ℤ) = B.Γ.fin k := e
  have ex : (0 : ℤ) = (B.Γ.fin k).1 := congrArg Prod.fst e'
  have ey : (B.Γ.p a').2 + A - i = (B.Γ.fin k).2 := congrArg Prod.snd e'
  have dk : 2 ≤ B.Γ.D k := by
    rcases Nat.lt_or_ge k B.o with q | q
    · exact up k k1 q
    · have := B.plan_ge (B.n - k - 1) k (by omega) q; omega
  have ray0 : ∀ s : ℕ, (B.Γ.p a' + ku s 0).1 = s := fun s => by
    have := (adv_ku_self 0 (B.Γ.p a') s).1
    rw [(adv_xy _).1, (adv_xy _).1, x0] at this; omega
  have ray1 : ∀ s : ℕ, (B.Γ.p a' + ku s (0 + 1)).1 = 0 ∧ (B.Γ.p a' + ku s (0 + 1)).2 = (B.Γ.p a').2 + s := fun s => by
    obtain ⟨q1, q2⟩ := adv_ku_self (0 + 1) (B.Γ.p a') s
    rw [show (0 : ℤ) + 1 = 1 by norm_num] at q1 q2 ⊢
    rw [show (1 : ℤ) + 2 = 3 by norm_num, (adv_xy _).2.2.2.1, (adv_xy _).2.2.2.1, x0] at q2
    rw [(adv_xy _).2.1, (adv_xy _).2.1, x0] at q1
    omega
  have := B.Γ.back_to_start (a := a') (k := k) (g := 0) (δ := -3) (t := A - i) (N := 1) le_rfl k1 k2.le (by decide) (by have := up a' le_rfl a2; omega) (by omega) free
    (fun s hs h => by have h1 := congrArg Prod.fst h; rw [ray0 s, ← ex] at h1; omega)
    (fun j s j1 j2 hs h => by have h1 := congrArg Prod.fst h; have h2 := left j j1 (by omega); rw [ray0 s] at h1; omega)
    (fun j j1 j2 => by
      rw [(adv_xy _).1, (adv_xy _).1, x0]
      rcases Nat.eq_or_lt_of_le j1 with q | q
      · rw [← q, x0]; norm_num
      · have := left j q (by omega); push_cast; omega)
    (by omega) (by
      obtain ⟨r1, r2⟩ := ray1 (A - i)
      apply Prod.ext
      · rw [r1, ← ex]
      · rw [r2, ← ey]; omega)
    (fun j t' j1 j2 _ _ h => by have h1 := congrArg Prod.fst h; have h2 := left j j1 (by omega); rw [(ray1 t').1] at h1; omega)
  omega

/-- **0 to 1:** the new base path from below does not meet an end of an older line. -/
theorem under_tips0 (B : Board) (g0 : B.g = 0) (str : ∀ i, i < B.a → B.Γ.D i = 0) (up : ∀ i, B.a ≤ i → i < B.o → 0 ≤ B.Γ.D i) {r q : ℕ} (hq : 1 ≤ q) {i k : ℕ} (hi : i < r + q) (k1 : B.a ≤ k)
    (k2 : k + 1 < B.n) (free : ∀ i, i ≤ B.n → B.Γ.p i ≠ B.Γ.fin k) : (upPath (B.Γ.p B.a) r q).p i ≠ B.Γ.fin k := by
  intro e
  have a1 := B.a_pos; have al := B.a_le; have on := B.o_lt
  have dn : ∀ j, B.a ≤ j → j < B.n → 0 ≤ B.Γ.D j := fun j j1 j2 => by
    rcases Nat.lt_or_ge j B.o with q | q
    · exact up j j1 q
    · have := B.plan_ge (B.n - j - 1) j (by omega) q; omega
  have Up := B.Γ.upper (d := 0) a1 str (fun i hi => by have := B.base i hi; rwa [g0] at this) dn
  have Uy : ∀ j, B.a ≤ j → j ≤ B.n → (B.Γ.p B.a).2 ≤ (B.Γ.p j).2 := fun j j1 j2 => by
    have := Up j j1 j2
    rw [show (0 : ℤ) + 2 = 2 by norm_num, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at this
    exact this
  have e' : (((B.Γ.p B.a).1 + (if i ≤ r then (q : ℤ) else (r : ℤ) + q - i), (B.Γ.p B.a).2 - ((r : ℤ) + q) + i) : ℤ × ℤ) = B.Γ.fin k := e
  have ex : (B.Γ.p B.a).1 + (if i ≤ r then (q : ℤ) else (r : ℤ) + q - i) = (B.Γ.fin k).1 := congrArg Prod.fst e'
  have ey : (B.Γ.p B.a).2 - ((r : ℤ) + q) + i = (B.Γ.fin k).2 := congrArg Prod.snd e'
  have q1 : advance 2 (B.Γ.fin k) = advance 2 (B.Γ.p (k + 1)) + adv 2 (ux (B.Γ.D k)) (uy (B.Γ.D k)) := advance_add _ _ _
  have q2 := adv_ge 2 (B.Γ.D k)
  have q3 := Uy (k + 1) (by omega) k2.le
  rw [(adv_xy _).2.2.1, (adv_xy _).2.2.1] at q1
  have x1 : (B.Γ.fin k).1 = (B.Γ.p B.a).1 + 1 := by rw [← ex]; split_ifs <;> omega
  have y1 : (B.Γ.fin k).2 = (B.Γ.p B.a).2 - 1 := by omega
  have u5 : u (4 + 1) = ((1 : ℤ), (-1 : ℤ)) := by decide
  have k5 : B.Γ.p B.a + ku 1 (4 + 1) = B.Γ.p B.a + u (4 + 1) := by
    have := ku_succ 0 (4 + 1) (B.Γ.p B.a); rw [ku_zero] at this; exact this.symm
  have tn := B.Γ.turn (B.a - 1) (by omega)
  rw [show B.a - 1 + 1 = B.a by omega, str (B.a - 1) (by omega)] at tn
  have da := dn B.a le_rfl (by omega)
  have down : ∀ s : ℕ, (B.Γ.p B.a + ku s 4).2 = (B.Γ.p B.a).2 - s ∧ (B.Γ.p B.a + ku s 4).1 = (B.Γ.p B.a).1 := fun s => by
    have h1 := (adv_ku_self 4 (B.Γ.p B.a) s).1
    have h2 := advance_ku 2 4 s (B.Γ.p B.a)
    rw [show adv 2 (ux 4) (uy 4) = -1 by decide, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at h2
    rw [(adv_xy _).2.2.2.2.1, (adv_xy _).2.2.2.2.1] at h1
    constructor <;> omega
  have := B.Γ.back_to_start (a := B.a) (k := k) (g := 4) (δ := 3) (t := 1) (N := B.n + 1) (by omega) k1 k2.le (by decide) (by omega) (by omega) free
    (fun s hs h => by have h1 := congrArg Prod.fst h; have h2 := congrArg Prod.snd h; rw [(down s).2, x1] at h1; omega)
    (fun j s j1 j2 hs h => by have h1 := congrArg Prod.snd h; have h2 := Uy j j1.le (by omega); rw [(down s).1] at h1; omega)
    (fun j j1 j2 => by
      have l := (B.Γ.lip 4 B.a (j - B.a) (by omega)).2
      rw [show B.a + (j - B.a) = j by omega] at l
      push_cast
      omega)
    le_rfl (by
      rw [k5, u5]
      apply Prod.ext
      · exact x1
      · show (B.Γ.fin k).2 = (B.Γ.p B.a).2 + (-1)
        omega)
    (fun _ t' _ _ h1 h2 => absurd h2 (by omega))
  have := dn k k1 (by omega)
  omega

end KagomeFront
