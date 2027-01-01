/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FitZ

/-! # `BeginR` for THE fitting states: Section 9 (a), the first `lam` coarse edges of a try

`win_rightK`: a window that begins on the right of `K'` stays there, so no step of `K'` is lost (`keep_row`; Lemma 6.1 (v) for the first ray).  `row_wide`: every try of the first ray has a window of Lemma 9.2.  `start_wide`, `first_wide`: states of the law whose boards are as wide as one likes.
**`begin_end`**: `BeginR`.  Hypotheses: constants, `K'` is a `KLine`, the model has the number `f₁ < 1` for the windows of Lemma 9.2, `ps = (1 - f₁)^(3 lam)`, and `first` (= `Keep.first`): the invariant of the lost points holds when a try begins. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-! ## 1. The right side of `K'`, in fine steps -/

section
variable {x : ℕ → ℤ} {w : ℤ}

/-- the first coordinate of `K'` in the fine row `-y` -/
def col (x : ℕ → ℤ) (y : ℕ) : ℤ := 3 * x (y / 3) + ((y % 3 : ℕ) : ℤ) * (x (y / 3 + 1) - x (y / 3))

theorem col_at (x : ℕ → ℤ) (j : ℕ) {r : ℕ} (hr : r ≤ 3) : col x (3 * j + r) = 3 * x j + (r : ℤ) * (x (j + 1) - x j) := by
  unfold col
  rcases hr.lt_or_eq with h | rfl
  · rw [show (3 * j + r) / 3 = j by omega, show (3 * j + r) % 3 = r by omega]
  · rw [show (3 * j + 3) / 3 = j + 1 by omega, show (3 * j + 3) % 3 = 0 by omega]; push_cast; ring

theorem col_step (k : KLine x w) (y : ℕ) : col x (y + 1) = col x y ∨ col x (y + 1) = col x y + 1 := by
  obtain ⟨j, r, r3, rfl⟩ : ∃ j r, r < 3 ∧ y = 3 * j + r := ⟨y / 3, y % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [show 3 * j + r + 1 = 3 * j + (r + 1) by omega, col_at x j (show r + 1 ≤ 3 by omega), col_at x j r3.le]
  rcases k.step j with h | h <;> rw [h]
  · left; ring
  · right; push_cast; ring

theorem k_dir {j d : ℕ} (d6 : d < 6) (h : kn x (j + 1) + U d = kn x j) : (d = 1 ∧ x (j + 1) = x j) ∨ (d = 2 ∧ x (j + 1) = x j + 1) := by
  have h1 : x (j + 1) + (U d).1 = x j := congrArg Prod.fst h
  have h2 : -((j + 1 : ℕ) : ℤ) + (U d).2 = -(j : ℤ) := congrArg Prod.snd h
  push_cast at h2
  interval_cases d <;> simp only [U] at h1 h2 <;> omega

theorem stp_small (p : ℤ × ℤ) {d : ℕ} (h : d < 3) : Win.stp p d = (p, d) := if_pos h

theorem org_kn (j d t : ℕ) : org (kn x (j + 1)) d t = (3 * x (j + 1) + (t : ℤ) * (U d).1, 3 * (-((j + 1 : ℕ) : ℤ)) + (t : ℤ) * (U d).2) := rfl

theorem k_cut (k : KLine x w) {N y : ℕ} (hy : y + 1 ≤ 3 * N) : (col x (y + 1) = col x y → ((col x y, -((y : ℤ) + 1)), 1) ∈ kSteps x N) ∧ (col x (y + 1) = col x y + 1 → ((col x y + 1, -((y : ℤ) + 1)), 2) ∈ kSteps x N) := by
  obtain ⟨j, r, r3, rfl⟩ : ∃ j r, r < 3 ∧ y = 3 * j + r := ⟨y / 3, y % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  rw [show 3 * j + r + 1 = 3 * j + (r + 1) by omega, col_at x j (show r + 1 ≤ 3 by omega), col_at x j r3.le]
  have mem : ∀ d, d < 6 → kn x (j + 1) + U d = kn x j → ∀ q, q = Win.stp (org (kn x (j + 1)) d (2 - r)) d → q ∈ kSteps x N := fun d d6 h q hq => ⟨j, d, by omega, d6, h, fine_iff.2 ⟨2 - r, by omega, hq⟩⟩
  have c2 : ((2 - r : ℕ) : ℤ) = 2 - r := by omega
  rcases k.step j with h | h
  · refine ⟨fun _ => mem 1 (by norm_num) (Prod.ext (by change x (j + 1) + 0 = x j; omega) (by change -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ); push_cast; ring)) _ ?_, fun q => ?_⟩
    · rw [stp_small _ (by norm_num), org_kn, c2, h]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · change 3 * x j + (r : ℤ) * (x j - x j) = 3 * x j + (2 - (r : ℤ)) * 0; ring
      · change -(((3 * j + r : ℕ) : ℤ) + 1) = 3 * (-((j + 1 : ℕ) : ℤ)) + (2 - (r : ℤ)) * 1; push_cast; ring
    · rw [h, sub_self, mul_zero, mul_zero] at q; omega
  · refine ⟨fun q => ?_, fun _ => mem 2 (by norm_num) (Prod.ext (by change x (j + 1) + -1 = x j; omega) (by change -((j + 1 : ℕ) : ℤ) + 1 = -(j : ℤ); push_cast; ring)) _ ?_⟩
    · rw [h, add_sub_cancel_left, mul_one, mul_one] at q; push_cast at q; omega
    · rw [stp_small _ (by norm_num), org_kn, c2, h]
      refine Prod.ext (Prod.ext ?_ ?_) rfl
      · change 3 * x j + (r : ℤ) * (x j + 1 - x j) + 1 = 3 * (x j + 1) + (2 - (r : ℤ)) * -1; ring
      · change -(((3 * j + r : ℕ) : ℤ) + 1) = 3 * (-((j + 1 : ℕ) : ℤ)) + (2 - (r : ℤ)) * 1; push_cast; ring

theorem k_left {N : ℕ} : ∀ q ∈ kSteps x N, ∃ y : ℕ, (q = ((col x y, -((y : ℤ) + 1)), 1) ∧ col x (y + 1) = col x y) ∨ (q = ((col x y + 1, -((y : ℤ) + 1)), 2) ∧ col x (y + 1) = col x y + 1) := by
  rintro q ⟨j, d, jN, d6, h, hq⟩
  obtain ⟨t, t3, rfl⟩ := fine_iff.1 hq
  have c2 : ((2 - t : ℕ) : ℤ) = 2 - t := by omega
  refine ⟨3 * j + (2 - t), ?_⟩
  rw [show 3 * j + (2 - t) + 1 = 3 * j + (2 - t + 1) by omega, col_at x j (show 2 - t + 1 ≤ 3 by omega), col_at x j (show 2 - t ≤ 3 by omega), org_kn]
  rcases k_dir d6 h with ⟨rfl, e⟩ | ⟨rfl, e⟩
  · left
    rw [stp_small _ (by norm_num), e]
    refine ⟨Prod.ext (Prod.ext ?_ ?_) rfl, by ring⟩
    · change 3 * x j + (t : ℤ) * 0 = 3 * x j + ((2 - t : ℕ) : ℤ) * (x j - x j); ring
    · change 3 * (-((j + 1 : ℕ) : ℤ)) + (t : ℤ) * 1 = -(((3 * j + (2 - t) : ℕ) : ℤ) + 1); push_cast [c2]; omega
  · right
    rw [stp_small _ (by norm_num), e]
    refine ⟨Prod.ext (Prod.ext ?_ ?_) rfl, by push_cast; ring⟩
    · change 3 * (x j + 1) + (t : ℤ) * -1 = 3 * x j + ((2 - t : ℕ) : ℤ) * (x j + 1 - x j) + 1; rw [c2]; ring
    · change 3 * (-((j + 1 : ℕ) : ℤ)) + (t : ℤ) * 1 = -(((3 * j + (2 - t) : ℕ) : ℤ) + 1); push_cast [c2]; omega

/-- the triangle lies on the right of `K'` -/
def rightK (x : ℕ → ℤ) (T : Tri) : Prop := ∀ y : ℕ, (T.2 = true → T.1.2 = -((y : ℤ) + 1) → col x (y + 1) ≤ T.1.1) ∧ (T.2 = false → T.1.2 = -((y : ℤ) + 1) → col x y + 1 ≤ T.1.1)

/-- **a window that begins on the right of `K'` stays there** -/
theorem win_rightK (k : KLine x w) {N : ℕ} {M : Set Win.Step} (hM : ∀ q ∈ kSteps x N, q ∈ M) {p₁ : ℤ} {b : ℕ} (hp : col x b ≤ p₁) (rows : ∀ T, InWin M (p₁, -(b : ℤ)) 0 T → -(3 * (N : ℤ)) ≤ T.1.2 ∧ T.1.2 ≤ -1) :
    ∀ T, InWin M (p₁, -(b : ℤ)) 0 T → rightK x T := by
  intro T h
  induction h with
  | seed T n s =>
    obtain ⟨⟨a1, a2⟩, t⟩ := T
    rw [stp0] at s
    intro y
    cases t with
    | true =>
      refine ⟨fun _ e2 => ?_, fun e1 => absurd e1 (by simp)⟩
      have e2 : a2 = -((y : ℤ) + 1) := e2
      change col x (y + 1) ≤ a1
      simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at s
      rcases s with s | s | s <;> obtain ⟨s1, s2⟩ := Prod.mk.inj s
      · obtain ⟨s3, s4⟩ := Prod.mk.inj s1
        obtain rfl : b = y + 1 := by omega
        omega
      · omega
      · omega
    | false =>
      refine ⟨fun e1 => absurd e1 (by simp), fun _ e2 => ?_⟩
      have e2 : a2 = -((y : ℤ) + 1) := e2
      change col x y + 1 ≤ a1
      simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at s
      rcases s with s | s | s <;> obtain ⟨s1, s2⟩ := Prod.mk.inj s
      · omega
      · omega
      · obtain ⟨s3, s4⟩ := Prod.mk.inj s1
        obtain rfl : b = y := by omega
        omega
  | pass T T' s w1 h1 h2 h3 n ih =>
    have r := rows T w1
    have r' := rows T' (.pass T T' s w1 h1 h2 h3 n)
    obtain ⟨⟨a1, a2⟩, t⟩ := T
    obtain ⟨⟨b1, b2⟩, t'⟩ := T'
    have r : -(3 * (N : ℤ)) ≤ a2 ∧ a2 ≤ -1 := r
    have r' : -(3 * (N : ℤ)) ≤ b2 ∧ b2 ≤ -1 := r'
    obtain ⟨y, hy⟩ : ∃ y : ℕ, a2 = -((y : ℤ) + 1) := ⟨(-a2 - 1).toNat, by omega⟩
    obtain ⟨z, hz⟩ : ∃ z : ℕ, b2 = -((z : ℤ) + 1) := ⟨(-b2 - 1).toNat, by omega⟩
    have A1 : t = true → col x (y + 1) ≤ a1 := fun e => (ih y).1 e hy
    have A2 : t = false → col x y + 1 ≤ a1 := fun e => (ih y).2 e hy
    have cy := col_step k y
    have cz := col_step k z
    have K := k_cut k (N := N) (y := y) (by omega)
    have n1 : s = ((a1, a2), 1) → ¬ (a1 = col x y ∧ col x (y + 1) = col x y) := fun e q => h2 (hM _ (by rw [e, hy, q.1]; exact K.1 q.2))
    have n2 : s = ((a1, a2), 2) → ¬ (a1 = col x y + 1 ∧ col x (y + 1) = col x y + 1) := fun e q => h2 (hM _ (by rw [e, hy, q.1]; exact K.2 q.2))
    have key : (t' = true → col x (z + 1) ≤ b1) ∧ (t' = false → col x z + 1 ≤ b1) := by
      clear K ih rows w1 n h2 hM
      cases t <;> cases t' <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h1 h3 <;> rcases h1 with h1 | h1 | h1 <;> rcases h3 with h3 | h3 | h3 <;> obtain ⟨e4, e3⟩ := Prod.mk.inj (h1.symm.trans h3) <;> obtain ⟨e1, e2⟩ := Prod.mk.inj e4 <;>
        (first | have A := A1 rfl | have A := A2 rfl) <;> (first | have q := n1 h1 | have q := n2 h1 | skip) <;> clear A1 A2 n1 n2 h1 h3 e4 <;> refine ⟨fun h0 => ?_, fun h0 => ?_⟩ <;>
        first
        | (cases h0; done)
        | (rcases (show z = y ∨ z = y + 1 ∨ y = z + 1 by omega) with g | g | g <;> subst g <;> omega)
    intro z'
    refine ⟨fun e1 e2 => ?_, fun e1 e2 => ?_⟩
    · have e2 : b2 = -((z' : ℤ) + 1) := e2
      obtain rfl : z' = z := by omega
      exact key.1 e1
    · have e2 : b2 = -((z' : ℤ) + 1) := e2
      obtain rfl : z' = z := by omega
      exact key.2 e1

/-- **no step of `K'` is lost in the first ray** -/
theorem keep_row (k : KLine x w) {N a i : ℕ} (a3 : 3 ≤ a) (aN : a + 2 ≤ N) {z : Cell} (inK : ∀ q ∈ kSteps x N, q ∈ z.M) : ∀ q ∈ kSteps x N, z.Kept ((3 * x a + (i : ℤ), -((3 * a : ℕ) : ℤ)), 0) q := by
  have rows : ∀ T, InWin z.M (3 * x a + (i : ℤ), -((3 * a : ℕ) : ℤ)) 0 T → -(3 * (N : ℤ)) ≤ T.1.2 ∧ T.1.2 ≤ -1 := fun T hT => by
    have q := win_rows (y := z) (p := (3 * x a + (i : ℤ), -((3 * a : ℕ) : ℤ))) (d := 0) (by norm_num) hT
    have q1 : -((3 * a : ℕ) : ℤ) - 6 ≤ T.1.2 := q.1
    have q2 : T.1.2 ≤ -((3 * a : ℕ) : ℤ) + 6 := q.2
    push_cast at q1 q2; omega
  have hp : col x (3 * a) ≤ 3 * x a + (i : ℤ) := by
    have := col_at x a (r := 0) (by norm_num)
    rw [Nat.add_zero] at this; rw [this]; push_cast; omega
  have W := win_rightK k inK hp rows
  intro q hq
  obtain ⟨y, ⟨rfl, e⟩ | ⟨rfl, e⟩⟩ := k_left q hq
  · refine ⟨((col x y, -((y : ℤ) + 1)), false), by simp [sides], fun h => ?_⟩
    have : col x y + 1 ≤ col x y := (W _ h y).2 rfl rfl
    omega
  · refine ⟨((col x y, -((y : ℤ) + 1)), true), by simp [sides], fun h => ?_⟩
    have : col x (y + 1) ≤ col x y := (W _ h y).1 rfl rfl
    omega

theorem kSteps_dir {N : ℕ} : ∀ e ∈ kSteps x N, e.2 ≠ 0 := fun e he => by
  obtain ⟨y, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ := k_left e he <;> simp

theorem far_low {X : Set Tri} (h : ∀ T ∈ X, T.1.2 ≤ -3) : FarFrom ((0, 0), 1) X := by
  rintro s ⟨v, v1, v2⟩ T hT q
  have t := h T q
  have v2 : v = (0, 0) ∨ v = (0, 1) := by simpa [stepEnds, go, U] using v2
  obtain ⟨⟨a, b⟩, o⟩ := T
  have t : b ≤ -3 := t
  cases o <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hT <;> rcases hT with rfl | rfl | rfl <;> simp only [stepEnds, go, U, List.mem_cons, List.not_mem_nil, or_false] at v1 <;> rcases v1 with rfl | rfl <;>
    rcases v2 with v2 | v2 <;> simp only [Prod.mk.injEq] at v2 <;> obtain ⟨e1, e2⟩ := v2 <;> omega
end

/-! ## 2. The windows of the first ray -/

section
variable {B : Board} {u : Cell} {K₀ : Set Win.Step} {Ω₀ : Set (ℤ × ℤ)} {lam : ℕ}

theorem rows_mem {i : ℕ} {s : Win.Step} : s ∈ (u.cuts (B.rowSteps i)).M ↔ s ∈ u.M ∨ ∃ r, r < i ∧ s = Win.stp (B.rowStep r).1 0 := by
  rw [Cell.mem_cuts]
  refine or_congr_right ⟨?_, ?_⟩
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨r, r1, rfl⟩ := List.mem_map.1 hv
    exact ⟨r, List.mem_range.1 r1, rfl⟩
  · rintro ⟨r, r1, rfl⟩
    exact ⟨_, List.mem_map.2 ⟨r, List.mem_range.2 r1, rfl⟩, rfl⟩

theorem row_at (B : Board) (q j : ℕ) (j3 : j < 3) : B.rowStep (3 * q + j) = (org (B.Γ.p (B.o + q)) 0 j, 0) := by
  unfold Board.rowStep; rw [show (3 * q + j) / 3 = q by omega, show (3 * q + j) % 3 = j by omega]

theorem rowSteps_take {i n : ℕ} (h : i ≤ n) : (B.rowSteps n).take i = B.rowSteps i := by unfold Board.rowSteps; rw [← List.map_take, List.take_range, min_eq_left h]
theorem rowSteps_get {i n : ℕ} (h : i < (B.rowSteps n).length) : (B.rowSteps n)[i] = B.rowStep i := by simp [Board.rowSteps]

theorem rows_coarse (co : u.Coarse) (i : ℕ) : (u.cuts (B.rowSteps i)).Coarse := fun s hs => by
  rcases rows_mem.1 hs with h | ⟨r, -, rfl⟩
  · exact co s h
  · exact ⟨_, 0, by norm_num, fine_iff.2 ⟨r % 3, Nat.mod_lt _ (by norm_num), rfl⟩⟩

/-- **every try of the first ray has a window of Lemma 9.2** -/
theorem row_wide (D0 : ∀ k, B.Γ.D k = 0) (Fl : Beneath Ω₀ K₀ (B.Γ.p 0).2 u) (hn : B.o + lam < B.n) (co : u.Coarse) (hK : WholeK K₀) (hK0 : ∀ e ∈ K₀, e.2 ≠ 0) (inK : ∀ e ∈ K₀, e ∈ u.M)
    (hΩ : ∀ k, B.o ≤ k → k ≤ B.o + lam → B.Γ.p k ∈ Ω₀ ∧ ∀ e, e < 6 → B.Γ.p k + U e ∈ Ω₀) (up : ∃ a, (a = 1 ∨ a = 2) ∧ ∀ s ∈ fine (B.Γ.p B.o) a, s ∈ K₀) {i : ℕ} (hi : i < 3 * lam) :
    ∃ A C j, LooksWideW A C j (u.cuts (B.rowSteps i)) (B.rowStep i) := by
  classical
  obtain ⟨q, j, j3, rfl⟩ : ∃ q j, j < 3 ∧ i = 3 * q + j := ⟨i / 3, i % 3, Nat.mod_lt _ (by norm_num), by omega⟩
  have ql : q < lam := by omega
  have row : ∀ k, k ≤ B.n → (B.Γ.p k).2 = (B.Γ.p 0).2 := fun k hk => (bare_row D0 k hk)
  have nx : B.Γ.p (B.o + q) + U 0 = B.Γ.p (B.o + q + 1) := by rw [B.Γ.step _ (by omega), D0]; rfl
  have whole : ∀ k, B.o ≤ k → k ≤ B.o + lam → ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p k) e, s ∈ (u.cuts (B.rowSteps (3 * q))).M → ∀ s' ∈ fine (B.Γ.p k) e, s' ∈ (u.cuts (B.rowSteps (3 * q))).M := by
    intro k k1 k2 e e6 s hs hm s' hs'
    rcases rows_mem.1 hm with h | ⟨r, r1, rfl⟩
    · rcases Fl.cut _ e e6 (hΩ k k1 k2).1 ((hΩ k k1 k2).2 e e6) s hs h with h | h
      · exact rows_mem.2 (Or.inl (inK _ (hK.2 _ e e6 s hs h s' hs')))
      · have := row k (by omega); have := h.1; omega
    · have t3 : r % 3 < 3 := Nat.mod_lt _ (by norm_num)
      have h0 : Win.stp (B.rowStep r).1 0 ∈ fine (B.Γ.p (B.o + r / 3)) 0 := fine_iff.2 ⟨r % 3, t3, rfl⟩
      obtain ⟨t, t3', e1⟩ := fine_iff.1 (fine_same e6 (by norm_num) hs h0 s' hs')
      exact rows_mem.2 (Or.inr ⟨3 * (r / 3) + t, by omega, by rw [e1, row_at B _ _ t3']⟩)
  have no : ∀ s ∈ fine (B.Γ.p (B.o + q)) 0, s ∉ (u.cuts (B.rowSteps (3 * q))).M := by
    intro s hs hm
    obtain ⟨t, t3, e⟩ := fine_iff.1 hs
    have s0 : s.2 = 0 := by rw [e, stp0]
    rcases rows_mem.1 hm with h | ⟨r, r1, e'⟩
    · rcases Fl.cut _ 0 (by norm_num) (hΩ _ (by omega) (by omega)).1 ((hΩ _ (by omega) (by omega)).2 0 (by norm_num)) s hs h with h | h
      · exact hK0 s h s0
      · have := row (B.o + q) (by omega); have := h.1; omega
    · have e2 : Win.stp (B.rowStep (3 * q + t)).1 0 = Win.stp (B.rowStep r).1 0 := by rw [row_at B _ _ t3, ← e', e]
      rw [stp0, stp0, row_pt D0 (by omega), row_pt D0 (by omega)] at e2
      have := congrArg (fun w => w.1.1) e2
      simp only at this; push_cast at this; omega
  have m6 : ∀ a, (0 + a) % 6 < 6 := fun a => Nat.mod_lt _ (by norm_num)
  obtain ⟨P, hP⟩ : ∃ P : ℤ × ℤ → ℕ → Prop, ∀ X a, P X a ↔ ∀ s ∈ fine X ((0 + a) % 6), s ∈ (u.cuts (B.rowSteps (3 * q))).M := ⟨_, fun _ _ => Iff.rfl⟩
  have whole' : ∀ e, e < 6 → ∀ s ∈ fine (B.Γ.p (B.o + q) + U 0) e, s ∈ (u.cuts (B.rowSteps (3 * q))).M → ∀ s' ∈ fine (B.Γ.p (B.o + q) + U 0) e, s' ∈ (u.cuts (B.rowSteps (3 * q))).M := by
    rw [nx]; exact whole _ (by omega) (by omega)
  have some : ∃ a ∈ ([1, 2, 3, 4, 5] : List ℕ), P (B.Γ.p (B.o + q)) a := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      obtain ⟨a, ha, hs⟩ := up
      refine ⟨a, by rcases ha with rfl | rfl <;> simp, (hP _ _).2 fun s h => rows_mem.2 (Or.inl (inK _ (hs s ?_)))⟩
      rcases ha with rfl | rfl <;> exact h
    · obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
      refine ⟨3, by simp, (hP _ _).2 fun s h => ?_⟩
      have e : B.Γ.p (B.o + (q' + 1)) = B.Γ.p (B.o + q') + U 0 := by rw [← Nat.add_assoc, B.Γ.step _ (by omega), D0]; rfl
      rw [e] at h
      obtain ⟨t, t3, e1⟩ := fine_iff.1 (fine_back (by norm_num : 0 < 6) s h)
      exact rows_mem.2 (Or.inr ⟨3 * q' + t, by omega, by rw [e1, row_at B _ _ t3]⟩)
  have r := around_of (z := u.cuts (B.rowSteps (3 * q))) (z' := u.cuts (B.rowSteps (3 * q + j))) (O := B.Γ.p (B.o + q)) (d := 0) (j := j) (A := ([1, 2, 3, 4, 5] : List ℕ).filter fun b => decide (P (B.Γ.p (B.o + q)) b))
    (C := ([0, 1, 2, 4, 5] : List ℕ).filter fun b => decide (P (B.Γ.p (B.o + q) + U 0) b)) (H := []) (fun s => by
      rw [rows_mem, rows_mem, take_iff j3, or_assoc]
      refine or_congr_right ⟨?_, ?_⟩
      · rintro ⟨r, r1, e⟩
        by_cases c : r < 3 * q
        · exact Or.inl ⟨r, c, e⟩
        · obtain ⟨t, rfl⟩ : ∃ t, r = 3 * q + t := ⟨r - 3 * q, by omega⟩
          exact Or.inr ⟨t, by omega, by rw [e, row_at B q t (by omega)]⟩
      · rintro (⟨r, r1, e⟩ | ⟨t, t1, e⟩)
        · exact ⟨r, by omega, e⟩
        · exact ⟨3 * q + t, by omega, by rw [e, row_at B q t (by omega)]⟩) (by norm_num) (rows_coarse co _) no
    (fun a h => (hP _ _).1 (of_decide_eq_true (List.mem_filter.1 h).2)) (fun b h => (hP _ _).1 (of_decide_eq_true (List.mem_filter.1 h).2))
    (fun a a1 a6 h _ s hs hm => h (List.mem_filter.2 ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, decide_eq_true ((hP _ _).2 (whole _ (by omega) (by omega) _ (m6 a) s hs hm))⟩))
    (fun b b6 b3 h s hs hm => h (List.mem_filter.2 ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, decide_eq_true ((hP _ _).2 (whole' _ (m6 b) s hs hm))⟩))
  obtain ⟨a, a1, a2⟩ := some
  have key := r.wideW (by norm_num) j3 (Or.inl rfl) ⟨List.mem_sublists.2 List.filter_sublist, List.ne_nil_of_mem (List.mem_filter.2 ⟨a1, decide_eq_true a2⟩), List.mem_sublists.2 List.filter_sublist, j3⟩
  rw [← row_at B q j j3] at key
  exact ⟨_, _, j, key⟩
end

/-! ## 3. States of the law with wide boards -/

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {I : Inv}

theorem kn_split (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) (a : ℕ) : ∃ i i' : ℕ, x a = i' ∧ a = i + i' ∧ kn x a = ((i' : ℤ), -(i : ℤ) - i') ∧ |(i : ℝ) - i'| ≤ c.K₂ := by
  have l := k.lip 0 a
  rw [k.zero, Nat.zero_add] at l
  obtain ⟨i', hi'⟩ := Int.eq_ofNat_of_zero_le l.1
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a = i + i' := ⟨a - i', by omega⟩
  have e : kn x a = ((i' : ℤ), -(i : ℤ) - i') := by unfold kn; rw [hi']; refine Prod.ext rfl ?_; change -(a : ℤ) = -(i : ℤ) - i'; omega
  have m := k.mid a
  refine ⟨i, i', hi', hi, e, ?_⟩
  have q1 : (i : ℤ) - i' ≤ w := by omega
  have q2 : (i' : ℤ) - i ≤ w := by omega
  have q1 : (i : ℝ) - i' ≤ w := by exact_mod_cast q1
  have q2 : (i' : ℝ) - i ≤ w := by exact_mod_cast q2
  rw [abs_le]; constructor <;> linarith

/-- **a start at every node of `K'` with `1 <= x`, its board as wide as one likes** -/
theorem start_wide (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) {a : ℕ} (xa : 1 ≤ x a) (an : (a : ℝ) ≤ c.n / 4) (L : Set (ℤ × ℤ)) (M : ℕ) : ∃ t : State c K Kf (lawI c K Kf (lawF f c.n) x W I), t.start ∧ t.ph = 0 ∧ t.B.Γ.p t.B.a = kn x a ∧ t.mark.lost = L ∧ t.B.a = t.B.o ∧
    (∀ k, t.B.Γ.D k = 0) ∧ (t.B.Γ.p 0).1 ≤ -(M : ℤ) ∧ (M : ℤ) ≤ (t.B.Γ.p t.B.n).1 := by
  obtain ⟨i, i', hx, hi, e, hb⟩ := kn_split k wK a
  obtain ⟨B, hB⟩ : ∃ B, B = Board.straight (kn x a) (M + a + 1) (M + a + 1) (2 * (M + a + 1)) (by omega) le_rfl (by omega) := ⟨_, rfl⟩
  have bp : ∀ j, B.Γ.p j = (x a + (j : ℤ) - ((M + a + 1 : ℕ) : ℤ), -(a : ℤ)) := fun j => by rw [hB]; rfl
  have ba : B.a = M + a + 1 := by rw [hB]; rfl
  have bn : B.n = 2 * (M + a + 1) := by rw [hB]; rfl
  have g0 : B.g = 0 := by rw [hB]; rfl
  have ao : B.a = B.o := by rw [hB]; rfl
  have D0 : ∀ k, B.Γ.D k = 0 := fun k => by rw [hB]; rfl
  have pa : B.Γ.p B.a = kn x a := by rw [bp, ba]; exact Prod.ext (by change x a + ((M + a + 1 : ℕ) : ℤ) - ((M + a + 1 : ℕ) : ℤ) = x a; ring) rfl
  clear hB
  let t : State c K Kf (lawF f c.n) := ⟨0, 0, True, False, False, 0, B, fun _ => 0, g0, fun _ => ⟨i, i', pa.trans e, fun _ => hb⟩, fun p _ => by omega, fun n _ => (n trivial).elim, fun n _ => (n trivial).elim, fun _ n => (n trivial).elim,
    id, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, (), ⟨fun _ j => by rw [pa]; exact (kn_size k a j).trans an, fun h => absurd trivial h⟩, fun _ n => (n trivial).elim⟩
  let t1 : State c K Kf (lawK c K Kf (lawF f c.n) x W) := State.over t False False id id ⟨t, ⟨0, fun _ => kn x a, fun _ => 0⟩, L⟩ ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun _ => ⟨a, by omega, pa⟩, fun h => absurd trivial h,
    fun h => absurd trivial h, fun h => absurd trivial h, fun h => absurd trivial h, fun h => absurd h (by norm_num)⟩
  refine ⟨t1.toI (fun _ => ⟨by change 1 ≤ (B.Γ.p B.a).1; rw [pa]; exact xa, ao, D0⟩) (fun h => absurd trivial h) (by change (0 : ℕ) ≠ 7; norm_num), trivial, rfl, pa, rfl, ao, D0, ?_, ?_⟩
  · change (B.Γ.p 0).1 ≤ _; rw [bp]; change x a + ((0 : ℕ) : ℤ) - ((M + a + 1 : ℕ) : ℤ) ≤ _; push_cast; omega
  · change _ ≤ (B.Γ.p B.n).1; rw [bp, bn]; change _ ≤ x a + ((2 * (M + a + 1) : ℕ) : ℤ) - ((M + a + 1 : ℕ) : ℤ); push_cast; omega

/-- **the state after the first `lam` edges, its board as wide as one likes** -/
theorem first_wide (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) {a : ℕ} (xa : 1 ≤ x a) (an : (a : ℝ) ≤ c.n / 4)
    (n6 : 6 ≤ c.n / 1048576) (M : ℕ) (L : Set (ℤ × ℤ))
    (hI : ∀ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), t.ph = 0 → ¬ t.start → t.B.Γ.p t.B.a = kn x a → t.mark.past.e = 0 → t.mark.lost = L → (∀ k, t.B.Γ.D k = 0) → I t.ph t.mark.past t.B t.mark.lost) :
    ∃ (B : Board) (hl : B.o + c.lam < B.n) (t : State c K Kf (lawI c K Kf (lawF f c.n) x W I)), B.Γ.p B.a = kn x a ∧ B.a = B.o ∧ (∀ k, B.Γ.D k = 0) ∧ (B.Γ.p 0).1 ≤ -(M : ℤ) ∧ (M : ℤ) ≤ (B.Γ.p B.n).1 ∧ t.B = B.go c.lam hl ∧ t.mark.past.e = 0 ∧
      t.mark.lost = L ∧ t.ph = 0 ∧ t.clock = 0 ∧ ¬ t.start ∧ ∀ (C : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7)) (s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)), s.B.Γ.p s.B.a = kn x a → (ruleOf C).Fresh c s t := by
  obtain ⟨i, i', hx, hi, e, hb⟩ := kn_split k wK a
  have nn : 6 * 1048576 ≤ c.n := by rwa [le_div_iff₀ (by norm_num)] at n6
  have K2 : 0 ≤ c.K₂ := by have := Rm.K₂; have := Rm.Kf2; linarith
  have Kn : Kf * 1048576 ≤ c.n := by have := Rm.n; rwa [le_div_iff₀ (by norm_num)] at this
  have Kfp := Rm.Kf2
  obtain ⟨n', hn'⟩ := exists_nat_ge c.n
  have n7 : 7 ≤ n' := by exact_mod_cast (by linarith : (7 : ℝ) ≤ n')
  obtain ⟨A, hA⟩ : ∃ A, A = M + a + 1 := ⟨_, rfl⟩
  obtain ⟨n₀, hn₀⟩ : ∃ n₀, n₀ = A + c.lam + (n' + M + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = Board.straight (kn x a) A A n₀ (by omega) le_rfl (by omega) := ⟨_, rfl⟩
  have bp : ∀ j, B.Γ.p j = (x a + (j : ℤ) - (A : ℤ), -(a : ℤ)) := fun j => by rw [hB]; rfl
  have ba : B.a = A := by rw [hB]; rfl
  have bo : B.o = A := by rw [hB]; rfl
  have bn : B.n = n₀ := by rw [hB]; rfl
  have bg : B.g = 0 := by rw [hB]; rfl
  have bD : ∀ k, B.Γ.D k = 0 := fun k => by rw [hB]; rfl
  clear hB
  have hl : B.o + c.lam < B.n := by rw [bo, bn]; omega
  have bfoot : B.Γ.p B.a = kn x a := by rw [bp, ba]; exact Prod.ext (by change x a + (A : ℤ) - A = x a; ring) rfl
  obtain ⟨G, hG⟩ : ∃ G, G = B.go c.lam hl := ⟨_, rfl⟩
  have gp : ∀ j, G.Γ.p j = (x a + (j : ℤ) - (A : ℤ), -(a : ℤ)) := fun j => by rw [hG]; exact bp j
  have ga : G.a = A := by rw [hG]; exact ba
  have go' : G.o = A + c.lam := by rw [hG]; change B.o + c.lam = _; rw [bo]
  have gn : G.n = n₀ := by rw [hG]; exact bn
  have gg : G.g = 0 := by rw [hG]; exact bg
  have gD : ∀ k, G.Γ.D k = 0 := fun k => by rw [hG]; exact bD k
  have foot : G.Γ.p G.a = kn x a := by rw [gp, ga]; exact Prod.ext (by change x a + (A : ℤ) - A = x a; ring) rfl
  have a0 : ∀ j, advance 0 (G.Γ.p j) = x a + (j : ℤ) - A := fun j => (adv_xy _).1.trans (congrArg Prod.fst (gp j))
  have top : G.top = x a + c.lam := by
    obtain ⟨j, k1, k2, k3⟩ := G.top_at
    have k4 := G.le_top G.a_le le_rfl
    rw [gg, a0] at k3 k4
    rw [go'] at k2 k4
    push_cast at k4
    omega
  have rr : G.rr = (n' : ℤ) + M + 1 := by
    have : G.rr = advance G.g (G.Γ.p G.n) - G.top := rfl
    rw [this, gg, a0, top, gn, hn₀]; push_cast; ring
  have len : (G.n : ℝ) - G.o = (n' : ℝ) + M + 1 := by rw [gn, go', hn₀]; push_cast; ring
  have So : G.Sound [G.n - G.o] 0 3 := Board.line_sound gg gD (by rw [ga, go']; omega) (by rw [gn, go', hn₀]; omega)
  have v1 := P.real_ge So
  have v2 := P.real_last So (fun j _ _ => by rw [gD, gg])
  rw [len] at v1 v2
  have small : ∀ j, |av j (kn x a)| ≤ c.n / 4 := fun j => (kn_size k a j).trans an
  have near0 : ∀ j, G.a ≤ j → j ≤ G.o → ∀ r, |av r (G.Γ.p j) - av r (G.Γ.p G.a)| ≤ c.lam := fun j j1 j2 r => G.Γ.near r j1 (by rw [ga]; rw [go'] at j2; exact j2) (by have := G.o_lt; omega)
  have near : ∀ j, G.a ≤ j → j ≤ G.o → ∀ r, |av r (G.Γ.p j)| ≤ c.n / 2 := fun j j1 j2 r => by
    have q := abs_le.1 (near0 j j1 j2 r)
    have q' := abs_le.1 (small r)
    rw [foot] at q
    rw [abs_le]; constructor <;> linarith [q.1, q.2, q'.1, q'.2]
  have near1 : ∀ j, G.a ≤ j → j ≤ G.o → ∀ r, |av r (G.Γ.p j) - av r (G.Γ.p G.o)| ≤ Kf := fun j j1 j2 r => by
    rw [abs_sub_comm]; exact (G.Γ.near r j2 (show G.o ≤ j + c.lam by omega) G.o_lt.le).trans lf
  have ready : G.Ready := Or.inr (Or.inr ⟨by rw [gD, gg], Or.inl (by rw [gD, gg])⟩)
  have tg : G.Tagged (fun _ => 0) := fun j _ _ => Or.inl (by rw [gD]; exact le_rfl)
  have n0 : (0 : ℝ) ≤ c.n := by linarith
  let t : State c K Kf (lawF f c.n) := ⟨0, 0, False, 2 * av (-1) (G.Γ.p G.o) ≤ av 0 (G.Γ.p G.o), 2 * av (-1) (G.Γ.p G.o) ≤ av 0 (G.Γ.p G.o), (f [G.n - G.o] 0 3 : ℕ), G, fun _ => 0, by rw [gg]; rfl, fun _ => ⟨i, i', foot.trans e, fun _ => hb⟩, fun p _ => by omega,
    fun _ _ => by rw [len, hη]; linarith, fun _ _ _ => by rw [len, hη]; linarith, fun _ _ h => by rw [gg] at h; exact h, id, fun _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, (),
    ⟨fun _ j => by rw [foot]; exact small j, fun _ _ => ⟨tg, ⟨fun _ j _ => gD j, fun p => absurd p (by omega), fun p => absurd p (by omega)⟩, ⟨fun j j1 j2 r => (near j j1 j2.le r).trans (by linarith), fun r => (near G.o G.a_le le_rfl r).trans (by linarith)⟩,
      ⟨fun q => ⟨q, by omega, ready⟩, fun q => q.1⟩, _, 0, 3, So, rfl⟩⟩, fun _ _ _ j j1 j2 => ⟨rfl, fun r => near1 j j1 j2 r⟩⟩
  have av0 : ∀ j, av 0 (G.Γ.p j) = (x a : ℝ) + j - A := fun j => by unfold av; rw [a0]; push_cast; ring
  have xr : (0 : ℝ) ≤ x a := by exact_mod_cast (by omega : 0 ≤ x a)
  have far : c.n ≤ av 0 (t.B.Γ.p t.B.n) := by
    change c.n ≤ av 0 (G.Γ.p G.n)
    rw [av0, gn, hn₀]; push_cast
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ c.lam := Nat.cast_nonneg _
    linarith
  let t1 : State c K Kf (lawK c K Kf (lawF f c.n) x W) := freshOver t rfl (fun h => h) (by linarith) far (show 1 ≤ a by have := k.lip 0 a; rw [k.zero, Nat.zero_add] at this; omega) xa foot (fun j => (abs_le.1 (small j)).2.trans (by linarith)) L
  have i1 := hI t1 rfl (fun h => h) foot rfl rfl gD
  refine ⟨B, hl, t1.toI (fun h => absurd h fun h => h) (fun _ _ => i1) (by change (0 : ℕ) ≠ 7; norm_num), bfoot, by rw [ba, bo], bD, ?_, ?_, hG, rfl, rfl, rfl, rfl, fun h => h, fun C s hs => ⟨rfl, fun h => h, rfl, foot.trans hs.symm, ?_, ?_, far, fun j => ?_, fun h => ?_⟩⟩
  · rw [bp]; change x a + ((0 : ℕ) : ℤ) - (A : ℤ) ≤ _; have := (k.lip 0 a).2; rw [k.zero, Nat.zero_add] at this; push_cast; omega
  · rw [bp, bn]; change _ ≤ x a + (n₀ : ℤ) - (A : ℤ); push_cast [hn₀]; omega
  · change ((f [G.n - G.o] 0 3 : ℕ) : ℝ) - c.η * ((G.rr : ℤ) : ℝ) ≤ c.K₀
    rw [rr, hη]; push_cast; linarith
  · unfold Rule.depth
    rw [show (ruleOf C).dir (t1.toI (I := I) (fun h => absurd h fun h => h) (fun _ _ => i1) (by change (0 : ℕ) ≠ 7; norm_num)) = 0 from if_pos (by change (0 : ℕ) ≤ 5; norm_num)]
    change (c.lam : ℝ) ≤ av 0 (G.Γ.p G.n) - ((G.rr : ℤ) : ℝ) - av 0 (G.Γ.p G.a)
    rw [av0, av0, rr, gn, ga, hn₀]; push_cast; linarith
  · exact (near0 G.o G.a_le le_rfl j).trans (by have := Rm.K₂; linarith)
  · exact le_trans (show 2 * av (-1) (G.Γ.p G.o) ≤ av 0 (G.Γ.p G.o) from h) (le_add_of_nonneg_right K2)
end

/-! ## 4. `BeginR` -/

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {I : Inv} {m : Model} {R : ℤ} {Ω : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set (ℤ × ℤ)}

/-- the nodes of the row and their neighbours lie in the region -/
theorem row_ball {n : ℝ} {a lam : ℕ} {v : ℤ × ℤ} (x0 : 0 ≤ x a) (xa : x a ≤ a) (an : (a : ℝ) ≤ n / 4) (ln : (lam : ℝ) * 1048576 ≤ n) (n6 : 6 * 1048576 ≤ n) (hR : n + 2 ≤ (R : ℝ)) (h1 : x a - 1 ≤ v.1) (h2 : v.1 ≤ x a + lam + 1) (h3 : -(a : ℤ) - 1 ≤ v.2) (h4 : v.2 ≤ -(a : ℤ) + 1) : v ∈ ball R := by
  have i1 : 4 * (a : ℤ) + 2 ≤ R := by exact_mod_cast (by linarith : 4 * (a : ℝ) + 2 ≤ R)
  have i2 : (lam : ℤ) * 1048576 + 2 ≤ R := by exact_mod_cast (by linarith : (lam : ℝ) * 1048576 + 2 ≤ R)
  have i3 : (6 : ℤ) * 1048576 + 2 ≤ R := by exact_mod_cast (by linarith : (6 : ℝ) * 1048576 + 2 ≤ R)
  change hexa R v
  unfold hexa
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- the recorded points that are a corner of a lost triangle of some fitting state -/
def seenLost (Ω : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)) : Set (ℤ × ℤ) :=
  {y | y ∈ s.mark.lost ∧ ∃ u ∈ fitK Ω K₀ m s, ∃ T ∈ u.U, y ∈ corners T}

/-- **nothing lost is forgotten**: every lost triangle of every fitting state still hangs on a point that is kept -/
theorem moored_seen {K₀ : Set Win.Step} {s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)} {u : Cell} (h : u ∈ fitK Ω K₀ m s) : Moored u (seenLost Ω K₀ m s) (3 * c.n) := fun T hT => by
  obtain ⟨T', a, y, b, e⟩ := h.2.2.2.2.2 T hT
  have q : T' ∈ u.U := by
    rcases Relation.ReflTransGen.cases_tail a with q | ⟨_, -, l⟩
    · rw [q]; exact hT
    · exact l.1
  exact ⟨T', a, y, b, e.imp (fun e => ⟨e, u, h, T', q, b⟩) id⟩

/-- **a try begins, with its states**: `T1` after the first ray, `T2` the next start after a loss; the run of every fitting state.  The invariant is asked only for a straight board and for lost points that fitting states really have -/
theorem begin_core (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (ps0 : 0 < c.ps) (ps1 : c.ps < 1) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) (K5 : 5 ≤ c.K₂)
    (n6 : 6 ≤ c.n / 1048576) (hR : c.n + 2 ≤ (R : ℝ)) {N : ℕ} (hN : c.n ≤ N) (e0 : m.e₀ = ((0, 0), 1)) (hΩ : ∀ s, s.ph = 0 → Ω s = ball R) {f₁ : ℝ} (hm : ∀ z w A C j, LooksWideW A C j z w → m.Num z w f₁) (hps : (1 - f₁) ^ (3 * c.lam) = c.ps)
(s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (st : s.start) (p0 : s.ph = 0)
    (first : ∀ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), t.ph = 0 → ¬ t.start → t.B.Γ.p t.B.a = s.B.Γ.p s.B.a → t.mark.past.e = 0 → (∀ k, t.B.Γ.D k = 0) →
      t.mark.lost = seenLost Ω (kSteps x N) m s → I t.ph t.mark.past t.B t.mark.lost) :
    ∃ T1 T2 : State c K Kf (lawI c K Kf (lawF f c.n) x W I), (∀ C : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7), (ruleOf C).Fresh c s T1) ∧
      (T1.ph = 0 ∧ T1.clock = 0 ∧ ¬ T1.start ∧ T1.B.o = T1.B.a + c.lam ∧ T1.B.Γ.p T1.B.a = s.B.Γ.p s.B.a ∧ (∀ k, T1.B.Γ.D k = 0) ∧ T1.mark.lost = seenLost Ω (kSteps x N) m s) ∧
      (T2.start ∧ T2.ph = 0 ∧ av 0 (s.B.Γ.p s.B.a) - 5 ≤ av 0 (T2.B.Γ.p T2.B.a) ∧ av 0 (T2.B.Γ.p T2.B.a) ≤ av 0 (s.B.Γ.p s.B.a) ∧ T2.mark.lost = s.mark.lost ∪ lostLine T1.B) ∧
      (¬ s.Low → ∀ u ∈ fitEnd Ω (kSteps x N) m s, ∃ ws fs ls v, m.ens.Run u ws fs ls v ∧ (fs.map (fun f => 1 - f)).prod = c.ps ∧ ls.length = 3 * c.lam ∧ (∀ l ∈ ls, l ∈ fitEnd Ω (kSteps x N) m T2 ∧ ∃ T ∈ l.U, T ∉ u.U) ∧ v.U = u.U ∧ v ∈ fitEnd Ω (kSteps x N) m T1) := by
  classical
  obtain ⟨a, a1, ea⟩ := s.legal.1.2.1 st
  obtain ⟨ba1, ba2, ba3⟩ := s.legal.2.1 st
  have xa : 1 ≤ x a := by rw [ea] at ba1; exact ba1
  have H := sameI s (by omega)
  have l0 := k.lip 0 a
  rw [k.zero, Nat.zero_add] at l0
  have an : (a : ℝ) ≤ c.n / 4 := by
    have := (abs_le.1 (s.mark.low.legal.1 (Or.inl (H.start.2 st)) 5)).2
    rw [H.B, ea] at this
    unfold av at this; rw [adv5] at this
    change ((-(-(a : ℤ)) : ℤ) : ℝ) ≤ _ at this
    rw [neg_neg] at this; exact_mod_cast this
  have nn : 6 * 1048576 ≤ c.n := by rwa [le_div_iff₀ (by norm_num)] at n6
  have ln : (c.lam : ℝ) * 1048576 ≤ c.n := by have := Rm.n; rw [le_div_iff₀ (by norm_num)] at this; linarith
  -- the next start: five rows higher
  obtain ⟨b, b1, b2, b3, b4⟩ : ∃ b : ℕ, b ≤ a ∧ 1 ≤ x b ∧ x a - 5 ≤ x b ∧ (6 ≤ x a → b + 5 = a) := by
    by_cases q : 6 ≤ x a
    · have a5 : 5 ≤ a := by omega
      have l := k.lip (a - 5) 5
      rw [Nat.sub_add_cancel a5] at l
      exact ⟨a - 5, by omega, by omega, by omega, fun _ => by omega⟩
    · exact ⟨a, le_rfl, xa, by omega, fun h => absurd h q⟩
  have xba : x b ≤ x a := by have := (k.lip b (a - b)).1; rwa [Nat.add_sub_cancel' b1] at this
  have av0 : ∀ a, av 0 (kn x a) = x a := av0_kn x
  obtain ⟨B, hl, T1, B1, B2, B3, B4, B5, t1, t2, t3, t4, t5, t6, t7⟩ := first_wide (K := K) (Kf := Kf) (W := W) (I := I) P Rm hη hK hK₀ l3 lf k wK xa an n6 R.toNat (seenLost Ω (kSteps x N) m s) fun t q1 q2 q3 q4 q5 q6 => first t q1 q2 (q3.trans ea.symm) q4 q6 q5
  obtain ⟨T2, s1, s2, s3, s4, s5, s6, s7, s8⟩ := start_wide (c := c) (K := K) (Kf := Kf) (f := f) (W := W) (I := I) k wK b2 ((Nat.cast_le.2 b1).trans an) (s.mark.lost ∪ lostLine T1.B) R.toNat
  refine ⟨T1, T2, fun C => t7 C s ea, ⟨t4, t5, t6, by rw [t1]; change B.o + c.lam = B.a + c.lam; rw [B2], by rw [t1, ea]; exact B1, by rw [t1]; exact B3, t3⟩, ⟨s1, s2, ?_, ?_, s4⟩, fun lo => ?_⟩
  · rw [s3, ea, av0, av0]; have : (x a : ℝ) - 5 ≤ x b := by exact_mod_cast b3
    exact this
  · rw [s3, ea, av0, av0]; exact_mod_cast xba
  have x6 : 6 ≤ x a := by
    have : ¬ av 0 (s.B.Γ.p s.B.a) < c.n / 1048576 := fun h => lo ⟨p0, h⟩
    rw [ea, av0] at this
    exact_mod_cast n6.trans (not_lt.1 this)
  have b4 := b4 x6
  have R0 : (R.toNat : ℤ) = R := Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0 : ℝ) ≤ R))
  have ball1 : ∀ v ∈ ball R, -R ≤ v.1 ∧ v.1 ≤ R := fun v h => ⟨h.2.2.2.1, h.1⟩
  rw [R0] at B4 B5 s7 s8
  have on := B.o_lt
  have rowB : (B.Γ.p 0).2 = -(a : ℤ) := ((bare_row B3 B.a (by omega))).symm.trans (congrArg Prod.snd B1)
  have colB : (B.Γ.p 0).1 + B.o = x a := by rw [← B2]; exact ((bare_col B3 B.a (by omega))).symm.trans (congrArg Prod.fst B1)
  have rowS : (s.B.Γ.p 0).2 = -(a : ℤ) := ((bare_row ba3 s.B.a (by have := s.B.a_le; have := s.B.o_lt; omega))).symm.trans (congrArg Prod.snd ea)
  have rowT : (T2.B.Γ.p 0).2 = -(b : ℤ) := ((bare_row s6 T2.B.a (by have := T2.B.a_le; have := T2.B.o_lt; omega))).symm.trans (congrArg Prod.snd s3)
  have pk : ∀ j, j ≤ B.n → B.Γ.p j = ((B.Γ.p 0).1 + j, -(a : ℤ)) := fun j hj => by rw [bare_node B3 j hj, rowB]
  have aN : a + 2 ≤ N := by exact_mod_cast (by linarith : (a : ℝ) + 2 ≤ N)
  have inB : ∀ j, B.o ≤ j → j ≤ B.o + c.lam → B.Γ.p j ∈ ball R ∧ ∀ e, e < 6 → B.Γ.p j + U e ∈ ball R := fun j j1 j2 => by
    have q := pk j (by omega)
    have q1 : (B.Γ.p j).1 = (B.Γ.p 0).1 + j := congrArg Prod.fst q
    have q2 : (B.Γ.p j).2 = -(a : ℤ) := congrArg Prod.snd q
    refine ⟨row_ball (x := x) (a := a) (lam := c.lam) (n := c.n) (by omega) (by omega) an ln nn hR (by omega) (by omega) (by omega) (by omega), fun e e6 => ?_⟩
    have u1 : -1 ≤ (U e).1 ∧ (U e).1 ≤ 1 ∧ -1 ≤ (U e).2 ∧ (U e).2 ≤ 1 := by interval_cases e <;> decide
    have w1 : (B.Γ.p j + U e).1 = (B.Γ.p j).1 + (U e).1 := rfl
    have w2 : (B.Γ.p j + U e).2 = (B.Γ.p j).2 + (U e).2 := rfl
    exact row_ball (x := x) (a := a) (lam := c.lam) (n := c.n) (by omega) (by omega) an ln nn hR (by omega) (by omega) (by omega) (by omega)
  have mid : ∀ j, j < 3 * c.lam → B.rowStep j = ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0) := fun j hj => by
    refine Prod.ext ?_ rfl
    rw [row_pt B3 (by omega), rowB, colB]; push_cast; exact Prod.ext rfl (by simp only; ring)
  intro u hu
  have seen := moored_seen (end_K lo hu)
  have g := end_K lo hu
  obtain ⟨g1, ⟨g2, g3⟩, -, g4, -, g5⟩ := g
  rw [hΩ s p0] at g1
  have Fl := bare_beneath ba3 ba2 g1
  rw [rowS] at Fl
  have FB : FitsInZ (ball R) (kSteps x N) B u := beneath_fits B3 B2 (fun v hv => ⟨B4.trans (ball1 v hv).1, (ball1 v hv).2.trans B5⟩) Fl rowB.ge
  have hΩ1 : ∀ j, B.o ≤ j → j ≤ B.o + c.lam → B.Γ.p j ∈ {v | ∃ j, B.o ≤ j ∧ j ≤ B.o + c.lam ∧ v = B.Γ.p j} := fun j j1 j2 => ⟨j, j1, j2, rfl⟩
  have FS : FitsIn {v | ∃ j, B.o ≤ j ∧ j ≤ B.o + c.lam ∧ v = B.Γ.p j} (kSteps x N) B u := FB.strong (by rintro v ⟨j, j1, j2, rfl⟩; exact (inB j j1 j2).1) fun X d d6 h1 h2 q => by
    obtain ⟨j, j1, j2, rfl⟩ := h1
    obtain ⟨j', j1', j2', h2⟩ := h2
    have y := congrArg Prod.snd h2
    have y : (B.Γ.p j).2 + (U d).2 = (B.Γ.p j').2 := y
    rw [pk j (by omega), pk j' (by omega)] at y
    have y : -(a : ℤ) + (U d).2 = -(a : ℤ) := y
    have q := kSteps_dir _ (q (Win.stp (org (B.Γ.p j) d 0) d) (fine_iff.2 ⟨0, by norm_num, rfl⟩))
    interval_cases d <;> simp only [U] at y <;> first | omega | exact q rfl
  have up : ∃ d, (d = 1 ∨ d = 2) ∧ ∀ q ∈ fine (B.Γ.p B.o) d, q ∈ kSteps x N := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [← B2, B1]
    rcases k.step a' with h | h
    · exact ⟨1, Or.inl rfl, fun q hq => ⟨a', 1, by omega, by norm_num, Prod.ext (by change x (a' + 1) + 0 = x a'; omega) (by change -((a' + 1 : ℕ) : ℤ) + 1 = -(a' : ℤ); push_cast; ring), hq⟩⟩
    · exact ⟨2, Or.inr rfl, fun q hq => ⟨a', 2, by omega, by norm_num, Prod.ext (by change x (a' + 1) + -1 = x a'; omega) (by change -((a' + 1 : ℕ) : ℤ) + 1 = -(a' : ℤ); push_cast; ring), hq⟩⟩
  have inK : ∀ i, ∀ q ∈ kSteps x N, q ∈ (u.cuts (B.rowSteps i)).M := fun i q hq => (Cell.mem_cuts _ _).2 (Or.inl (g3 q hq))
  have high : ∀ i, i < 3 * c.lam → ∀ T ∈ (u.cuts (B.rowSteps i)).win (B.rowStep i), T.1.2 ≤ -3 * (a : ℤ) + 6 := fun i hi T hT => by
    rw [mid i hi] at hT
    have q : T.1.2 ≤ -((3 * a : ℕ) : ℤ) + 6 := (win_rows (by norm_num) hT).2
    push_cast at q; omega
  have away : ∀ i, i < 3 * c.lam → FarFrom m.e₀ ((u.cuts (B.rowSteps i)).win (B.rowStep i)) := fun i hi => by
    rw [e0]; exact far_low fun T hT => by have := high i hi T hT; omega
  have run := run_row (m := m) (fs := List.replicate (3 * c.lam) f₁) B3 FS hl hΩ1 B2 kSteps_dir (by simp) (fun i hi T hT e => away i hi m.e₀ (ends_self _) T e hT) fun i h => by
    have hi : i < 3 * c.lam := by simpa using h
    obtain ⟨A, C, j, l⟩ := row_wide B3 (Fl.mono rowB.ge) hl g4 (whole_k x N) kSteps_dir g3 inB up hi
    rw [List.getElem_replicate]; exact hm _ _ A C j l
  have Mo : ∀ i, i ≤ 3 * c.lam → Moored (u.cuts (B.rowSteps i)) (seenLost Ω (kSteps x N) m s) (3 * c.n) := fun i hi => by
    refine moored_cuts (B.rowSteps i) u (fun v hv => ?_) (fun j hj T hT => ?_) seen
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hv; change 0 < 6; norm_num
    · have hj' : j < i := by simpa [Board.rowSteps] using hj
      rw [rowSteps_take hj'.le, rowSteps_get hj] at hT
      have q := (clear_row B3 FS hl hΩ1 (by omega)).tri T hT
      rwa [Cell.cuts_U] at q
  have held : ∀ i, Cell.Held m.e₀ (u.cuts (B.rowSteps i)) := fun i => g2.mono (Cell.cuts_U _ _) fun y hy => (Cell.mem_cuts _ _).2 (Or.inl hy)
  have Fc : ∀ i, i ≤ 3 * c.lam → ∀ r, -(a : ℤ) < r → Beneath (ball R) (kSteps x N) r (u.cuts (B.rowSteps i)) := fun i hi r hr => (Fl.mono hr.le).cuts fun v hv => by
    obtain ⟨j, j1, rfl⟩ := List.mem_map.1 hv
    have j1 := List.mem_range.1 j1
    have q : (B.Γ.p (B.o + j / 3)).2 = -(a : ℤ) := congrArg Prod.snd (pk _ (by omega))
    refine ⟨_, 0, by norm_num, fine_iff.2 ⟨j % 3, Nat.mod_lt _ (by norm_num), rfl⟩, by rw [q]; exact hr, ?_⟩
    change (B.Γ.p (B.o + j / 3)).2 + 0 < r; rw [q]; omega
  refine ⟨B.rowSteps (3 * c.lam), List.replicate (3 * c.lam) f₁, _, _, run, by rw [List.map_replicate, List.prod_replicate]; exact hps, by rw [Cell.losts_length]; simp [Board.rowSteps], fun l hl' => ?_, Cell.cuts_U _ _, ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl'
    have hj' : j < 3 * c.lam := by rw [Cell.losts_length] at hj; simpa [Board.rowSteps] using hj
    rw [Cell.losts_get, rowSteps_take hj'.le, rowSteps_get]
    have o3 : B.o + j / 3 < B.o + c.lam := by omega
    have nx : B.Γ.p (B.o + j / 3) + U 0 = B.Γ.p (B.o + j / 3 + 1) := by rw [B.Γ.step _ (by omega), B3]; rfl
    refine ⟨start_end s1 ?_, by obtain ⟨T, hT, -⟩ := end_pt (u.cuts (B.rowSteps j)) (B.Γ.p (B.o + j / 3)) (d := 0) (r := j % 3) (by norm_num) (Nat.mod_lt _ (by norm_num)); exact ⟨T, Or.inr hT, by have q := (clear_row B3 FS hl hΩ1 hj').tri T hT; rwa [Cell.cuts_U] at q⟩⟩
    refine ⟨?_, ⟨(held j).lose (away j hj'), fun q hq => ⟨inK j q hq, ?_⟩⟩, fun h => absurd h (by rw [s2]; norm_num), (rows_coarse g4 j).lose _, fun ns => absurd s1 ns, ?_⟩
    · rw [hΩ T2 s2]
      refine beneath_fits (r := -(a : ℤ) + 5) s6 s5 (fun v hv => ⟨s7.trans (ball1 v hv).1, (ball1 v hv).2.trans s8⟩) ((Fc j hj'.le _ (by omega)).lose fun T hT => ?_) (by rw [rowT]; omega)
      have := high j hj' T hT; omega
    · rw [mid j hj']; exact keep_row k (by omega) aN (inK j) q hq
    · rw [s4]
      refine (moored_lose (opn_row B3 FS hl hΩ1 B2 kSteps_dir hj') (end_pt _ (B.Γ.p (B.o + j / 3)) (d := 0) (r := j % 3) (by norm_num) (Nat.mod_lt _ (by norm_num))) (Mo j hj'.le)).mono (Set.union_subset_union (fun y hy => hy.1) ?_)
      rintro y rfl
      rw [nx, t1]
      refine ⟨B.o + j / 3, if j % 3 = 0 then 1 else 2, ?_, ?_, ?_, ?_⟩
      · change B.a ≤ _; omega
      · change _ < B.o + c.lam; exact o3
      · split_ifs <;> simp
      · split_ifs <;> rfl
  · have rowG : ∀ j, j ≤ T1.B.n → (T1.B.Γ.p j).2 = -(a : ℤ) := by rw [t1]; exact fun j hj => congrArg Prod.snd (pk j hj)
    have aT : T1.B.a ≤ T1.B.n := by have := T1.B.a_le; have := T1.B.o_lt; omega
    refine Or.inl ⟨⟨?_, ⟨held _, inK _⟩, fun h => absurd h (by rw [t4]; norm_num), rows_coarse g4 _, fun _ i hi => absurd hi (by rw [t2]; omega), by rw [t3]; exact Mo _ le_rfl⟩, fun _ _ => ⟨fun j j1 j2 => ?_, ?_⟩⟩
    · rw [hΩ T1 t4, t1]; exact FB.go (fits_row B3 FB.strip hl (fun j j1 j2 => (inB j j1 j2).1) (by omega))
    · rw [rowG j (by have := T1.B.o_lt; omega), rowG _ aT]; omega
    · rw [hΩ T1 t4, rowG _ aT, t5]; exact Fc _ le_rfl _ (by push_cast; omega)

/-- **`BeginR` for THE fitting states** -/
theorem begin_end (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (ps0 : 0 < c.ps) (ps1 : c.ps < 1) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) (K5 : 5 ≤ c.K₂)
    (n6 : 6 ≤ c.n / 1048576) (hR : c.n + 2 ≤ (R : ℝ)) {N : ℕ} (hN : c.n ≤ N) (e0 : m.e₀ = ((0, 0), 1)) (hΩ : ∀ s, s.ph = 0 → Ω s = ball R) {f₁ : ℝ} (hm : ∀ z w A C j, LooksWideW A C j z w → m.Num z w f₁) (hps : (1 - f₁) ^ (3 * c.lam) = c.ps)
(first : ∀ s : State c K Kf (lawI c K Kf (lawF f c.n) x W I), s.start → s.ph = 0 → ∀ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), t.ph = 0 → ¬ t.start → t.B.Γ.p t.B.a = s.B.Γ.p s.B.a → t.mark.past.e = 0 → (∀ k, t.B.Γ.D k = 0) →
      t.mark.lost = seenLost Ω (kSteps x N) m s → I t.ph t.mark.past t.B t.mark.lost) : BeginR c K Kf (lawI c K Kf (lawF f c.n) x W I) m.ens (fitEnd Ω (kSteps x N) m) := by
  classical
  intro C s st p0
  obtain ⟨T1, T2, fr, ⟨-, -, t6, -⟩, ⟨s1, s2, s3, s4, -⟩, run⟩ := begin_core P Rm hη hK hK₀ l3 lf ps0 ps1 k wK K5 n6 hR hN e0 hΩ hm hps s st p0 (first s st p0)
  have two : ∀ j : Fin 7, (if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0) = (if j = 6 then c.ps else 0) + (if j = 0 then 1 - c.ps else 0) := fun j => by
    by_cases h : j = 6
    · subst h; simp
    · simp [h]
  have one : ∑ j : Fin 7, (if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0) = 1 := by
    rw [Finset.sum_congr rfl (fun j _ => two j), Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]; ring
  let D : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7) := ⟨fun _ j => if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0, fun _ j => if j = 6 then T1 else T2, fun _ j => by split_ifs <;> linarith, fun _ => one⟩
  have q6 : D.p s 6 = c.ps := show (if (6 : Fin 7) = 6 then c.ps else if (6 : Fin 7) = 0 then 1 - c.ps else 0) = c.ps from if_pos rfl
  have win : ∀ Wn : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Prop, Wn (D.next s 6) → c.ps ≤ (ruleOf D).chance Wn s := fun Wn hW => by
    unfold Coins.chance
    have q := Finset.single_le_sum (f := fun j => if Wn (D.next s j) then D.p s j else 0) (fun j _ => by split_ifs; exacts [D.p_nonneg s j, le_rfl]) (Finset.mem_univ (6 : Fin 7))
    simp only [if_pos hW] at q
    exact le_trans (le_of_eq q6.symm) q
  refine ⟨D, win (fun t => ¬ t.start) ?_, fun i => ?_, fun lo => ?_⟩
  · rw [show D.next s 6 = T1 from show (if (6 : Fin 7) = 6 then T1 else T2) = T1 from if_pos rfl]; exact t6
  · by_cases i6 : i = 6
    · left; subst i6; rw [show D.next s 6 = T1 from show (if (6 : Fin 7) = 6 then T1 else T2) = T1 from if_pos rfl]; exact fr D
    · right
      have e : D.next s i = T2 := show (if i = 6 then T1 else T2) = T2 from if_neg i6
      rw [e]; exact ⟨s1, s2, by linarith, s4⟩
  refine Ensemble.real_start (win := 6) ps0 ps1 q6 fun u hu => ?_
  obtain ⟨ws, fs, ls, v, r, e, -, a, -, b⟩ := run lo u hu
  refine ⟨ws, fs, ls, v, r, e, fun i i6 l hl => ?_, ?_⟩
  · rw [show D.next s i = T2 from show (if i = 6 then T1 else T2) = T2 from if_neg i6]; exact (a l hl).1
  · rw [show D.next s 6 = T1 from show (if (6 : Fin 7) = 6 then T1 else T2) = T1 from if_pos rfl]; exact b
end

end KagomeFront

#print axioms KagomeFront.begin_core
#print axioms KagomeFront.begin_end
