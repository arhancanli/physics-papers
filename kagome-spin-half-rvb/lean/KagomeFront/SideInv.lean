/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideClose

/-! # Lost points on the right side of the board (phase 6)

**`SideP x B y`**: `y` is an inner point of an edge with an end in `B.Right`, strictly on the left of `K'`.  `SideP.grow`: a loss keeps it (`Geo.grow`), `SideP.go`: so does a completed unit.  **`geo_new`**: the edge that is lost has an end on the right side of the NEW board; nothing but `Geo` is used.
**`side_out`**: when the step at the front, or the next one straight on, ends on `K'`, then `y` is outside of every circuit made of the arm and of `K'`.  No escape path is carried along. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ} {B t : Board} {y : ℤ × ℤ}

theorem base_row (b4 : ∀ i, i < B.a → B.Γ.D i = 4) : ∀ j : ℕ, j ≤ B.a → (B.Γ.p j).2 = (B.Γ.p 0).2 - j
  | 0, _ => by simp
  | j + 1, h => by
    have a := B.a_le
    have o := B.o_lt
    rw [B.Γ.step j (by omega), b4 j h, Prod.snd_add, base_row b4 j (by omega), show (u 4).2 = -1 from rfl]; push_cast; ring

theorem base_up (b4 : ∀ i, i < B.a → B.Γ.D i = 4) (pa : 0 ≤ (B.Γ.p B.a).2) : ∀ i, i ≤ B.a → 0 ≤ (B.Γ.p i).2 := fun i hi => by
  have a := base_row b4 i hi
  have b := base_row b4 B.a le_rfl
  omega

theorem Board.hung (F : B.Fine) (g5 : B.g = 5) (b4 : ∀ i, i < B.a → B.Γ.D i = 4) : Hung B.Γ where
  one := by have := B.o_lt; omega
  down := b4 0 B.a_pos
  top := fun i i1 i2 => by
    rcases Nat.lt_or_ge i B.a with h | h
    · have := base_row b4 i h.le; omega
    · have q := F.deep i h i2
      rw [g5, adv_five, adv_five] at q; omega
  bot := fun i hi => by
    have q := B.target i hi
    rw [g5, adv_five, adv_five] at q; omega

/-- **a lost point on the right side** -/
def SideP (x : ℕ → ℤ) (B : Board) (y : ℤ × ℤ) : Prop :=
  LeftY x y ∧ ∃ (X : ℤ × ℤ) (e : ℤ), B.Right (X + u e) ∧ (B.Γ.p B.n).2 ≤ X.2 ∧ X.2 ≤ (B.Γ.p 0).2 ∧ (y = third X (X + u e) 1 ∨ y = third X (X + u e) 2)

theorem SideP.zero (H : Hung B.Γ) (g5 : B.g = 5) (h : SideP x B y) : val B.Γ y = 0 ∧ OffP B.Γ y := by
  obtain ⟨-, X, e, ⟨y0, a1, o1, m, W, F⟩, r1, r2, h⟩ := h
  rw [g5] at F
  obtain ⟨k, rfl⟩ : ∃ k, y0 = k + 1 := ⟨y0 - 1, by have := B.a_pos; omega⟩
  have z := right_val H F (by have := B.o_lt; omega)
  have off : ∀ j, j ≤ B.n → B.Γ.p j ≠ X + u e := fun j hj => by
    have q := F.off m F.lt le_rfl j hj
    rwa [F.ends] at q
  have l := F.low m le_rfl
  have hh := F.high m le_rfl
  rw [adv_five, adv_five, F.ends] at l hh
  have q := edge_val H off ⟨r1, r2⟩ ⟨by omega, by omega⟩
  rcases h with rfl | rfl
  · exact ⟨by rw [third_one]; exact q.1.trans z, off_edge off le_rfl (by norm_num)⟩
  · exact ⟨by rw [third_two]; exact q.2.trans z, off_edge off (by norm_num) (by norm_num)⟩

theorem SideP.grow (h : SideP x B y) (gr : ∀ v, B.Right v → t.Right v) (e0 : t.Γ.p 0 = B.Γ.p 0) (en : (t.Γ.p t.n).2 = (B.Γ.p B.n).2) : SideP x t y := by
  obtain ⟨l, X, e, r, r1, r2, h⟩ := h
  exact ⟨l, X, e, gr _ r, by rw [en]; exact r1, by rw [e0]; exact r2, h⟩

theorem SideP.go (h : SideP x B y) {j : ℕ} (hj : B.o + j < B.n) : SideP x (B.go j hj) y :=
  h.grow (fun _ ⟨z, a, b, c⟩ => ⟨z, a, le_trans b (Nat.le_add_right _ _), c⟩) rfl rfl

/-- the same step seen from the other end of its edge -/
theorem stp_back (X : ℤ × ℤ) {d j : ℕ} (d6 : d < 6) (j3 : j < 3) : Win.stp (org X d j) d = Win.stp (org (X + U d) ((d + 3) % 6) (2 - j)) ((d + 3) % 6) := by
  obtain ⟨a, b⟩ := X
  interval_cases d <;> interval_cases j <;> simp [Win.stp, Win.org, Win.go, Win.U] <;> first | done | omega | (constructor <;> ring) | ring

theorem seed_in {M : Set Win.Step} {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {T : Tri} (h : Win.stp p d ∈ sides T) : InWin M p d T := by
  refine .seed T ?_ h
  obtain ⟨⟨a, b⟩, β⟩ := T
  obtain ⟨x, y⟩ := p
  have main : (a - x = -1 ∨ a - x = 0 ∨ a - x = 1) ∧ (b - y = -1 ∨ b - y = 0 ∨ b - y = 1) ∧ Win.stp (0, 0) d ∈ sides ((a - x, b - y), β) := by
    interval_cases d <;> cases β <;> simp [Win.stp, Win.go, Win.U, sides] at h ⊢ <;> omega
  obtain ⟨hi, hj, m⟩ := main
  change ((a - x, b - y), β) ∈ patch d
  rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;> rw [hi, hj] at m ⊢ <;> interval_cases d <;> cases β <;> revert m <;> decide

/-- **the lost edge has an end on the right side of the new board** -/
theorem geo_new {i : ℕ} (G : Geo B t i) : t.Right (B.beg i) ∨ t.Right (B.beg i + U (dir6 (B.Γ.D B.o))) := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have j3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
  obtain ⟨T, sT⟩ := some_side (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) _ d6
  by_contra c
  rw [not_or] at c
  by_cases ce : t.ChainEdge (B.beg i) (dir6 (B.Γ.D B.o))
  · have cut : Win.stp (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)) (dir6 (B.Γ.D B.o)) ∈ t.chainCut := by
      obtain ⟨k, k1, k2, h | h⟩ := ce
      · exact ⟨k, k1, k2, Or.inl (by rw [← h.1, ← h.2]; exact fine_iff.2 ⟨_, j3, rfl⟩)⟩
      · refine ⟨k, k1, k2, Or.inl ?_⟩
        have e : (dir6 (B.Γ.D B.o) + 3) % 6 = dir6 (t.Γ.D k) := by rw [h.2]; unfold dir6; omega
        have on := t.o_lt
        have e' : B.beg i + U (dir6 (B.Γ.D B.o)) = t.Γ.p k := by
          rw [h.1, h.2, ← u_dir6, t.Γ.step k (by omega), add_assoc, u_rev, add_zero]
        rw [stp_back _ d6 j3, e, e']
        exact fine_iff.2 ⟨2 - i % 3, by omega, rfl⟩
    obtain ⟨T', s', n'⟩ := G.kept _ cut
    exact n' (seed_in d6 s')
  · exact ((G.other _ _ d6 c.1 c.2 ce).2 (i % 3) j3).1 T (seed_in d6 sT) (seed_in d6 sT)

/-- the inner points of an edge from a node strictly on the left of `K'` to a node on the left of it or on it -/
theorem left_mix {a b : ℤ × ℤ} (la : LeftK x a) (ra : a.2 ≤ -2) (hb : b ∈ NearK x) {d : ℤ} (e : b = a + u d) {r : ℤ} (r1 : 1 ≤ r) (r2 : r ≤ 2) : LeftY x (third a b r) := by
  obtain ⟨b1, b2⟩ := hb
  have ur := u_row d
  obtain ⟨i, hi⟩ : ∃ i : ℕ, a.2 = -((i : ℤ) + 1) := ⟨(-a.2 - 1).toNat, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j : ℕ, b.2 = -((j : ℤ) + 1) := ⟨(-b.2 - 1).toNat, by omega⟩
  have l1 := la (i + 1) (by push_cast; omega)
  have l2 : b.1 ≤ x (j + 1) := by
    rcases b2 with h | ⟨m, h⟩
    · exact (h (j + 1) (by push_cast; omega)).le
    · have q := congrArg Prod.snd h
      unfold kn at q; dsimp only at q
      obtain rfl : m = j + 1 := by omega
      rw [h]; exact le_rfl
  have row : b.2 = a.2 + (u d).2 := by rw [e, Prod.snd_add]
  refine ⟨by unfold third; dsimp only; interval_cases r <;> omega, fun m hm => ?_⟩
  unfold third at hm ⊢
  dsimp only at hm ⊢
  rcases (show j = i ∨ j = i + 1 ∨ i = j + 1 by omega) with rfl | rfl | rfl
  · have k := (kf4 x (j + 1)).1
    obtain rfl : m = 3 * (j + 1) := by interval_cases r <;> omega
    rw [k]; interval_cases r <;> omega
  · obtain ⟨-, k1, k2, -⟩ := kf4 x (i + 1)
    interval_cases r
    · obtain rfl : m = 3 * (i + 1) + 1 := by omega
      rw [k1]; omega
    · obtain rfl : m = 3 * (i + 1) + 2 := by omega
      rw [k2]; omega
  · obtain ⟨-, k1, k2, -⟩ := kf4 x (j + 1)
    interval_cases r
    · obtain rfl : m = 3 * (j + 1) + 2 := by omega
      rw [k2]; omega
    · obtain rfl : m = 3 * (j + 1) + 1 := by omega
      rw [k1]; omega

/-- **a loss keeps the right points, and the new one is one of them** (first edge of a unit, or a second edge straight on) -/
theorem side_loss {i : ℕ} (G : Geo B t i) (H : Hung B.Γ) (e0 : t.Γ.p 0 = B.Γ.p 0) (en : (t.Γ.p t.n).2 = (B.Γ.p B.n).2) (i2 : B.o + i / 3 < B.n) (i6 : i < 6) (st : 3 ≤ i → B.Γ.D (B.o + 1) = B.Γ.D B.o) (la : LeftK x (B.Γ.p (B.o + i / 3))) (ra : (B.Γ.p (B.o + i / 3)).2 ≤ -2)
    (hb : B.Γ.p (B.o + i / 3 + 1) ∈ NearK x) {L : Set (ℤ × ℤ)} (old : ∀ y ∈ L, SideP x B y) : ∀ y ∈ L ∪ {lostPt B i}, SideP x t y := by
  rintro y (h | h)
  · exact (old y h).grow G.grow e0 en
  have h : y = lostPt B i := h
  have ob := B.o_lt
  have ap := B.a_pos
  have ao := B.a_le
  have dr : B.Γ.D (B.o + i / 3) = B.Γ.D B.o := by
    rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with q | q
    · rw [q, add_zero]
    · rw [q]; exact st (by omega)
  have bg : B.beg i = B.Γ.p (B.o + i / 3) := by
    unfold Board.beg
    rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with q | q
    · rw [q, if_pos rfl, add_zero, add_zero]
    · rw [q, if_neg (by norm_num)]; exact (B.Γ.step B.o ob).symm
  have se := B.Γ.step (B.o + i / 3) i2
  rw [dr] at se
  have rows : ∀ m, 1 ≤ m → m ≤ B.n → (t.Γ.p t.n).2 ≤ (B.Γ.p m).2 ∧ (B.Γ.p m).2 ≤ (t.Γ.p 0).2 := fun m m1 mn => by
    have a := H.top m m1 mn
    rw [en, e0]
    rcases Nat.lt_or_ge m B.n with q | q
    · have := H.bot m q; omega
    · obtain rfl : m = B.n := by omega
      omega
  obtain ⟨r, r1, r2, hr⟩ : ∃ r : ℤ, 1 ≤ r ∧ r ≤ 2 ∧ y = third (B.Γ.p (B.o + i / 3)) (B.Γ.p (B.o + i / 3 + 1)) r := by
    refine ⟨if i % 3 = 0 then 1 else 2, ?_, ?_, h⟩ <;> split_ifs <;> norm_num
  refine ⟨by rw [hr]; exact left_mix la ra hb se r1 r2, ?_⟩
  have g := geo_new G
  rw [bg, ← u_dir6, ← se] at g
  rcases g with g | g
  · have back : B.Γ.p (B.o + i / 3) = B.Γ.p (B.o + i / 3 + 1) + u (B.Γ.D B.o + 3) := by rw [se, add_assoc, u_rev, add_zero]
    refine ⟨_, B.Γ.D B.o + 3, by rw [← back]; exact g, (rows _ (by omega) i2).1, (rows _ (by omega) i2).2, ?_⟩
    rw [← back, hr, third_swap]
    interval_cases r
    · exact Or.inr (by norm_num)
    · exact Or.inl (by norm_num)
  · refine ⟨_, B.Γ.D B.o, by rw [← se]; exact g, (rows _ (by omega) i2.le).1, (rows _ (by omega) i2.le).2, ?_⟩
    rw [← se, hr]
    interval_cases r
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem plan_dir (g5 : B.g = 5) : ∀ m i : ℕ, B.o ≤ i → i + m + 1 = B.n → 5 ≤ B.Γ.D i
  | 0, i, _, h => by rw [B.last i h, g5]
  | m + 1, i, oi, h => by
    have a := plan_dir g5 m (i + 1) (by omega) (by omega)
    rcases B.right i oi (by omega) with q | q <;> omega

theorem plan_fall {i₀ : ℕ} (o1 : B.o ≤ i₀) : ∀ m : ℕ, i₀ + m < B.n → B.Γ.D (i₀ + m) ≤ B.Γ.D i₀
  | 0, _ => le_rfl
  | m + 1, h => by
    have a := plan_fall o1 m (by omega)
    rcases B.right (i₀ + m) (by omega) (by omega) with q | q <;> rw [← add_assoc] <;> omega

/-- **the closing by an edge of the plan**: the point is outside -/
theorem side_out (k : KLine x w) (P : SideP x B y) (F : B.Fine) (g5 : B.g = 5) (b4 : ∀ i, i < B.a → B.Γ.D i = 4) (pa : 0 ≤ (B.Γ.p B.a).2) {A : Past} (last : A.p A.e = B.Γ.p B.a) (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (mo : MemOut x A) {i₀ : ℕ} (i1 : B.o ≤ i₀) (i2 : i₀ < B.n)
    (apart : ∀ i, i ≤ A.e → ∀ j, B.a < j → j ≤ i₀ → A.p i ≠ B.Γ.p j) (left : ∀ j, B.a ≤ j → j ≤ i₀ → LeftK x (B.Γ.p j)) {b : ℕ} (vb : B.Γ.p (i₀ + 1) = kn x b) (d7 : B.Γ.D i₀ ≤ 7) {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ}
    (S : Surrounds (fineCut (cutBy x (A.arm (B.upTo i₀ i1 i2) (B.Γ.p (i₀ + 1))) (A.len (B.upTo i₀ i1 i2)))) ∅ n M q) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  have H := Board.hung F g5 b4
  obtain ⟨v, off⟩ := P.zero H g5
  have al := F.a_lt
  have sum := mid_sum k P.1 (a := B.a) (j₀ := i₀ + 1) (by omega) i2 (base_up b4 pa) (by rw [vb]; exact rk_kn x b) (fun i h1 h2 => by
    have a := plan_dir g5 (B.n - i - 1) i (by omega) (by omega)
    have c := plan_fall i1 (i - i₀) (by omega)
    rw [show i₀ + (i - i₀) = i by omega] at c
    exact ⟨a, by omega⟩) v
  rw [show i₀ + 1 - B.a = (i₀ - B.a) + 1 by omega, sum_range_succ, show B.a + (i₀ - B.a) = i₀ by omega] at sum
  exact close_arm k P.1 last nb mo (B := B) (B' := B.upTo i₀ i1 i2) rfl (fun _ _ _ => rfl) (by change B.a < i₀; omega) i2.le apart left (B.Γ.step i₀ i2) vb sum (fun i _ h2 => off i (by change i < i₀ at h2; omega)) (off i₀ i2) S

end KagomeFront

#print axioms KagomeFront.geo_new
#print axioms KagomeFront.side_out
#print axioms KagomeFront.side_loss
