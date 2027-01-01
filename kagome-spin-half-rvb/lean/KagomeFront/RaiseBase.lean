/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseOne
import KagomeFront.TurnedReady

/-! # The straight boards of the raises to 1, 2, 3, 5, with a free choice of the base path

`Walk.pre`: the base path is prolonged backwards by any edges `e_0, .., e_(L-1)` on which `A_g` grows by 1 and `A_(g+1)` does not fall (`PreP`); `Board.turn_pre`: the new board is there and is `Fine`.  `Board.turn_col`: raise 0 to 1, the base path is the column `x = x_A` below `A`.
`Up.of_turn`: such a board satisfies `Up` with `c = 0`, if the last corner is not the new front. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- `L` edges before the path `w`: nodes `q`, directions `e` -/
structure PreP {n : ℕ} (w : Walk n) (g : ℤ) (L : ℕ) (q : ℕ → ℤ × ℤ) (e : ℕ → ℤ) : Prop where
  L1 : 1 ≤ L
  step : ∀ i, i < L → q (i + 1) = q i + u (e i)
  last : q L = w.p 0
  up : ∀ i, i < L → advance g (u (e i)) = 1
  up' : ∀ i, i < L → 0 ≤ advance (g + 1) (u (e i))
  turn : ∀ i, i + 1 < L → -2 ≤ e (i + 1) - e i ∧ e (i + 1) - e i ≤ 2
  join : -2 ≤ w.D 0 - e (L - 1) ∧ w.D 0 - e (L - 1) ≤ 2

theorem PreP.adv {n : ℕ} {w : Walk n} {g : ℤ} {L : ℕ} {q : ℕ → ℤ × ℤ} {e : ℕ → ℤ} (h : PreP w g L q e) : ∀ m i, i + m = L → advance g (q i) = advance g (w.p 0) - m
  | 0, i, hi => by rw [show i = L by omega, h.last]; simp
  | m + 1, i, hi => by
    have a := h.adv m (i + 1) (by omega)
    rw [h.step i (by omega), advance_add, h.up i (by omega)] at a
    push_cast; omega

/-- edges with given directions before a node -/
theorem exists_pre (P : ℤ × ℤ) (e : ℕ → ℤ) : ∀ L : ℕ, ∃ q : ℕ → ℤ × ℤ, q L = P ∧ ∀ i, i < L → q (i + 1) = q i + u (e i) := by
  intro L
  induction L generalizing P with
  | zero => exact ⟨fun _ => P, rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ L ih =>
    obtain ⟨q, q1, q2⟩ := ih (P + u (e L + 3))
    refine ⟨fun i => if i ≤ L then q i else P, if_neg (by omega), fun i hi => ?_⟩
    change (if i + 1 ≤ L then q (i + 1) else P) = (if i ≤ L then q i else P) + u (e i)
    rw [if_pos (show i ≤ L by omega)]
    rcases Nat.lt_or_ge i L with c | c
    · rw [if_pos (by omega)]; exact q2 i c
    · obtain rfl : i = L := by omega
      rw [if_neg (by omega), q1]; exact (u_opp (by omega)).symm

def Walk.pre {n : ℕ} (w : Walk n) {g : ℤ} {L : ℕ} {q : ℕ → ℤ × ℤ} {e : ℕ → ℤ} (h : PreP w g L q e) (A : ℕ) (hA : A ≤ n) (a1 : 1 ≤ A) (low : ∀ i, i ≤ n → advance g (w.p 0) ≤ advance g (w.p i)) : Walk (L + A) where
  p i := if i < L then q i else w.p (i - L)
  D i := if i < L then e i else w.D (i - L)
  step i hi := by
    rcases Nat.lt_or_ge i L with c | c
    · rw [if_pos c, if_pos c, ← h.step i c]
      rcases Nat.lt_or_ge (i + 1) L with c' | c'
      · rw [if_pos c']
      · have e1 : L = i + 1 := by omega
        rw [if_neg (by omega), show i + 1 - L = 0 by omega, ← h.last, ← e1]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show i + 1 - L = i - L + 1 by omega]; exact w.step (i - L) (by omega)
  simple i j hij hj := by
    rcases Nat.lt_or_ge j L with c | c
    · rw [if_pos (by omega), if_pos c]; intro e1
      have h1 := h.adv (L - i) i (by omega)
      have h2 := h.adv (L - j) j (by omega)
      rw [e1] at h1; omega
    · rcases Nat.lt_or_ge i L with c' | c'
      · rw [if_pos c', if_neg (by omega)]; intro e1
        have h1 := h.adv (L - i) i (by omega)
        rw [e1] at h1
        have := low (j - L) (by omega)
        omega
      · rw [if_neg (by omega), if_neg (by omega)]; exact w.simple _ _ (by omega) (by omega)
  turn i hi := by
    rcases Nat.lt_or_ge (i + 1) L with c | c
    · rw [if_pos c, if_pos (by omega)]; exact h.turn i c
    · rcases Nat.lt_or_ge i L with c' | c'
      · have j := h.join
        rw [if_neg (by omega), if_pos c', show i + 1 - L = 0 by omega, show i = L - 1 by omega]; exact j
      · rw [if_neg (by omega), if_neg (by omega), show i + 1 - L = i - L + 1 by omega]; exact w.turn (i - L) (by omega)

section
variable (B : Board) {L : ℕ} {q : ℕ → ℤ × ℤ} {e : ℕ → ℤ}

/-- the prolonged base path -/
def Board.preW (h : PreP B.Γ B.g L q e) : Walk (L + B.a) := B.Γ.pre h B.a (B.a_le.trans B.o_lt.le) B.a_pos B.base

theorem Board.preW_lo (h : PreP B.Γ B.g L q e) {i : ℕ} (hi : i < L) : (B.preW h).p i = q i ∧ (B.preW h).D i = e i := ⟨if_pos hi, if_pos hi⟩
theorem Board.preW_hi (h : PreP B.Γ B.g L q e) (j : ℕ) : (B.preW h).p (L + j) = B.Γ.p j ∧ (B.preW h).D (L + j) = B.Γ.D j := by
  constructor
  · change (if L + j < L then _ else B.Γ.p (L + j - L)) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]
  · change (if L + j < L then _ else B.Γ.D (L + j - L)) = _
    rw [if_neg (by omega), Nat.add_sub_cancel_left]

/-- **the board with the prolonged base path** (1 to 2, 2 to 3, 4 to 5); as `turn_long_fine`, with free edges -/
theorem Board.turn_pre (F : B.Fine) {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n) (gz : B.Γ.D z = B.g) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1)
    (h : PreP B.Γ B.g L q e) (rise : ∀ i, i < B.a → 0 ≤ advance (B.g + 1) (u (B.Γ.D i))) (dp : ∀ i, i ≤ B.n → advance (B.g + 1) (q 0) + 1 ≤ advance (B.g + 1) (B.Γ.p i))
    (s2 : ∀ i t : ℕ, i < B.a → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1)) (s3 : ∀ i t : ℕ, B.a ≤ i → i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1))
    (tips : ∀ k t : ℕ, B.a ≤ k → k + 1 < z → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p z + ku t (B.g + 1)) {M : ℕ} (hM : B.n + 8 ≤ M) :
    ∃ T : B.Turn (B.preW h) B.a (z - B.a) M, T.board.Fine := by
  have ao := F.a_lt; have a1 := B.a_pos; have on := B.o_lt; have L1 := h.L1
  have ez : B.a + (z - B.a) = z := by omega
  have pn : ∀ i, i < L → (B.preW h).p i = q i := fun i hi => (B.preW_lo h hi).1
  have po : ∀ j, (B.preW h).p (L + j) = B.Γ.p j := fun j => (B.preW_hi h j).1
  have Dn : ∀ i, i < L → (B.preW h).D i = e i := fun i hi => (B.preW_lo h hi).2
  have Do : ∀ j, (B.preW h).D (L + j) = B.Γ.D j := fun j => (B.preW_hi h j).2
  have cut : ∀ i, i < L + B.a → i < L ∨ ∃ j, j < B.a ∧ i = L + j := fun i hi => by
    rcases Nat.lt_or_ge i L with q | q
    · exact Or.inl q
    · exact Or.inr ⟨i - L, by omega, by omega⟩
  have low : ∀ i, i < L → advance B.g ((B.preW h).p i) < advance B.g (B.Γ.p 0) := fun i hi => by
    rw [pn i hi, h.adv (L - i) i (by omega)]; omega
  have st : ∀ i, i ≤ B.n → advance (B.g + 1) ((B.preW h).p 0) + 1 ≤ advance (B.g + 1) (B.Γ.p i) := fun i hi => by
    rw [pn 0 (by omega)]; exact dp i hi
  have up : ∀ i, i < L + B.a → 0 ≤ advance (B.g + 1) (u ((B.preW h).D i)) := fun i hi => by
    rcases cut i hi with q | ⟨j, j1, rfl⟩
    · rw [Dn i q]; exact h.up' i q
    · rw [Do]; exact rise j j1
  have T : B.Turn (B.preW h) B.a (z - B.a) M := by
    refine ⟨⟨by omega, by omega, by omega, po B.a, ?_, ?_, ?_, ?_, ?_⟩, ao.le, by omega, by omega, by omega, fun h => ?_, ?_, ?_, ?_, ?_⟩
    · have := B.Γ.turn (B.a - 1) (by omega)
      rw [show B.a - 1 + 1 = B.a by omega] at this
      rw [show L + B.a - 1 = L + (B.a - 1) by omega, Do]; exact this
    · rw [ez]; omega
    · intro i j hi hj
      rcases cut i hi with q | ⟨i', i1, rfl⟩
      · intro e; have l := low i q; rw [e] at l; have := B.base (B.a + j) (by omega); omega
      · rw [po]; exact B.Γ.simple _ _ (by omega) (by omega)
    · intro i t hi ht
      rw [ez]
      rcases cut i hi with q | ⟨i', i1, rfl⟩
      · intro e; have l := low i q; rw [e, advance_side] at l; have := B.base z (by omega); omega
      · rw [po]; exact s2 i' t i1 ht
    · intro j t hj ht; rw [ez]; exact s3 (B.a + j) t (by omega) (by omega) ht
    · rw [ez] at h ⊢; exact z4 h
    · intro i hi
      have := (B.preW h).rising (j := B.g + 1) up i 0 (by omega)
      rwa [Nat.zero_add] at this
    · intro i hi
      have := (B.preW h).rising (j := B.g + 1) up (L + B.a - i) i (by omega)
      rwa [show i + (L + B.a - i) = L + B.a by omega] at this
    · intro j hj; have := st (B.a + j) (by omega); omega
    · exact B.far_of z2 (by omega) (by omega) _
  refine ⟨T, Board.Turn.fine F T le_rfl ao (by rw [ez]; exact gz) (by rw [ez]; exact b1) (by rw [ez]; exact b2) hM (fun j hj => st _ (by omega)) (fun k t k1 k2 => ?_) (fun i k hi k1 k2 tu => ?_) (fun i hi _ => ?_)⟩
  · rw [ez] at k2 ⊢; exact tips k t k1 k2
  · rcases cut i hi with q | ⟨i', i1, rfl⟩
    · intro e
      have l := low i q
      have q1 : advance B.g (B.Γ.fin k) = advance B.g (B.Γ.p (k + 1)) + adv B.g (ux (B.Γ.D k)) (uy (B.Γ.D k)) := advance_add _ _ _
      have q2 := adv_ge B.g (B.Γ.D k)
      have q3 := F.deep (k + 1) (by omega) (by omega)
      rw [e] at l; omega
    · rw [po]; exact F.ends_ k k1 (by omega) tu i' (by omega)
  · rw [ez]
    rcases cut i hi with q | ⟨i', i1, rfl⟩
    · intro e; have l := low i q; rw [e] at l; have := B.base (z + 1) (by omega); omega
    · rw [po]; exact B.Γ.simple _ _ (by omega) (by omega)

/-- the column below `P`, `r` edges upwards -/
def colW (P : ℤ × ℤ) (r : ℕ) : Walk r where
  p i := (P.1, P.2 - ((r : ℤ) - i))
  D _ := 1
  step i _ := by rw [uOne]; exact Prod.ext (by simp) (by push_cast; simp; ring)
  simple i j hij _ := fun e => by have := congrArg Prod.snd e; dsimp only at this; omega
  turn _ _ := by norm_num

/-- **raise 0 to 1: the board with the column `x = x_A`** -/
theorem Board.turn_col (F : B.Fine) (g0 : B.g = 0) (str : ∀ i, i < B.a → B.Γ.D i = 0) (rows : ∀ i, B.a ≤ i → i ≤ B.n → (B.Γ.p B.a).2 ≤ (B.Γ.p i).2) (Da : 0 ≤ B.Γ.D B.a ∧ B.Γ.D B.a ≤ 2)
    {z : ℕ} (z1 : B.o ≤ z) (z2 : z < B.n) (gz : B.Γ.D z = B.g) (z4 : B.o < z → B.Γ.D (z - 1) = B.g + 1) (b1 : B.g ≤ B.Γ.D (z - 1)) (b2 : B.Γ.D (z - 1) ≤ B.g + 1)
    (s3 : ∀ i t : ℕ, B.a ≤ i → i < z → 1 ≤ t → B.Γ.p i ≠ B.Γ.p z + ku t (B.g + 1))
    (tips : ∀ k t : ℕ, B.a ≤ k → k + 1 < z → B.Γ.D (k + 1) ≠ B.Γ.D k → 1 ≤ t → B.Γ.fin k ≠ B.Γ.p z + ku t (B.g + 1)) {r M : ℕ} (hr : B.n + 1 ≤ r) (hM : B.n + 8 ≤ M) :
    ∃ T : B.Turn (colW (B.Γ.p B.a) r) B.a (z - B.a) M, T.board.Fine := by
  have ao := F.a_lt; have a1 := B.a_pos; have on := B.o_lt
  have g1 : B.g + 1 = 1 := by rw [g0]; rfl
  have ez : B.a + (z - B.a) = z := by omega
  have cp : ∀ i, (colW (B.Γ.p B.a) r).p i = ((B.Γ.p B.a).1, (B.Γ.p B.a).2 - ((r : ℤ) - i)) := fun i => rfl
  have cD : ∀ i, (colW (B.Γ.p B.a) r).D i = 1 := fun i => rfl
  have lo : ∀ i : ℕ, i < r → ∀ v : ℤ × ℤ, (B.Γ.p B.a).2 ≤ v.2 → (colW (B.Γ.p B.a) r).p i ≠ v := fun i hi v hv e => by
    rw [cp] at e; have := congrArg Prod.snd e; dsimp only at this; have : (i : ℤ) < r := by exact_mod_cast hi
    omega
  have deep : ∀ j, j ≤ z - B.a → advance (B.g + 1) ((colW (B.Γ.p B.a) r).p 0) + 1 ≤ advance (B.g + 1) (B.Γ.p (B.a + j)) := fun j hj => by
    have l := (B.Γ.lip 1 B.a j (by omega)).1
    rw [(adv_xy (B.Γ.p B.a)).2.1] at l
    rw [g1, cp, (adv_xy _).2.1]; dsimp only; push_cast; omega
  have T : B.Turn (colW (B.Γ.p B.a) r) B.a (z - B.a) M := by
    refine ⟨⟨by omega, by omega, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, ao.le, by omega, by omega, by omega, fun h => ?_, ?_, ?_, ?_, ?_⟩
    · rw [cp]; exact Prod.ext rfl (by simp)
    · rw [cD]; omega
    · rw [ez]; omega
    · intro i j hi hj; exact lo i hi _ (rows _ (by omega) (by omega))
    · intro i t hi ht
      rw [ez]; refine lo i hi _ ?_
      have h1 := rows z (by omega) (by omega)
      rw [g1]; unfold ku; rw [Prod.snd_add]
      have : uy 1 = 1 := congrArg Prod.snd uOne
      dsimp only; rw [this]; omega
    · intro j t hj ht; rw [ez]; exact s3 (B.a + j) t (by omega) (by omega) ht
    · rw [ez] at h ⊢; exact z4 h
    · intro i hi; rw [g1, cp, cp, (adv_xy _).2.1, (adv_xy _).2.1]; dsimp only; push_cast; omega
    · intro i hi
      have hi' : (i : ℤ) ≤ r := by exact_mod_cast hi
      rw [g1, cp, cp, (adv_xy _).2.1, (adv_xy _).2.1]
      dsimp only
      omega
    · intro j hj; have := deep j hj; omega
    · exact B.far_of z2 (by omega) (by omega) _
  refine ⟨T, Board.Turn.fine F T le_rfl ao (by rw [ez]; exact gz) (by rw [ez]; exact b1) (by rw [ez]; exact b2) hM deep (fun k t k1 k2 => ?_) (fun i k hi k1 k2 tu e => ?_) (fun i hi _ => ?_)⟩
  · rw [ez] at k2 ⊢; exact tips k t k1 k2
  · rw [cp] at e
    have h1 := rows (k + 1) (by omega) (by omega)
    have hi' : (i : ℤ) < r := by exact_mod_cast hi
    have n1 : B.Γ.p (k + 1) ≠ B.Γ.p B.a := (B.Γ.simple B.a (k + 1) (by omega) (by omega)).symm
    have n2 : B.Γ.p (k + 1) ≠ B.Γ.p (B.a - 1) := (B.Γ.simple (B.a - 1) (k + 1) (by omega) (by omega)).symm
    have s0 := B.Γ.step (B.a - 1) (by omega)
    rw [show B.a - 1 + 1 = B.a by omega, str _ (by omega), uZero] at s0
    have q1 := congrArg Prod.fst e; have q2 := congrArg Prod.snd e
    have r1 := congrArg Prod.fst s0; have r2 := congrArg Prod.snd s0
    have m1 : ¬ ((B.Γ.p (k + 1)).1 = (B.Γ.p B.a).1 ∧ (B.Γ.p (k + 1)).2 = (B.Γ.p B.a).2) := fun ⟨a, b⟩ => n1 (Prod.ext a b)
    have m2 : ¬ ((B.Γ.p (k + 1)).1 = (B.Γ.p (B.a - 1)).1 ∧ (B.Γ.p (k + 1)).2 = (B.Γ.p (B.a - 1)).2) := fun ⟨a, b⟩ => n2 (Prod.ext a b)
    change _ = (B.Γ.p (k + 1) + u (B.Γ.D k)).1 at q1
    change _ = (B.Γ.p (k + 1) + u (B.Γ.D k)).2 at q2
    rw [Prod.fst_add] at q1 r1; rw [Prod.snd_add] at q2 r2
    dsimp only at q1 q2 r1 r2
    rcases uBox (B.Γ.D k) with h | h | h | h | h | h <;> rw [h] at q1 q2 <;> dsimp only at q1 q2 <;> omega
  · rw [ez]; exact lo i hi _ (rows _ (by omega) (by omega))

end

/-- **a straight board satisfies `Up`** if the last corner is not the new front (`st`) -/
theorem Up.of_turn {B B₁ : Board} {A z M : ℕ} {b : Walk A} (T : B₁.Turn b B.a (z - B.a) M) (hp : ∀ i, B₁.Γ.p i = B.Γ.p i) (hD : ∀ i, B₁.Γ.D i = B.Γ.D i) (hg : B₁.g = B.g) (F : B.Fine) (af : B.a < B₁.o) (fo : B₁.o ≤ B.o) (oo : B.o ≤ B₁.o + 1)
    (fz : B₁.o ≤ z) (zn : z + 3 ≤ B.n) (fzo : B₁.o < z → B.o = B₁.o) (zg : ∀ k, z ≤ k → k < B.n → B.Γ.D k = B.g) (lo : B.g ≤ B.Γ.D (z - 1)) (up : B.Γ.D (z - 1) ≤ B.g + 1) (corner : B₁.o < z → B.Γ.D (z - 1) = B.g + 1)
    (atF : B.o = z → B.Γ.D (z - 1) = B.g + 1) (st : B₁.o = z → B.Γ.D (z - 1) = B.g) (M2 : 2 ≤ M) (ray : ∀ s, s ≤ 2 → ∀ i, i < z + s → ∀ t : ℕ, 1 ≤ t → B.Γ.p i ≠ B.Γ.p (z + s) + ku t (B.g + 1)) :
    Up B T.board B₁.o z 0 (A + (z - B.a)) := by
  have late : ∀ s, s ≤ 2 → ∀ j, j ≤ B.n → ∀ t : ℕ, 1 ≤ t → B.Γ.p j ≠ B.Γ.p (z + s) + ku t (B.g + 1) := fun s hs j hj t ht => by
    rcases Nat.lt_or_ge j (z + s) with q | q
    · exact ray s hs j q t ht
    · intro e
      have h1 := (B.Γ.ray_adv (g := B.g) (z + s) (j - (z + s)) (by omega) (fun k a b => zg k (by omega) (by omega))).1
      rw [show z + s + (j - (z + s)) = j by omega] at h1
      have h2 := advance_side B.g (B.Γ.p (z + s)) t
      rw [← e, h1] at h2
      obtain rfl : j = z + s := by omega
      have h3 := (adv_ku_self (B.g + 1) (B.Γ.p (z + s)) t).1
      rw [← e] at h3; omega
  have ez : B.a + (z - B.a) = z := by omega
  have k1 : ∀ P : ℤ × ℤ, P + ku 1 (B.g + 1) = P + u (B.g + 1) := fun P => by have := ku_succ 0 (B.g + 1) P; rw [ku_zero] at this; exact this.symm
  refine ⟨by change B₁.g + 1 = _; rw [hg], F.deep, af, fo, oo, fz, zn, fzo, rfl, rfl, by change A + (z - B.a) + 2 ≤ A + (z - B.a) + M; omega, fun j hj => (T.mid hj).trans (hp _), fun j hj => (T.midD hj).trans (hD _), zg, lo, up, corner, atF, Or.inr ⟨rfl, st⟩, ?_, fun i _ _ => ?_, fun i i1 _ j hj => ?_, fun s hs j hj => ?_⟩
  · have := T.rayD 0; rw [Nat.add_zero] at this; change (T.sp.walk M).D _ = _; rw [this, hg]; push_cast; ring
  · change (T.sp.walk M).D _ = _; rw [T.rayD, hg]
  · change _ ≠ (T.sp.walk M).p _
    rw [T.ray, ez, hp, hg]; exact late 0 (by omega) j hj i i1
  · rw [← k1]; exact late s hs j hj 1 le_rfl

end KagomeFront

#print axioms KagomeFront.Board.turn_pre
#print axioms KagomeFront.Board.turn_col
#print axioms KagomeFront.Up.of_turn
