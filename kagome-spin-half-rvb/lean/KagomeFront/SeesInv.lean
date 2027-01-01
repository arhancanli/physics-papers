/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseSum
import KagomeFront.InvE
import KagomeFront.SixField

/-! # Phase 6: the recorded points stay outside, and the invariant survives a unit

**`hang_out`**: `Hold6.out`, for every beginning of the new chain.  The chain is strictly left of `K'`, so the arm hangs at `p a` (`arm_hang`).  **`touch_out`**: the closing by the first or the second edge (`close_sum`, `touch_dir`).
In both a recorded point is far (`far_out`), or `NoCurve`, or on the left (`PtLeft`) and hanging or below the target line.  **`inv6_loss`, `inv6_go`**: `InvW` after a loss and after a completed unit in phase 6. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

variable {x : ℕ → ℤ} {w : ℤ} {n : ℝ} {A : Past} {B t : Board} {L : Set (ℤ × ℤ)}

theorem far_out {y : ℤ × ℤ} (h : PtFar n y) {cut : ℤ × ℤ → ℤ × ℤ → Prop} {M : ℕ} {q : ℕ → ℤ × ℤ} (S : Surrounds cut ∅ (3 * n) M q) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  obtain ⟨j, hj⟩ := h
  have lt : ∀ i, i ≤ M → advance j (q i) < advance j y := fun i hi => by
    have q := (S.size i hi j).trans_lt hj; unfold av at q; exact_mod_cast q
  exact ⟨wind_far (fun i hi => (S.edge i hi).1) S.closed lt, fun i hi e => by have := lt i hi; rw [e] at this; exact lt_irrefl _ this⟩

theorem deep_of {f : ℤ × ℤ} (hn : 73 * 1048576 ≤ n) (dp : n / 1048576 ≤ av 5 f) : f.2 ≤ -73 := by
  have q : (73 : ℝ) ≤ av 5 f := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) dp
  unfold av at q
  have q : (73 : ℤ) ≤ advance 5 f := by exact_mod_cast q
  rw [advFive] at q; omega

theorem late_of {v f : ℤ × ℤ} (hn : 73 * 1048576 ≤ n) (dp : n / 1048576 ≤ av 5 f) (hv : v ∈ NearK x) (h : v.2 ≤ f.2 + 3) : LateZ x n v := by
  refine Or.inr ⟨?_, hv⟩
  unfold av at dp ⊢
  rw [advFive] at dp ⊢
  have h' : (v.2 : ℝ) ≤ f.2 + 3 := by exact_mod_cast h
  push_cast at dp ⊢
  have e : n / 1048576 = 2 * (n / 2097152) := by ring
  have e2 : (3 : ℝ) ≤ n / 2097152 := by rw [le_div_iff₀ (by norm_num)]; linarith
  linarith

/-- what is used of the memory -/
structure MemG (x : ℕ → ℤ) (A : Past) : Prop where
  foot : ∃ a : ℕ, 1 ≤ a ∧ A.p 0 = kn x a
  nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))
  mz : ∀ i, i ≤ A.e → (0 ≤ (A.p i).2 → 0 ≤ (A.p i).1 + (A.p i).2) ∧ ((A.p i).2 < 0 → 0 ≤ (A.p i).1)
  memR : ∀ i, 1 ≤ i → i ≤ A.e → NodeRight x (A.p i)
  mo : MemOut x A
  memS : ∀ i j, i < j → j ≤ A.e → A.p i ≠ A.p j
  e1 : 1 ≤ A.e

theorem memG_of {n' : ℝ} {tag : ℕ → ℕ} (Fi : A.Fits x n' B tag) (inv : InvW x n 6 A B L) (mS : ∀ i j, i < j → j ≤ A.e → A.p i ≠ A.p j) : MemG x A := by
  refine ⟨Fi.foot, fun i hi => (Fi.step i hi).1, fun i hi => ?_, inv.memR (by norm_num), inv.memO (by norm_num), mS, ?_⟩
  swap
  · by_contra c
    obtain ⟨a, a1, e⟩ := Fi.foot
    have q := (inv.col (by norm_num)).2
    rw [← Fi.last, show A.e = 0 by omega, e] at q
    have q : (1 : ℤ) ≤ -(a : ℤ) := q
    omega
  have tg := inv.tags (by norm_num) i hi
  obtain ⟨b1, b2⟩ := (Fi.sec i hi).2.1 (by omega)
  have c : A.t i = 0 ∨ A.t i = 1 ∨ A.t i = 2 := by omega
  rcases c with c | c | c <;> rw [c] at b1 b2 <;> simp [advance, adv] at b1 b2 <;> constructor <;> intro _ <;> omega

theorem MemG.ne (G : MemG x A) {v : ℤ × ℤ} (l : LeftK x v) (r : v.2 ≤ 0) : ∀ i, i ≤ A.e → A.p i ≠ v := by
  intro i hi e
  rcases Nat.eq_zero_or_pos i with h | h
  · obtain ⟨a, -, e'⟩ := G.foot
    rw [← e, h, e'] at l; exact not_left x a l
  · have a := G.memR i h hi (-v.2).toNat (by rw [e]; omega)
    have b := l (-v.2).toNat (by omega)
    rw [e] at a; omega

/-- (see the statement) -/
theorem lostM (inv : InvW x n 6 A B L) : ∀ y ∈ L, PtFar n y ∨ NoCurve x n A B y ∨ PtLeftM A x y ∧ (HangR 6 B y ∨ 6 = 6 ∧ y.2 < 3 * (B.Γ.p B.n).2) := fun y hy => by
  rcases inv.lostL (by norm_num) y hy with h | h | ⟨l, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨by first | exact Or.inl l | exact l, h⟩)

/-- **the field `out` of `Hold6`** -/
theorem hang_out (k : KLine x w) (G : MemG x A) (inv : InvW x n 6 A t L) (g5 : t.g = 5) (last : A.p A.e = t.Γ.p t.a) (left : ∀ j, t.a ≤ j → j ≤ t.o → LeftK x (t.Γ.p j)) :
    ∀ B' : Board, t.a = B'.a → B'.o + 1 ≤ t.o → (∀ i, i ≤ B'.o + 1 → B'.Γ.p i = t.Γ.p i) → OutC x n (A.arm B' (B'.Γ.p (B'.o + 1))) (A.len B') L := by
  intro B' ea ob ep M q S y hy
  have p4 : 4 ≤ 6 := by norm_num
  have tn := t.o_lt
  have ep' : ∀ i, t.a ≤ i → i ≤ B'.o → B'.Γ.p i = t.Γ.p i := fun i _ h => ep i (by omega)
  have a' := B'.a_le
  have ed : t.Ends (B'.Γ.p (B'.o + 1)) := Or.inl ⟨B'.o + 1, by omega, ob, ep _ le_rfl⟩
  have arm := fun (l : PtLeftM A x y) (off : ∀ i, t.a ≤ i → i < t.o → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (t.Γ.p i) (t.Γ.p (i + 1)) r ≠ y) =>
    arm_two k (B := t) (B' := B') (v := B'.Γ.p (B'.o + 1)) (δ := t.Γ.D B'.o) (rowOff k l G.nb G.mo G.mz) last G.nb (fun i i1 i2 => right_ne (G.memR i i1 i2)) G.memS G.e1 ea.symm ep' (by omega)
      (fun i hi j j1 j2 => inv.apart p4 i hi _ (Or.inl ⟨j, j1, by omega, rfl⟩)) (fun i _ hi => inv.apart p4 i hi _ ed) (fun j j1 j2 => left_ne (left j j1 (by omega))) (by rw [ep _ le_rfl]; exact t.Γ.step _ (by omega))
      (fun j j1 j2 => by rw [ep _ le_rfl]; exact t.Γ.simple _ _ (by omega) (by omega)) (Or.inr ⟨by rw [ep _ le_rfl]; exact left_ne (left _ (by omega) ob), inv.apart p4 0 (Nat.zero_le _) _ ed⟩) (fun i j1 j2 => off i j1 (by omega))
      (by rw [ep _ le_rfl]; exact off _ (by omega) (by omega)) S
  rcases lostM inv y hy with h | h | ⟨l, ⟨X, e, hr, -, t3⟩ | ⟨-, h⟩⟩
  · exact far_out h S
  · refine h.out (fun a c hc => ?_) S
    rcases arm_split last ea.symm ep' hc with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, j1, j2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨j, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨i, j1, by omega, Or.inl ⟨rfl, rfl⟩⟩)
    · have a' := B'.a_le
      exact Or.inr (Or.inl ⟨B'.o, by omega, by omega, Or.inl ⟨rfl, ep _ le_rfl⟩⟩)
  · have o := Board.right_off hr
    refine arm l fun i _ i2 r r0 r3 e' => ?_
    have key : ∀ s : ℤ, 1 ≤ s → s ≤ 3 → y = third X (X + u e) s → False := fun s s1 s3 ys => by
      rw [t.Γ.step i (by omega)] at e'
      rcases side_edge_eq r0 r3 s1 s3 (e'.trans ys) with q | q
      · exact o i (by omega) q.symm
      · exact o (i + 1) (by omega) (by rw [t.Γ.step i (by omega)]; exact q.symm)
    rcases t3 with h | h
    · exact key 1 le_rfl (by norm_num) h
    · exact key 2 (by norm_num) (by norm_num) h
  · refine arm l fun i _ i2 r r0 r3 e' => ?_
    have a := t.target' i (by omega); have c := t.target' (i + 1) (by omega)
    rw [g5, advFive, advFive] at a c
    have q := congrArg Prod.snd e'
    unfold third at q; dsimp only at q
    interval_cases r <;> omega

/-- **the closing by the first edge (`m = o`) or by the second one (`m = o + 1`)**: all recorded points are outside -/
theorem touch_out (k : KLine x w) (G : MemG x A) (inv : InvW x n 6 A B L) (F : B.Fine) (g5 : B.g = 5) (b4 : ∀ i, i < B.a → B.Γ.D i = 4) (last : A.p A.e = B.Γ.p B.a) (left : ∀ j, B.a ≤ j → j ≤ B.o → LeftK x (B.Γ.p j))
    (endr : ∀ j : ℕ, (B.Γ.p B.n).2 = -(j : ℤ) → x j ≤ (B.Γ.p B.n).1) (hn : 73 * 1048576 ≤ n) (dp : n / 1048576 ≤ av 5 (B.Γ.p B.o)) {m : ℕ} (i1 : B.o ≤ m) (i2 : m < B.n) (hm : m = B.o ∨ m = B.o + 1) (lm : LeftK x (B.Γ.p m)) {b : ℕ}
    (vb : B.Γ.p m + u (B.Γ.D B.o) = kn x b) (st : m = B.o + 1 → B.Γ.D (B.o + 1) = B.Γ.D B.o ∨ B.Γ.D (B.o + 1) = B.Γ.D B.o - 1) : OutC x n (A.arm (B.upTo m i1 i2) (kn x b)) (A.len (B.upTo m i1 i2)) L := by
  have r0 := deep_of hn dp
  have al := F.a_lt
  have ol := B.o_lt
  have rs : ∀ (X : ℤ × ℤ) (d : ℤ), X.2 - 1 ≤ (X + u d).2 ∧ (X + u d).2 ≤ X.2 + 1 := advFive_step
  have rm : (B.Γ.p B.o).2 - 1 ≤ (B.Γ.p m).2 ∧ (B.Γ.p m).2 ≤ (B.Γ.p B.o).2 + 1 := by
    rcases hm with h | h <;> rw [h]
    · omega
    · rw [B.Γ.step _ ol]; exact rs _ _
  have k2 : (kn x b).2 = -(b : ℤ) := rfl
  have rb := rs (B.Γ.p m) (B.Γ.D B.o)
  rw [vb, k2] at rb
  have b1 : 1 ≤ b := by omega
  have fr := F.far (B.o - 1) (by omega)
  rw [g5, advFive, advFive] at fr
  have st1 := B.Γ.step (B.o - 1) (by omega)
  rw [show B.o - 1 + 1 = B.o by omega] at st1
  have r1 := rs (B.Γ.p (B.o - 1)) (B.Γ.D (B.o - 1))
  rw [← st1] at r1
  have tl : ∀ i, i ≤ B.n → (B.Γ.p B.n).2 ≤ (B.Γ.p i).2 := fun i hi => by have q := B.target' i hi; rw [g5, advFive, advFive] at q; omega
  have five : 5 ≤ B.Γ.D B.o := plan_dir g5 (B.n - B.o - 1) B.o le_rfl (by omega)
  have col := inv.col (by norm_num)
  have up := base_up b4 (by omega)
  have H := Board.hung F g5 b4
  have leftm : ∀ j, B.a ≤ j → j ≤ m → LeftK x (B.Γ.p j) := fun j j1 j2 => by
    by_cases c : j ≤ B.o
    · exact left j j1 c
    · rw [show j = m by omega]; exact lm
  have lall : ∀ i, i ≤ m → (B.Γ.p i).2 ≤ -1 → LeftK x (B.Γ.p i) := fun i hi r => by
    rcases Nat.lt_or_ge i B.a with q | q
    · have := up i q.le; omega
    · exact leftm i q hi
  have tu : -2 ≤ B.Γ.D B.o - B.Γ.D (m - 1) ∧ B.Γ.D B.o - B.Γ.D (m - 1) ≤ 2 := by
    rcases hm with h | h <;> rw [h]
    · have t := B.Γ.turn (B.o - 1) (by omega)
      rw [show B.o - 1 + 1 = B.o by omega] at t; exact t
    · rw [show B.o + 1 - 1 = B.o by omega]; constructor <;> omega
  have d7 : B.Γ.D B.o ≤ 7 := touch_dir k B.Γ (m := m) (by omega) i2.le (b4 0 B.a_pos) (up 0 (Nat.zero_le _)) (fun i hi => by
    rcases Nat.eq_zero_or_pos i with h | q
    · subst h; exact le_rfl
    · have := H.top i q (by omega); omega) (T := (-(B.Γ.p B.n).2).toNat) (fun i hi => by have := tl i (by omega); omega) lall lm b1 vb tu five
  have apart : ∀ i, i ≤ A.e → ∀ j, B.a < j → j ≤ m → A.p i ≠ B.Γ.p j := fun i hi j j1 j2 => by
    by_cases c : j ≤ B.o
    · exact inv.apart (by norm_num) i hi _ (Or.inl ⟨j, j1, c, rfl⟩)
    · rw [show j = m by omega]; exact G.ne lm (by omega) i hi
  have zone : ∀ v, v ∈ NearK x → v.2 ≤ (B.Γ.p B.o).2 + 3 → LateZ x n v := fun v h1 h2 => late_of hn dp h1 h2
  have nkm := near_fan k lm (by omega)
  have nko := (near_fan k (left _ al.le le_rfl) (by omega)).1
  have nkb : kn x b ∈ NearK x := by
    have q := nkm.2 _ (dir6_lt (B.Γ.D B.o))
    rw [← u_dir6, vb] at q; exact q
  have nr : ¬ B.Right (kn x b) := fun h => by
    rcases hm with e | e
    · rw [e] at vb; exact Board.right_off h (B.o + 1) ol (by rw [B.Γ.step _ ol, vb])
    · have i2' : B.o + 1 < B.n := by omega
      rcases st e with q | q
      · rw [e] at vb; exact Board.right_off h (B.o + 1 + 1) i2' (by rw [B.Γ.step _ i2', q, vb])
      · have lt := B.left_tip (k := B.o) le_rfl i2' (by omega)
        rw [e] at vb; rw [← vb] at h; exact lt h
  intro M q S y hy
  have arm := fun (l : PtLeftM A x y) s o1 o2 => arm_two k (B := B) (B' := B.upTo m i1 i2) (v := kn x b) (δ := B.Γ.D B.o) (rowOff k l G.nb G.mo G.mz) last G.nb (fun i h1 h2 => right_ne (G.memR i h1 h2)) G.memS G.e1 rfl (fun _ _ _ => rfl) i2.le apart
    (fun i h1 h2 => right_ne (G.memR i h1 h2) b) (fun j j1 j2 => left_ne (leftm j j1 j2)) vb.symm (fun j j1 j2 => left_ne (leftm j j1 j2) b) (Or.inl ⟨show B.a < m by omega, s⟩) o1 o2 S
  rcases lostM inv y hy with h | h | ⟨l, ⟨X, e, hr, rg, t3⟩ | ⟨-, h⟩⟩
  · exact far_out h S
  · refine h.out (fun a c hc => ?_) S
    rcases arm_split (B := B) (B' := B.upTo m i1 i2) last rfl (fun _ _ _ => rfl) hc with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, j1, j2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨j, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, hi, rfl, rfl⟩)
    · have j2 : i < m := j2
      by_cases c : i < B.o
      · exact Or.inr (Or.inl ⟨i, j1, c, Or.inl ⟨rfl, rfl⟩⟩)
      · have e1 : i = B.o := by omega
        have e2 : B.Γ.p (i + 1) = B.Γ.p m := by rw [show i + 1 = m by omega]
        refine Or.inr (Or.inr ⟨⟨_, B.Γ.step i (by omega)⟩, ?_, ?_⟩)
        · rw [e1]; exact zone _ nko (by omega)
        · rw [e2]; exact zone _ nkm.1 (by omega)
    · exact Or.inr (Or.inr ⟨⟨_, vb.symm⟩, zone _ nkm.1 (show (B.Γ.p m).2 ≤ _ by omega), zone _ nkb (by rw [k2]; omega)⟩)
  · have hh : Hinge B y := ⟨X, e, hr, (rg (by norm_num)).1, (rg (by norm_num)).2, t3⟩
    have z := (hh.zero H g5).2
    refine arm l (close_sum k g5 F b4 ⟨col.1, by omega⟩ endr l.toL hh hm i2 lm (by omega) vb st d7) (fun i _ i2' r r0 r3 => z i (lt_trans (show i < m from i2') i2) r r0 r3) fun r r0 r3 e' => ?_
    have e' : third (B.Γ.p m) (kn x b) r = y := e'
    rw [← vb] at e'
    have key : ∀ s : ℤ, 1 ≤ s → s ≤ 3 → y = third X (X + u e) s → False := fun s s1 s3 ys => by
      rcases side_edge_eq r0 r3 s1 s3 (Eq.trans e' ys) with q | q
      · exact Board.right_off hr m i2.le q.symm
      · rw [vb] at q; rw [q] at hr; exact nr hr
    rcases t3 with h | h
    · exact key 1 le_rfl (by norm_num) h
    · exact key 2 (by norm_num) (by norm_num) h
  · have rr : ∀ i, i ≤ B.n → y.2 < 3 * (B.Γ.p i).2 := fun i hi => by have := tl i hi; omega
    have rk : y.2 < 3 * (kn x b).2 := by rw [k2]; omega
    refine arm l ?_ (fun i _ i2' r r0 r3 e' => ?_) fun r r0 r3 e' => ?_
    · have z1 : ∑ i ∈ Finset.range (m - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) = 0 := Finset.sum_eq_zero fun i hi => by
        have := Finset.mem_range.1 hi
        exact eg_high (rr _ (by omega)) (rr _ (by omega))
      have z2 : eg y (B.Γ.p m) (kn x b) = 0 := eg_high (rr m i2.le) rk
      change ∑ i ∈ Finset.range (m - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) + eg y (B.Γ.p m) (kn x b) = 0
      rw [z1, z2, add_zero]
    · have i2' : i < m := i2'
      have a := rr i (by omega); have c := rr (i + 1) (by omega)
      have q := congrArg Prod.snd e'
      unfold third at q; dsimp only at q
      interval_cases r <;> omega
    · have a := rr m i2.le
      have q := congrArg Prod.snd e'
      change 3 * (B.Γ.p m).2 + r * ((kn x b).2 - (B.Γ.p m).2) = y.2 at q
      interval_cases r <;> omega

/-! ## The invariant after a unit -/

theorem inv6_loss (k : KLine x w) {i : ℕ} (inv : InvW x n 6 A B L) (G : Geo B t i) (tl : t.Low) (FB : B.Fine) (Ft : t.Fine) (way : Ahead B t ∨ Renew B t) (g5 : B.g = 5) (i6 : i < 6) (o2 : B.o + 2 ≤ B.n) (lf : LeftK x (B.Γ.p B.o)) (dp : (B.Γ.p B.o).2 ≤ -8)
    (l1 : 3 ≤ i → LeftK x (B.Γ.p (B.o + 1))) : InvW x n 6 A t (L ∪ {lostPt B i}) := by
  have n3 : ¬ (6 ≤ 3) := by norm_num
  have pa : t.Γ.p t.a = B.Γ.p B.a := move_base way
  have ol := B.o_lt
  have al := B.a_le
  have p0 : t.Γ.p 0 = B.Γ.p 0 := by
    rcases way with A | ⟨y, V⟩
    · exact A.p 0 (Nat.zero_le _)
    · exact V.p 0 (Nat.zero_le _)
  have pn : (t.Γ.p t.n).2 = (B.Γ.p B.n).2 := by
    rcases way with A | ⟨y, V⟩
    · have q3 : t.Γ.p t.n = t.Γ.p B.n := congrArg t.Γ.p A.n
      rw [q3, A.p B.n le_rfl]
    · have q : advance B.g (t.Γ.p t.n) = advance B.g (B.Γ.p B.n) := V.goal
      rw [g5, advFive, advFive] at q; omega
  obtain ⟨X, e, r, t3, j, jn, Xj⟩ := lost_hang G FB Ft pa i6 o2
  refine ⟨tl, fun q => absurd q n3, fun q => absurd q n3, fun _ q => absurd q n3, fun q => absurd q n3, fun p4 => by rw [pa]; exact inv.col p4, inv.tags, inv.memR, inv.memO, fun p4 i hi v hv => inv.apart p4 i hi v (ends_geo G Ft pa hv), fun p4 y hy => ?_⟩
  rcases hy with hy | rfl
  · rcases inv.lostL p4 y hy with q | q | ⟨l, ⟨X', e', r', rg, t3'⟩ | ⟨q, q'⟩⟩
    · exact Or.inl q
    · exact Or.inr (Or.inl (q.sub fun v v' c => Or.inl (ce_geo G c)))
    · exact Or.inr (Or.inr ⟨l, Or.inl ⟨X', e', G.grow _ r', fun h5 => by rw [pn, p0]; exact rg h5, t3'⟩⟩)
    · exact Or.inr (Or.inr ⟨l, Or.inr ⟨q, by rw [pn]; exact q'⟩⟩)
  · have lp : LeftY x (lostPt B i) := by
      have st := B.Γ.step (B.o + i / 3) (by omega)
      have la : LeftK x (B.Γ.p (B.o + i / 3)) ∧ (B.Γ.p (B.o + i / 3)).2 ≤ -2 := by
        by_cases c : i < 3
        · rw [show B.o + i / 3 = B.o by omega]; exact ⟨lf, by omega⟩
        · rw [show B.o + i / 3 = B.o + 1 by omega]
          have q := advFive_step (B.Γ.p B.o) (B.Γ.D B.o)
          rw [← B.Γ.step B.o ol] at q
          exact ⟨l1 (by omega), by omega⟩
      have hb : B.Γ.p (B.o + i / 3 + 1) ∈ NearK x := by rw [st, u_dir6]; exact (near_fan k la.1 la.2).2 _ (dir6_lt _)
      exact left_mix la.1 la.2 hb st (r := if i % 3 = 0 then 1 else 2) (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
    refine Or.inr (Or.inr ⟨by first | exact Or.inl lp | exact Or.inl (Or.inl lp), Or.inl ⟨X, e, r, fun _ => ?_, t3⟩⟩)
    · rw [pn, p0, Xj]
      have b1 := B.base j jn
      have b2 := B.target' j jn
      rw [g5, advFive, advFive] at b1 b2
      omega

/-- nodes and ends after a completed unit -/
theorem go_ends {len j : ℕ} (h : B.o + j < B.n) (dn : B.Done len j) (o2 : B.o + 1 < B.n) (EL : ∀ v, B.Ends v → LeftK x v) (l1 : LeftK x (B.Γ.p (B.o + 1))) (lf : 3 < len → LeftK x (B.Γ.fin B.o)) : ∀ v, (B.go j h).Ends v → LeftK x v := by
  have two : j = 2 → B.Γ.p (B.o + 1 + 1) = B.Γ.fin B.o ∧ 3 < len := fun j2 => by
    rcases dn with ⟨-, a, -⟩ | ⟨a, -, d, -⟩ | ⟨-, a, -⟩
    · omega
    · exact ⟨by rw [B.Γ.step (B.o + 1) (by omega), d]; rfl, by omega⟩
    · omega
  have j2 : j ≤ 2 := by rcases dn with ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> omega
  rintro v (⟨i, i1, i2, rfl⟩ | ⟨i, i1, i2, ne, rfl⟩)
  · have i2 : i ≤ B.o + j := i2
    change LeftK x (B.Γ.p i)
    by_cases c : i ≤ B.o
    · exact EL _ (Or.inl ⟨i, i1, c, rfl⟩)
    · by_cases c' : i = B.o + 1
      · rw [c']; exact l1
      · have e : i = B.o + 1 + 1 := by omega
        obtain ⟨q, l⟩ := two (by omega)
        rw [e, q]; exact lf l
  · have i2 : i < B.o + j := i2
    have ne : B.Γ.D (i + 1) ≠ B.Γ.D i := ne
    change LeftK x (B.Γ.fin i)
    by_cases c : i < B.o
    · exact EL _ (Or.inr ⟨i, i1, c, ne, rfl⟩)
    · rcases dn with ⟨-, a, d⟩ | ⟨-, a, d, d'⟩ | ⟨a, b, -⟩
      · rw [show i = B.o by omega] at ne; exact absurd d ne
      · rcases (show i = B.o ∨ i = B.o + 1 by omega) with e | e <;> rw [e] at ne
        · exact absurd d ne
        · exact absurd d' ne
      · rw [show i = B.o by omega]; exact lf (by omega)

theorem inv6_go (k : KLine x w) {j : ℕ} (h : B.o + j < B.n) (j2 : j ≤ 2) (G : MemG x A) (inv : InvW x n 6 A B L) (hn : 73 * 1048576 ≤ n) (dp : n / 1048576 ≤ av 5 (B.Γ.p B.o)) (la : LeftK x (B.Γ.p B.a)) (EL : ∀ v, (B.go j h).Ends v → LeftK x v) :
    InvW x n 6 A (B.go j h) L := by
  have n3 : ¬ (6 ≤ 3) := by norm_num
  have r0 := deep_of hn dp
  have zone : ∀ v, LeftK x v → Nr 3 v (B.Γ.p B.o) → LateZ x n v := fun v l q => by
    unfold Nr at q; exact late_of hn dp (near_fan k l (by omega)).1 (by omega)
  refine ⟨inv.low, fun q => absurd q n3, fun q => absurd q n3, fun _ q => absurd q n3, fun q => absurd q n3, inv.col, inv.tags, inv.memR, inv.memO, fun p4 i hi v hv => ?_, fun p4 y hy => ?_⟩
  · rcases ends_go j2 hv with q | q
    · exact inv.apart p4 i hi v q
    · exact G.ne (EL v hv) (by unfold Nr at q; omega) i hi
  · rcases inv.lostL p4 y hy with q | q | ⟨l, ⟨X, e, r, rg, t3⟩ | q⟩
    · exact Or.inl q
    · refine Or.inr (Or.inl (q.sub fun v v' c => ?_))
      have e := ce_ends c
      rcases ce_go j2 c with c | ⟨c1, c2, c3⟩
      · exact Or.inl (Or.inl c)
      · exact Or.inr ⟨c1, zone v (e.1.elim (fun q => by rw [q]; exact la) (EL v)) c2, zone v' (EL v' e.2) c3⟩
    · exact Or.inr (Or.inr ⟨l, Or.inl ⟨X, e, right_go r, rg, t3⟩⟩)
    · exact Or.inr (Or.inr ⟨l, Or.inr q⟩)

end KagomeFront

#print axioms KagomeFront.hang_out
#print axioms KagomeFront.touch_out
#print axioms KagomeFront.inv6_loss
#print axioms KagomeFront.go_ends
#print axioms KagomeFront.inv6_go
