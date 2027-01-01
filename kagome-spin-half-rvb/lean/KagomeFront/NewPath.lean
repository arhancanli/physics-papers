/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Next
import KagomeFront.LineB.Coins
import KagomeFront.Cells

/-! # What is known of the new plan of Lemmas 7.3 and 7.4, for every line

`NewPath B t o' σ Dead y`: the new board `t` leaves the old chain at the node number `y`, with all properties of the proof (Moves2.lean): it avoids the dead nodes that can be reached from the front (`Full.alive`), starts to the left (`Full.left`),
does not meet the old chain or its line ends (`Full.off`, `stub`, `own`, `Clean`).  **`legalisesG_new : LegalisesG ℓ QNew`**, for the lines A, B, C, without trees and without hypotheses about the model.  `NewPath.chain`: a field of `Geo` (FitsIn.lean).
The theorems with `Q` in the name are copies of those in LineB/Legal.lean and LineB/Next.lean with an addition about the new board. -/



namespace KagomeFront

open Cost Pic

variable {ℓ : Gen.Line}

/-- **The new board of a loss**, `o'`: the front (one edge farther for the second edge of a unit), `Dead`: the dead nodes -/
structure NewPath (B t : Board) (o' σ : ℕ) (Dead : ℤ × ℤ → Prop) (y : ℕ) : Prop where
  lost : Lost B.Γ B.g B.a o' Dead
  g : t.g = B.g
  full : Full B.Γ B.g B.a o' Dead σ t.Γ y
  clean : Clean B.Γ B.a o' t.Γ y
  renew : RenewAt B t y
  /-- to the left at a node, or straight on at a tip and then one more edge straight on -/
  start : (t.o = y ∧ B.Γ.D (y - 1) < t.Γ.D y) ∨ (t.o = y + 1 ∧ B.Γ.D (y - 1) = t.Γ.D y ∧ t.Γ.D (y + 1) = t.Γ.D y)

theorem walk_eq {n : ℕ} {v w : Walk n} (h1 : ∀ i, v.p i = w.p i) (h2 : ∀ i, v.D i = w.D i) : v = w := by
  obtain ⟨p, D, _, _, _⟩ := v; obtain ⟨p', D', _, _, _⟩ := w
  obtain rfl : p = p' := funext h1
  obtain rfl : D = D' := funext h2
  rfl

theorem NewPath.of {B t : Board} {o' σ y m : ℕ} {Dead : ℤ × ℤ → Prop} {w : Walk m} (L : Lost B.Γ B.g B.a o' Dead) (g1 : t.g = B.g) (n1 : t.n = m) (p1 : ∀ i, t.Γ.p i = w.p i) (D1 : ∀ i, t.Γ.D i = w.D i) (F : Full B.Γ B.g B.a o' Dead σ w y)
    (cl : Clean B.Γ B.a o' w y) (R : RenewAt B t y) (s : (t.o = y ∧ B.Γ.D (y - 1) < w.D y) ∨ (t.o = y + 1 ∧ B.Γ.D (y - 1) = w.D y ∧ w.D (y + 1) = w.D y)) : NewPath B t o' σ Dead y := by
  subst n1
  obtain rfl : t.Γ = w := walk_eq p1 D1
  exact ⟨L, g1, F, cl, R, s⟩

theorem Board.Fine.doneQG {Q : Board → List ℕ → Prop} {B : Board} (hB : B.Fine) {o' σ c : ℕ} {Dead : ℤ × ℤ → Prop} (L : Lost B.Γ B.g B.a o' Dead) (o2 : o' ≤ B.o + 1) (H : Done1 B.Γ B.g B.a o' Dead σ ℓ.w c) (hq : ∀ (t : Board) (y : ℕ) (l' : List ℕ), NewPath B t o' σ Dead y → Q t l') : B.NextQG ℓ c Q := by
  obtain ⟨m, w, y, F, cl, ⟨lf, b, l, A, big, co⟩ | ⟨e, q, l, A, q1, big, co⟩⟩ := H
  · obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.board hB L o2 cl A (by simpa using big) (ex := 0) (Or.inl ⟨rfl, lf⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (b :: l) := A.move (by omega) (fun k _ => by rw [o1, D1, Nat.add_zero])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (b :: l) := by rw [D1 t.o, o1, Nat.add_zero]; rwa [o1, Nat.add_zero] at A1
    have bk : t.back 0 < 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o < 0
      rw [D1, D1, o1, show y + 0 - 1 - 0 = y - 1 by omega, Nat.add_zero, F.same_D (y - 1) (by omega)]; omega
    exact ⟨t, ⟨y, R⟩, g1, Ft, b :: l, 0, 0, A2.rays, A.pos, by simpa using big,
      Or.inl ⟨0, by omega, ⟨fun j h => absurd h (by omega), bk.ne, rfl, by rw [if_neg (by omega)]⟩⟩, by omega, by rw [old_zeroG]; exact co, hq t y _ (NewPath.of L g1 n1 p1 D1 F cl R (Or.inl ⟨by omega, lf⟩))⟩
  · have hm := A.sum
    rw [List.sum_cons] at hm
    have d1 := A.2.1 (y + 1) (by omega) (by omega)
    obtain ⟨t, g1, n1, a1, o1, p1, D1, R, Ft⟩ := F.board hB L o2 cl A (by simpa using big) (ex := 1) (Or.inr ⟨rfl, e, by omega, d1⟩)
    have ay := F.a_lt
    have A1 : Strokes t.Γ t.o (w.D y) (q :: l) := (A.next q1).move (by omega) (fun k _ => by rw [o1, D1])
    have A2 : Strokes t.Γ t.o (t.Γ.D t.o) (q :: l) := by rw [D1 t.o, o1, d1]; rwa [o1] at A1
    have b0 : t.back 0 = 0 := by
      change t.Γ.D (t.o - 1 - 0) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 0 = y by omega, d1]; ring
    have b1 : t.back 1 = 0 := by
      change t.Γ.D (t.o - 1 - 1) - t.Γ.D t.o = 0
      rw [D1, D1, o1, show y + 1 - 1 - 1 = y - 1 by omega, d1, F.same_D (y - 1) (by omega), e]; ring
    have fin : ∀ T N, t.Kind T N → (T = 0 ∨ T = 1) → (N = 2 ∨ N = 3) → B.NextQG ℓ c Q := fun T N K hT hN => by
      obtain ⟨z, hz, hc⟩ := old_tipG (ℓ := ℓ) hT hN
      exact ⟨t, ⟨y, R⟩, g1, Ft, q :: l, T, N, A2.rays, A2.pos, by simpa using big, K, by omega, by rw [hc]; exact co z hz, hq t y _ (NewPath.of L g1 n1 p1 D1 F cl R (Or.inr ⟨o1, e, d1⟩))⟩
    classical
    by_cases h : ∀ j, j < t.o - t.a → t.back j = 0
    · exact fin 0 (min (t.o - t.a) 3) (Or.inr ⟨h, by omega, rfl⟩) (Or.inl rfl) (by omega)
    · push_neg at h
      have h1 := Nat.find_spec h
      have h2 : ∀ j, j < Nat.find h → t.back j = 0 := fun j hj => by
        by_contra h'
        exact Nat.find_min h hj ⟨by omega, h'⟩
      have h3 : 2 ≤ Nat.find h := by
        by_contra h'
        rcases (show Nat.find h = 0 ∨ Nat.find h = 1 by omega) with h'' | h''
        · exact h1.2 (by rw [h'']; exact b0)
        · exact h1.2 (by rw [h'']; exact b1)
      refine fin (if t.back (Nat.find h) = 1 then 1 else 0) (min (Nat.find h) 3) (Or.inl ⟨_, h1.1, ⟨h2, h1.2, rfl, rfl⟩⟩) ?_ (by omega)
      split_ifs <;> simp

theorem Board.next_of_turnedQG {Q : Board → List ℕ → Prop} {B : Board} (F : B.Fine) {i σ c : ℕ} (i6 : i < 6) {D : ℤ × ℤ → Prop} (L : Lost B.turned B.gt B.a (B.o + i / 3) D) (H : Done1 B.turned B.gt B.a (B.o + i / 3) D σ ℓ.w c) (hq : ∀ (t : Board) (y : ℕ) (l' : List ℕ), NewPath B t (B.o + i / 3) σ (fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) y → Q t l') : B.NextQG ℓ c Q := by
  have C' : Carried (fun q => turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) (- -(B.Γ.D B.o)) B.turned B.Γ :=
    ⟨fun j => by change B.Γ.p j = turnV (-(B.Γ.D B.o)) (turnV (B.Γ.D B.o) (B.Γ.p j - B.Γ.p B.o) - 0) + B.Γ.p B.o; rw [sub_zero, turnV_back, sub_add_cancel],
      fun j => by change B.Γ.D j = B.Γ.D j - B.Γ.D B.o + - -(B.Γ.D B.o); ring⟩
  have hD : ∀ q, (fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) ↔ D q := fun q => by
    change D (turnV (B.Γ.D B.o) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o - B.Γ.p B.o)) ↔ _
    rw [add_sub_cancel_right, sub_zero, turnV_back']
  have H' := Done1.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) H (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  have L' := Lost.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) L (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  rw [show B.gt + - -(B.Γ.D B.o) = B.g by unfold Board.gt; ring] at H' L'
  exact F.doneQG L' (by omega) H' hq

theorem Board.join_nextQG {Q : Board → List ℕ → Prop} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (F : B.Fine) (room : 9 ≤ B.rr) (h : B.GoodL ℓ l r T N J₀) (hJ : 26 * ℓ.eta ≤ J₀) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (i6 : i < 6)
    (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a) (p : Gen.Plan ℓ ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (us : ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q)
    (cheap' : ((y + Gen.restCost ℓ true 0 (l.drop k) + 26 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) (hq : ∀ (t : Board) (σ y : ℕ) (l' : List ℕ), NewPath B t (B.o + i / 3) σ (B.deadB r (l.headD 0) i) y → Q t l') : B.NextQG ℓ (y + Gen.restCost ℓ true 0 (l.drop k) + ℓ.allow) Q := by
  have hl := h.rays
  have hL := h.lengths
  have ao := F.a_lt
  have on := B.o_lt
  have K := h.cls.kind
  obtain ⟨hT, hN⟩ := K.small
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have old : ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + 20 * ℓ.eta : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) :=
    le_trans (Int.ofNat_le.2 (Nat.add_le_add_left (le_trans (Nat.mul_le_mul_right _ (by norm_num)) hJ) _)) h.cheap
  have dd : ∀ q, DeadW B.back (B.o - B.a) r (l.headD 0) i q → Pic.dead (if T = 1 then N else 3) i q = true := fun q hq => deadW_dead h.cls h.far i6 hq
  obtain ⟨L₁, L₀⟩ := Board.lost_whole (r := r) (K := l.headD 0) i6 hT hN dd (Board.lost_ofG Fl F i6 room hl (Board.lengths_two hL) K old) ao
  obtain ⟨ltk, s1, s2, sn, two⟩ := Board.parts hl hL k1 kl
  have a4 : (R.sum : ℤ) + (l.drop k).sum + 5 ≤ advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a) := by
    have a2 := p.cost_eq
    have pl : Beg.place ⟨false, l.take k, 0⟩ d = 0 := rfl
    rw [pl] at a2
    exact Gen.short_arith Fl (Gen.new_big Fl kd false p.two) a2 (Gen.restCost_ge Fl true (l.drop k) two) cheap'
  have hX : l.drop k ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
  have l0 : 0 < (dirs 0 l).length := by have := hl.1; omega
  obtain ⟨S, hS⟩ : ∃ S : Setting B.n B.a B.o B.gt (dirs 0 l), S.Γ = B.turned := ⟨Board.setting hl (List.prefix_refl _) l0, rfl⟩
  obtain ⟨v, hv, con, fit⟩ := Board.join_fitsR (h.room Fl hJ) k1 kl hm p.toPic a4
  have con' : 0 < v → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = node P (dirs d R) v := fun v0 => by
    rcases con with ⟨A, a1, a2, a3, -⟩ | ⟨v1, -⟩
    · exact ⟨A + 1, a1, a2, a3⟩
    · omega
  clear con
  have al : ∀ t, 1 ≤ t → t ≤ ((dirs d R).drop v ++ dirs (-k) (l.drop k)).length → ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i (node (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) t) :=
    fun t t1 t2 => Board.join_aliveR (h.room Fl hJ) i6 p.toPic us hv t1 t2
  -- the joined path as a list of rays
  obtain ⟨pre, q, l', b₀, e, b1, b2, b3, e5⟩ := drop_dirs (l := R) (d := d) (s := v) (by rwa [dirs_sum] at hv)
  obtain ⟨ex, st, c0, c1⟩ := Board.join_beginsG Fl (l := l) S hS ao hm i6 p rfl rfl hX two dd hv con' e b1 b2 b3 rfl
  clear con'
  have R0 : R ≠ [] := by rw [e]; simp
  have pos := lengths_pos hL
  have posR := pos_of_two p.first p.two
  have dk := join_dir (a := l.take k) p.fits (by rw [← List.length_pos_iff, ltk]; omega) R0 (fun x hx => pos.2 x (List.mem_of_mem_take hx)) posR
  rw [ltk] at dk
  have joined : (dirs d R).drop v ++ dirs (-k) (l.drop k) = dirs (d - (pre.length : ℕ)) (b₀ :: (l' ++ l.drop k)) := by
    have e6 : d - (pre.length : ℕ) - ((b₀ :: l').length : ℕ) = -(k : ℤ) := by
      rw [← dk, e, List.length_append, List.length_cons, List.length_cons]; push_cast; ring
    rw [e5, ← List.cons_append, dirs_append, e6]
  rw [joined] at fit al
  have big : ∀ x ∈ l' ++ l.drop k, 2 ≤ x := fun x hx => by
    rcases List.mem_append.1 hx with hx | hx
    · exact p.two x (tail_split e x hx)
    · exact two x hx
  -- the dead nodes next to the front
  have F0 : B.turned.p B.o = (0, 0) := B.turned_front
  have D0 : B.turned.D B.o = 0 := sub_self _
  have rim : S.Rim (DeadW B.back (B.o - B.a) r (l.headD 0) i) (node P (dirs d R) v) := by
    unfold Setting.Rim
    rw [hS]
    by_cases hP : node P (dirs d R) v = (0, 0)
    · left
      have v0 : v = 0 := by
        by_contra v0
        have := p.alive.1 _ (List.mem_append_left _ (node_tail _ P v (by omega) hv.le))
        rw [hP, dead_front _ c4 i i6] at this; exact absurd this (by decide)
      rw [v0, node_zero] at hP
      obtain ⟨r1, r2⟩ := Board.rim_front K ao i6 hm p.toPic hP
      exact ⟨r1, fun e he => r2 e (dd _ he)⟩
    · exact Or.inr ⟨by rw [F0]; exact deadW_zone (dead_front 3 (by omega) i i6) (by decide) (by decide) (by decide) (by dsimp only; omega), fun h => hP (h.symm.trans F0)⟩
  have tip1 : i / 3 = 1 → DeadW B.back (B.o - B.a) r (l.headD 0) i (S.Γ.fin B.o) := fun h3 => by
    unfold Walk.fin
    rw [hS, B.turned.step B.o on, F0, D0]
    exact deadW_zone ((dead_ahead 3 (by omega) i i6).2.2 (by omega)) (by decide) (by decide) (by decide) (by rw [h3]; decide)
  -- the joined path is short
  have short : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) + 1 + advance B.gt (S.Γ.p B.a) + ((0 + 1 : ℕ) : ℤ) < advance B.gt (S.Γ.p B.n) := by
    have a5 : b₀ + l'.sum ≤ R.sum := by rw [e, List.sum_append, List.sum_cons]; omega
    have a6 : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) ≤ (R.sum : ℤ) + (l.drop k).sum := by
      rw [List.sum_append, ← Nat.cast_add]; exact Int.ofNat_le.2 (by omega)
    rw [hS, Board.turned_adv, Board.turned_adv]
    rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl]
    linarith
  rw [← hS] at L₁ L₀
  have res := S.done_relP (κ := i / 3) (σ := 0) (by omega) L₀ L₁ tip1 (by have := hl.1; omega) (fun k' k1 k2 k3 j hj => by rw [hS] at k3 ⊢; exact Board.ends_turned F k1 (by omega) k3 j hj)
    fit b1 big st rim short (fun t t1 t2 => al t t1 (by rw [dirs_sum, List.sum_cons]; exact t2)) Fl.loop Mo c0 c1
  rw [hS] at L₁ res
  exact Board.next_of_turnedQG (hq := fun t y l' h => hq t _ y l' h) F i6 L₁ res

theorem legaliseQG {Q : Board → List ℕ → Prop} (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) (B : Board) (l : List ℕ) (T N i x : ℕ) (H : B.LossG ℓ (20 * ℓ.eta) l T N i x) (hq : ∀ (t : Board) (σ y : ℕ) (l' : List ℕ), NewPath B t (B.o + i / 3) σ (B.dead T N i) y → Q t l') : B.NextQG ℓ (x + ℓ.allow) Q := by
  have := H.step
  exact H.fine.doneQG (H.lostG Fl) (by omega) (H.firstG Fl Mo) fun t y l' h => hq t _ y l' h

/-- the new board with everything that is known of it; `Dead`: the table of dead nodes for the class of the chain, or the dead nodes behind the first ray (WholeNext.lean) -/
def QNew (B : Board) (l : List ℕ) (N i : ℕ) (t : Board) (_ : List ℕ) : Prop := ∃ r T σ y, B.Cls r T N ∧ ∃ Dead, (Dead = B.dead T N i ∨ Dead = B.deadB r (l.headD 0) i) ∧ NewPath B t (B.o + i / 3) σ Dead y

/-- **Lemmas 7.3 and 7.4 for every line, with all that is known of the new plan** -/
theorem legalisesG_new (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) : LegalisesG ℓ QNew := by
  refine ⟨46 * ℓ.eta, fun B l r T N i x F room h i6 cheap' p => ?_⟩
  have m1 : ∀ z : ℕ, ((z + 20 * ℓ.eta : ℕ) : ℤ) ≤ ((z + 46 * ℓ.eta : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
  have m2 : ∀ z : ℕ, ((z + 26 * ℓ.eta : ℕ) : ℤ) ≤ ((z + 46 * ℓ.eta : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by norm_num)) _)
  rcases p with ⟨m, kd, P, d, R, hm, p⟩ | ⟨k, m, y, kd, P, d, R, k1, kl, -, hm, p, rfl, us⟩
  · exact legaliseQG (hq := fun t σ y l' q => ⟨r, T, σ, y, h.cls, _, Or.inl rfl, q⟩) Fl Mo B l T N i x { fine := F, room := room, plan := h.rays, pos := (lengths_pos h.lengths).2, pos' := Board.lengths_two h.lengths, cheap := (m1 _).trans h.cheap, cheap' := (m1 _).trans cheap', step := i6, picture := ⟨m, kd, P, d, R, h.cls.kind, hm, p⟩ }
  · exact Board.join_nextQG (hq := fun t σ y l' q => ⟨r, T, σ, y, h.cls, _, Or.inr rfl, q⟩) Fl Mo F room h (Nat.mul_le_mul_right _ (by norm_num)) i6 k1 kl hm p us ((m2 _).trans cheap')

/-- **The chain of the new board is cut** (field `chain` of `Geo`): its steps belong to the old chain or to one of its line ends -/
theorem NewPath.chain {B t : Board} {o' σ y : ℕ} {Dead : ℤ × ℤ → Prop} (h : NewPath B t o' σ Dead y) (yo : y < B.o ∨ y = B.o ∧ B.Γ.D B.o ≠ B.Γ.D (B.o - 1)) : ∀ s ∈ t.chainCut, s ∈ B.chainCut := by
  rintro s ⟨k, k1, k2, hs⟩
  have R := h.renew
  have ay := h.full.a_lt
  have rp := R.p
  have rD := R.D
  rw [R.a] at k1
  obtain ⟨j, rfl⟩ : ∃ j, y = j + 1 := ⟨y - 1, by omega⟩
  rcases Nat.lt_or_ge k (j + 1) with ky | ky
  · rcases hs with hs | ⟨c, hs⟩
    · rw [rp k ky.le, rD k ky] at hs; exact ⟨k, k1, by omega, Or.inl hs⟩
    · rw [rp (k + 1) ky, rD k ky] at hs
      rcases Nat.lt_or_ge (k + 1) (j + 1) with k' | k'
      · rw [rD (k + 1) k', rD k ky] at c
        exact ⟨k, k1, by omega, Or.inr ⟨c, hs⟩⟩
      · obtain rfl : k = j := by omega
        by_cases g : B.Γ.D (k + 1) = B.Γ.D k
        · rcases yo with yo | ⟨yo, ne⟩
          · exact ⟨k + 1, by omega, yo, Or.inl (by rw [g]; exact hs)⟩
          · exact absurd (by rw [← yo, Nat.add_sub_cancel]; exact g) ne
        · exact ⟨k, k1, by omega, Or.inr ⟨g, hs⟩⟩
  · rcases h.start with ⟨o1, -⟩ | ⟨o1, e1, e2⟩
    · omega
    · obtain rfl : k = j + 1 := by omega
      have lf := h.full.left
      rw [Nat.add_sub_cancel] at e1
      rcases hs with hs | ⟨c, hs⟩
      · rw [rp (j + 1) le_rfl, ← e1] at hs
        exact ⟨j, by omega, by omega, Or.inr ⟨by omega, hs⟩⟩
      · exact absurd e2 c

end KagomeFront

#print axioms KagomeFront.legalisesG_new
#print axioms KagomeFront.NewPath.chain
