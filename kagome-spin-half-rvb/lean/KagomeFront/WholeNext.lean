/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WholeBegins

/-! # Section 7 for whole plans

`Board.join_next`: a new plan of `whole_w` for the first rays, followed by the usable rest, leads to a new board that keeps the invariant, with a plan of cost at most `cost + E`.  `legalise_whole`: the same for all
plans of `Board.PlanW`; together with `whole_w` this is Lemma 8.2 with Lemmas 7.3 and 7.4, between boards. -/

namespace KagomeFront

open Cost Pic

/-- the dead nodes of whole plans, on the board -/
def Board.deadB (B : Board) (r K i : ℕ) (q : ℤ × ℤ) : Prop := DeadW B.back (B.o - B.a) r K i (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))

/-- `Lost` in the frame of the pictures, for the dead nodes of whole plans, at the front of the board and at the front of the picture -/
theorem Board.lost_whole {B : Board} {T N i r K : ℕ} (i6 : i < 6) (hT : T = 0 ∨ T = 1) (hN : N ≤ 3) (dd : ∀ q, DeadW B.back (B.o - B.a) r K i q → Pic.dead (if T = 1 then N else 3) i q = true) (L : Lost B.Γ B.g B.a (B.o + i / 3) (B.dead T N i))
    (ao : B.a < B.o) :
    Lost B.turned B.gt B.a (B.o + i / 3) (DeadW B.back (B.o - B.a) r K i) ∧ Lost B.turned B.gt B.a B.o (DeadW B.back (B.o - B.a) r K i) := by
  have M := motion (B.Γ.D B.o) (B.Γ.p B.o) 0
  have C : Carried (fun q => turnV (B.Γ.D B.o) (q - B.Γ.p B.o) + 0) (-(B.Γ.D B.o)) B.Γ B.turned := ⟨fun j => (add_zero _).symm, fun j => sub_eq_add_neg _ _⟩
  have F0 : B.turned.p B.o = (0, 0) := B.turned_front
  have D0 : B.turned.D B.o = 0 := sub_self _
  have L₁ : Lost B.turned B.gt B.a (B.o + i / 3) (fun q => Pic.dead (if T = 1 then N else 3) i q = true) := by
    rw [show B.gt = B.g + -(B.Γ.D B.o) from sub_eq_add_neg _ _]
    exact L.carry M C (fun q => by change Pic.dead _ i (turnV _ _ + 0) = true ↔ _; rw [add_zero]; rfl)
  have L₂ := Board.lostW (M := B.o - B.a) (r := r) (K := K) i6 dd L₁
  refine ⟨L₂, ?_⟩
  obtain ⟨z1, z2, -⟩ := dead_ahead 3 (by omega) i i6
  rcases (show i / 3 = 0 ∨ i / 3 = 1 by omega) with h | h
  · rw [h] at L₂; exact L₂
  · rw [h] at L₂
    refine L₂.back ao ?_ ?_
    · rw [F0, D0]; exact deadW_zone z1 (by decide) (by decide) (by decide) (by rw [h]; decide)
    · rw [F0, D0]; exact deadW_zone z2 (by decide) (by decide) (by decide) (by rw [h]; decide)

theorem Board.ends_turned {B : Board} (F : B.Fine) {k : ℕ} (k1 : B.a ≤ k) (k2 : k + 1 < B.n) (k3 : B.turned.D (k + 1) ≠ B.turned.D k) : ∀ j, j ≤ B.n → B.turned.p j ≠ B.turned.fin k := fun j hj h => by
  have M := motion (B.Γ.D B.o) (B.Γ.p B.o) 0
  have C : Carried (fun q => turnV (B.Γ.D B.o) (q - B.Γ.p B.o) + 0) (-(B.Γ.D B.o)) B.Γ B.turned := ⟨fun j => (add_zero _).symm, fun j => sub_eq_add_neg _ _⟩
  exact F.ends_ k k1 k2 (fun e => k3 (by change B.Γ.D (k + 1) - _ = B.Γ.D k - _; rw [e])) j hj (M.inj _ _ ((C.p j).symm.trans (h.trans (C.fin M k))))

/-- from the frame of the pictures back to the board -/
theorem Board.next_of_turned {B : Board} (F : B.Fine) {i σ c : ℕ} (i6 : i < 6) {D : ℤ × ℤ → Prop} (L : Lost B.turned B.gt B.a (B.o + i / 3) D) (H : Done1 B.turned B.gt B.a (B.o + i / 3) D σ wA c) : B.Next c := by
  have C' : Carried (fun q => turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) (- -(B.Γ.D B.o)) B.turned B.Γ :=
    ⟨fun j => by change B.Γ.p j = turnV (-(B.Γ.D B.o)) (turnV (B.Γ.D B.o) (B.Γ.p j - B.Γ.p B.o) - 0) + B.Γ.p B.o; rw [sub_zero, turnV_back, sub_add_cancel],
      fun j => by change B.Γ.D j = B.Γ.D j - B.Γ.D B.o + - -(B.Γ.D B.o); ring⟩
  have hD : ∀ q, (fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o) ↔ D q := fun q => by
    change D (turnV (B.Γ.D B.o) (turnV (-(B.Γ.D B.o)) (q - 0) + B.Γ.p B.o - B.Γ.p B.o)) ↔ _
    rw [add_sub_cancel_right, sub_zero, turnV_back']
  have H' := Done1.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) H (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  have L' := Lost.carry (Dead' := fun q => D (turnV (B.Γ.D B.o) (q - B.Γ.p B.o))) L (motion (-(B.Γ.D B.o)) 0 (B.Γ.p B.o)) C' hD
  rw [show B.gt + - -(B.Γ.D B.o) = B.g by unfold Board.gt; ring] at H' L'
  exact F.done L' (by omega) H'

theorem pos_of_two {R : List ℕ} (h1 : 1 ≤ R.headD 0) (h2 : ∀ q ∈ R.tail, 2 ≤ q) : ∀ x ∈ R, 1 ≤ x := by
  cases R with
  | nil => intro x hx; simp at hx
  | cons a R =>
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h1
    · have := h2 x hx; omega

set_option maxHeartbeats 1000000 in
/-- **The new plan for the first `k` rays, followed by the usable rest, leads to a new board.** -/
theorem Board.join_next {B : Board} {l : List ℕ} {r T N J₀ : ℕ} (F : B.Fine) (room : 9 ≤ B.rr) (h : B.Good l r T N J₀) (hJ : 20 * 616177 ≤ J₀) {k m i y kd : ℕ} {P : ℤ × ℤ} {d : ℤ} {R : List ℕ} (i6 : i < 6)
    (k1 : 1 ≤ k) (kl : k < l.length) (hm : m ≤ B.o - B.a) (p : Plan ⟨false, l.take k, 0⟩ B.back m T N i y kd P d R)
    (us : ∀ q ∈ (nodes (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k))).tail ++ tips (lastNode (0, 0) (dirs 0 (l.take k))) (dirs (-k) (l.drop k) ++ [-(l.length : ℤ)]),
      ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i q)
    (cheap' : ((y + restCost true 0 (l.drop k) + 26 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a))) : B.Next (y + restCost true 0 (l.drop k) + allow) := by
  have hl := h.rays
  have hL := h.lengths
  have ao := F.a_lt
  have on := B.o_lt
  have K := h.cls.kind
  obtain ⟨hT, hN⟩ := K.small
  have c4 : (if T = 1 then N else 3) < 4 := by split_ifs <;> omega
  have old : ((oldCost ⟨true, l, 0⟩ T N + 20 * 616177 : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) :=
    le_trans (Int.ofNat_le.2 (Nat.add_le_add_left hJ _)) h.cheap
  have dd : ∀ q, DeadW B.back (B.o - B.a) r (l.headD 0) i q → Pic.dead (if T = 1 then N else 3) i q = true := fun q hq => deadW_dead h.cls h.far i6 hq
  obtain ⟨L₁, L₀⟩ := Board.lost_whole (r := r) (K := l.headD 0) i6 hT hN dd (Board.lost_of F i6 room hl (Board.lengths_two hL) K old) ao
  obtain ⟨ltk, s1, s2, sn, two⟩ := Board.parts hl hL k1 kl
  have hX : l.drop k ≠ [] := by rw [← List.length_pos_iff, List.length_drop]; omega
  have l0 : 0 < (dirs 0 l).length := by have := hl.1; omega
  obtain ⟨S, hS⟩ : ∃ S : Setting B.n B.a B.o B.gt (dirs 0 l), S.Γ = B.turned := ⟨Board.setting hl (List.prefix_refl _) l0, rfl⟩
  obtain ⟨v, hv, con, fit⟩ := Board.join_fits h k1 kl hm p cheap'
  have con' : 0 < v → ∃ k, B.a ≤ k ∧ k ≤ B.o ∧ B.turned.p k = node P (dirs d R) v := fun v0 => by
    rcases con with ⟨A, a1, a2, a3, -⟩ | ⟨v1, -⟩
    · exact ⟨A + 1, a1, a2, a3⟩
    · omega
  clear con
  have al : ∀ t, 1 ≤ t → t ≤ ((dirs d R).drop v ++ dirs (-k) (l.drop k)).length → ¬ DeadW B.back (B.o - B.a) r (l.headD 0) i (node (node P (dirs d R) v) ((dirs d R).drop v ++ dirs (-k) (l.drop k)) t) :=
    fun t t1 t2 => Board.join_alive h i6 p us hv t1 t2
  -- the joined path as a list of rays
  obtain ⟨pre, q, l', b₀, e, b1, b2, b3, e5⟩ := drop_dirs (l := R) (d := d) (s := v) (by rwa [dirs_sum] at hv)
  obtain ⟨ex, st, c0, c1⟩ := Board.join_begins (l := l) S hS ao hm i6 p rfl rfl hX two dd hv con' e b1 b2 b3 rfl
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
      obtain ⟨r1, r2⟩ := Board.rim_front K ao i6 hm p hP
      exact ⟨r1, fun e he => r2 e (dd _ he)⟩
    · exact Or.inr ⟨by rw [F0]; exact deadW_zone (dead_front 3 (by omega) i i6) (by decide) (by decide) (by decide) (by dsimp only; omega), fun h => hP (h.symm.trans F0)⟩
  have tip1 : i / 3 = 1 → DeadW B.back (B.o - B.a) r (l.headD 0) i (S.Γ.fin B.o) := fun h3 => by
    unfold Walk.fin
    rw [hS, B.turned.step B.o on, F0, D0]
    exact deadW_zone ((dead_ahead 3 (by omega) i i6).2.2 (by omega)) (by decide) (by decide) (by decide) (by rw [h3]; decide)
  -- the joined path is short
  have short : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) + 1 + advance B.gt (S.Γ.p B.a) + ((0 + 1 : ℕ) : ℤ) < advance B.gt (S.Γ.p B.n) := by
    have a1 := new_big kd false p.two
    have a2 := p.cost_eq
    have pl : Beg.place ⟨false, l.take k, 0⟩ d = 0 := rfl
    rw [pl] at a2
    have a4 := short_arith a1 a2 (restCost_ge true (l.drop k) two) cheap'
    have a5 : b₀ + l'.sum ≤ R.sum := by rw [e, List.sum_append, List.sum_cons]; omega
    have a6 : ((b₀ + (l' ++ l.drop k).sum : ℕ) : ℤ) ≤ (R.sum : ℤ) + (l.drop k).sum := by
      rw [List.sum_append, ← Nat.cast_add]; exact Int.ofNat_le.2 (by omega)
    rw [hS, Board.turned_adv, Board.turned_adv]
    rw [show ((0 + 1 : ℕ) : ℤ) = 1 from rfl]
    linarith
  rw [← hS] at L₁ L₀
  have res := S.done_rel (κ := i / 3) (σ := 0) (by omega) L₀ L₁ tip1 (by have := hl.1; omega) (fun k' k1 k2 k3 j hj => by rw [hS] at k3 ⊢; exact Board.ends_turned F k1 (by omega) k3 j hj)
    fit b1 big st rim short (fun t t1 t2 => al t t1 (by rw [dirs_sum, List.sum_cons]; exact t2)) loopA monoA c0 c1
  rw [hS] at L₁ res
  exact Board.next_of_turned F i6 L₁ res

/-- **Lemma 8.2 with Lemmas 7.3 and 7.4, between boards**: every new plan of `whole_w`, a plan for the first rays followed by the usable rest included, leads to a new board that keeps the invariant. -/
theorem legalise_whole : ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.Good l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → B.PlanW l r T N i x → B.Next (x + allow) := by
  obtain ⟨J₁, H⟩ := legalise
  refine ⟨J₁ + 26 * 616177, fun B l r T N i x F room h i6 cheap' p => ?_⟩
  have m1 : ∀ z : ℕ, ((z + J₁ : ℕ) : ℤ) ≤ ((z + (J₁ + 26 * 616177) : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)
  have m2 : ∀ z : ℕ, ((z + 26 * 616177 : ℕ) : ℤ) ≤ ((z + (J₁ + 26 * 616177) : ℕ) : ℤ) := fun z => Int.ofNat_le.2 (Nat.add_le_add_left (Nat.le_add_left _ _) _)
  rcases p with ⟨m, kd, P, d, R, hm, p⟩ | ⟨k, m, y, kd, P, d, R, k1, kl, -, hm, p, rfl, us⟩
  · exact H B l T N i x { fine := F, room := room, plan := h.rays, pos := (lengths_pos h.lengths).2, pos' := Board.lengths_two h.lengths, cheap := (m1 _).trans h.cheap, cheap' := (m1 _).trans cheap'
                          step := i6, picture := ⟨m, kd, P, d, R, h.cls.kind, hm, p⟩ }
  · exact Board.join_next F room h (by omega) i6 k1 kl hm p us ((m2 _).trans cheap')

/-- **One unit, line A**: after the loss of any step of the unit there is a new board with a plan of the cost that (8.1) asks for.  `cs`: the costs of the new plans before the allowance. -/
theorem unit_whole (hb : BeginningsK) : ∃ J C : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Fine → 9 ≤ B.rr → B.Good l r T N J →
    let K := unitK ⟨true, l, 0⟩ N
    let ps := probs (losses K)
    (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧
      (∀ i, i < ps.length → ((cs.getD i 0 + J : ℕ) : ℤ) ≤ 616177 * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → B.Next (cs.getD i 0 + allow)) ∧ (∀ i, i < ps.length → cs.getD i 0 ≤ oldCost ⟨true, l, 0⟩ T N + C) ∧
      (List.zipWith (fun p c => p * (c + allow)) ps cs).sum + full (losses K) * (1000 * edgesK K) ≤
        oldCost ⟨true, l, 0⟩ T N * ps.sum + full (losses K) * H wA K T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) := by
  obtain ⟨J₁, C, W⟩ := whole_w hb
  obtain ⟨J₂, L⟩ := legalise_whole
  refine ⟨J₁ + J₂, C, fun B l r T N F room h => ?_⟩
  intro K ps
  rcases W B l r T N (h.mono (Nat.le_add_right _ _)) with s | ⟨cs, c1, c2, c4, c3⟩
  · exact Or.inl s
  · refine Or.inr ⟨cs, c1, fun i hi ch => ?_, c4, c3⟩
    have i6 : i < 6 := lt_of_lt_of_le hi (probs_six _)
    exact L B l r T N i _ F room (h.mono (Nat.le_add_left _ _)) i6 (le_trans (Int.ofNat_le.2 (Nat.add_le_add_left (Nat.le_add_left _ _) _)) ch) (c2 i hi)

end KagomeFront
