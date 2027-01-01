/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.NotLegal

/-! # `not_legalises`: the refutation of `Legalises (QFitWas K₀)` on the boards of NotLegal.lean

Whatever the new plan is: let `k` be the first node at which it leaves the old path.  If `k` lies before the front, the first step of the old edge at `k` stays cut (it is outside of the patch of the lost step) and begins on
the new path: against `only`.  If the new path goes on to the front, the lost cell contains all six triangles at the front: against `clear` or `chain`. -/

namespace KagomeFront

open Win

theorem org0 (X : ℤ × ℤ) (d : ℕ) : org X d 0 = (3 * X.1, 3 * X.2) := by simp [org, go]
theorem mem_fine0 {s : Win.Step} {Y : ℤ × ℤ} : s ∈ Win.fine Y 0 ↔ s.2 = 0 ∧ s.1.2 = 3 * Y.2 ∧ (s.1.1 = 3 * Y.1 ∨ s.1.1 = 3 * Y.1 + 1 ∨ s.1.1 = 3 * Y.1 + 2) := by
  obtain ⟨⟨a, b⟩, k⟩ := s
  simp [Win.fine, Win.stp, org, go, U, Prod.ext_iff]; omega
theorem mem_fine1 {s : Win.Step} {Y : ℤ × ℤ} : s ∈ Win.fine Y 1 ↔ s.2 = 1 ∧ s.1.1 = 3 * Y.1 ∧ (s.1.2 = 3 * Y.2 ∨ s.1.2 = 3 * Y.2 + 1 ∨ s.1.2 = 3 * Y.2 + 2) := by
  obtain ⟨⟨a, b⟩, k⟩ := s
  simp [Win.fine, Win.stp, org, go, U, Prod.ext_iff]; omega
/-- a step belongs to one coarse edge only -/
theorem first_step {P Y : ℤ × ℤ} {d e : ℕ} (hd : d = 0 ∨ d = 1) (he : e < 6) (h : Win.stp (3 * P.1, 3 * P.2) d ∈ Win.fine Y e) : (Y = P ∧ e = d) ∨ (Y = (P.1 + (U d).1, P.2 + (U d).2) ∧ e = d + 3) := by
  rcases hd with rfl | rfl <;> interval_cases e <;> simp [Win.fine, Win.stp, org, go, U, Prod.ext_iff] at h ⊢ <;> omega

theorem inWin_near {M : Set Win.Step} {p : ℤ × ℤ} {d : ℕ} {T : Tri} (w : InWin M p d T) : Near p d T := by cases w <;> assumption
theorem far_patch : ∀ T ∈ patch 0, T.1.1 ≤ -3 → 1 ≤ T.1.2 := by decide +kernel

/-- the six triangles at the begin of the lost step are lost, if no other step there is cut but the one behind it -/
theorem star_all {C : Set Win.Step} {p : ℤ × ℤ} (h1 : Win.stp p 1 ∉ C) (h2 : Win.stp p 2 ∉ C) (h4 : Win.stp p 4 ∉ C) (h5 : Win.stp p 5 ∉ C) : ∀ T ∈ Win.star p, InWin C p 0 T := by
  obtain ⟨x, y⟩ := p
  have near : ∀ T ∈ Win.star (x, y), Near (x, y) 0 T := by
    intro T hT
    simp only [Win.star, List.mem_cons, List.not_mem_nil, or_false] at hT
    rcases hT with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Near, sub_self, sub_sub_cancel_left, add_sub_cancel_left] <;> decide +kernel
  have a0 : InWin C (x, y) 0 ((x, y), true) := .seed _ (near _ (by simp [Win.star])) (by simp [Win.stp, sides])
  have b0 : InWin C (x, y) 0 ((x + 1, y - 1), false) := .seed _ (near _ (by simp [Win.star])) (by simp [Win.stp, sides])
  have a1 : InWin C (x, y) 0 ((x, y), false) := .pass _ _ (Win.stp (x, y) 1) a0 (by simp [Win.stp, sides]) h1 (by simp [Win.stp, sides]) (near _ (by simp [Win.star]))
  have a2 : InWin C (x, y) 0 ((x - 1, y), true) := .pass _ _ (Win.stp (x, y) 2) a1 (by simp [Win.stp, sides]) h2 (by simp [Win.stp, sides]) (near _ (by simp [Win.star]))
  have b1 : InWin C (x, y) 0 ((x, y - 1), true) := .pass _ _ (Win.stp (x, y) 5) b0 (by simp [Win.stp, sides, go, U, Prod.ext_iff]; try omega) h5 (by simp [Win.stp, sides, go, U, Prod.ext_iff]; try omega) (near _ (by simp [Win.star]))
  have b2 : InWin C (x, y) 0 ((x, y - 1), false) := .pass _ _ (Win.stp (x, y) 4) b1 (by simp [Win.stp, sides, go, U, Prod.ext_iff]; try omega) h4 (by simp [Win.stp, sides, go, U, Prod.ext_iff]; try omega) (near _ (by simp [Win.star]))
  intro T hT
  simp only [Win.star, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [a0, a2, b1, a1, b2, b0]

theorem star_of_side {p : ℤ × ℤ} {e : ℕ} (he : e < 6) {T : Tri} (h : Win.stp p e ∈ sides T) : T ∈ Win.star p := by
  obtain ⟨x, y⟩ := p; obtain ⟨⟨a, b⟩, t⟩ := T
  interval_cases e <;> cases t <;> simp [Win.stp, go, U, sides, Win.star, Prod.ext_iff] at h ⊢ <;> omega

theorem seed_near (p : ℤ × ℤ) {e : ℕ} (he : e < 6) : ∃ T, Near p e T ∧ Win.stp p e ∈ sides T := by
  obtain ⟨x, y⟩ := p
  have n : ∀ a b x' y' : ℤ, ∀ t, ((a, b), t) ∈ patch e → x' = x + a → y' = y + b → Near (x, y) e ((x', y'), t) := fun a b x' y' t h h1 h2 => by
    subst h1; subst h2; simpa only [Near, add_sub_cancel_left] using h
  interval_cases e
  · exact ⟨((x, y), true), n 0 0 _ _ _ (by decide +kernel) (by omega) (by omega), by simp [Win.stp, sides]⟩
  · exact ⟨((x, y), true), n 0 0 _ _ _ (by decide +kernel) (by omega) (by omega), by simp [Win.stp, sides]⟩
  · exact ⟨((x, y), false), n 0 0 _ _ _ (by decide +kernel) (by omega) (by omega), by simp [Win.stp, sides]⟩
  · exact ⟨((x - 1, y), true), n (-1) 0 _ _ _ (by decide +kernel) (by omega) (by omega), by simp [Win.stp, sides, go, U, Prod.ext_iff]; try omega⟩
  · exact ⟨((x, y - 1), true), n 0 (-1) _ _ _ (by decide +kernel) (by omega) (by omega), by simp [Win.stp, sides, go, U, Prod.ext_iff]; try omega⟩
  · exact ⟨((x, y - 1), true), n 0 (-1) _ _ _ (by decide +kernel) (by omega) (by omega), by simp [Win.stp, sides, go, U, Prod.ext_iff]; try omega⟩

/-- a node of the path is not strictly on its right -/
theorem Board.Right.off {t : Board} {v : ℤ × ℤ} (h : t.Right v) {j : ℕ} (hj : j ≤ t.n) : t.Γ.p j ≠ v := by
  obtain ⟨y, -, -, m, W, F⟩ := h
  have := F.off m F.lt le_rfl j hj; rwa [F.ends] at this

/-- **`Legalises (QFit K₀)` was false as written**, for every `K₀` below the boards (the `K'` of the text comes from below to `e_0 = (0, 0)`), whatever `J` and the new plans are. -/
theorem not_legalises {K₀ : Set Win.Step} (hK : ∀ s ∈ K₀, s.1.2 < 0) : ¬ Legalises (QFitWas K₀) := by
  rintro ⟨J, L⟩
  obtain ⟨M, hM⟩ : ∃ M, M = J + 60 := ⟨_, rfl⟩
  have hc := Zig.cost_le
  have ch : ((Zig.cost + J : ℕ) : ℤ) ≤ 616177 * (advance (Zig.board M).g ((Zig.board M).Γ.p (Zig.board M).n) - advance (Zig.board M).g ((Zig.board M).Γ.p (Zig.board M).a)) := by
    change _ ≤ 616177 * (advance 0 (Zig.P M (2 * M + 10)) - advance 0 (Zig.P M 1))
    rw [Zig.adv0, Zig.adv0]; have a := Zig.P_at (M := M) (2 * M + 10); have b := Zig.P_at (M := M) 1; push_cast; omega
  obtain ⟨t, ⟨y, R⟩, -, -, l', T', N', -, -, -, -, -, -, q⟩ := L (Zig.board M) [9] 1 1 1 0 Zig.cost (Zig.fine (by omega)) Zig.room (Zig.good J (by omega)) (by omega) ch (Zig.plan (by omega))
  have F := q ⟨∅, (Zig.board M).chainCut⟩ ⟨fun s h => h, fun s h => Or.inl h, fun X d _ u _ => ⟨fun T _ h => False.elim h, fun T _ T' h => False.elim h⟩, fun X d _ h => False.elim (h fun u _ => ⟨fun T _ h => False.elim h, fun T _ T' h => False.elim h⟩)⟩
  have PO := Zig.P_at (M := M) (2 * M + 1)
  have hw : (Zig.board M).stepAt 0 = ((3 * ((M : ℤ) + 1), 3 * (M : ℤ)), 0) := by
    have D0 : Zig.D M (2 * M + 1) = 0 := by have := Zig.D_at (M := M) (2 * M + 1); omega
    have e : Zig.P M (2 * M + 1) = ((M : ℤ) + 1, (M : ℤ)) := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    change (org (Zig.P M (2 * M + 1) + if 0 / 3 = 0 then 0 else u (Zig.D M (2 * M + 1))) (dir6 (Zig.D M (2 * M + 1))) (0 % 3), dir6 (Zig.D M (2 * M + 1))) = _
    rw [D0, e]
    show (org (((M : ℤ) + 1, (M : ℤ)) + 0) 0 0, 0) = _
    simp [org, go]
  have cut : ∀ s ∈ (Zig.board M).chainCut, s.2 = 0 ∨ s.2 = 1 ∧ s.1.1 ≤ 3 * M := by
    rintro s ⟨k, k1, k2, h⟩
    change k < 2 * M + 1 at k2
    change s ∈ Win.fine (Zig.P M k) (dir6 (Zig.D M k)) ∨ Zig.D M (k + 1) ≠ Zig.D M k ∧ s ∈ Win.fine (Zig.P M (k + 1)) (dir6 (Zig.D M k)) at h
    have a := Zig.P_at (M := M) k; have b := Zig.P_at (M := M) (k + 1)
    rcases Zig.D_at (M := M) k with ⟨r, c⟩ | ⟨r, c⟩
    · rw [r, show dir6 1 = 1 by decide, mem_fine1, mem_fine1] at h; right; omega
    · rw [r, show dir6 0 = 0 by decide, mem_fine0, mem_fine0] at h; left; omega
  have hwin : ∀ T ∈ Win.star (3 * ((M : ℤ) + 1), 3 * (M : ℤ)), T ∈ (⟨∅, (Zig.board M).chainCut⟩ : Cell).win ((Zig.board M).stepAt 0) := by
    intro T hT
    rw [hw]
    refine star_all (C := (Zig.board M).chainCut) (fun h => ?_) (fun h => ?_) (fun h => ?_) (fun h => ?_) T hT <;> have := cut _ h <;> simp [Win.stp, go, U] at this <;> omega
  have Rp : ∀ i, i ≤ y → t.Γ.p i = Zig.P M i := R.p
  have RD : ∀ i, i < y → t.Γ.D i = Zig.D M i := R.D
  have ta : t.a = 1 := R.a
  have y1 : 1 ≤ y := R.a_le
  have to1 := R.o_ge; have to2 := R.o_le; have tn := t.o_lt
  have pa : ∀ m, (∀ i, i < m → i < t.n ∧ t.Γ.D i = Zig.D M i) → t.Γ.p m = Zig.P M m := by
    intro m; induction m with
    | zero => exact fun _ => Rp 0 (Nat.zero_le _)
    | succ m ih => exact fun h => by rw [t.Γ.step m (h m (by omega)).1, ih fun i hi => h i (by omega), (h m (by omega)).2, ← Zig.step]
  have goal : (t.Γ.p t.n).1 = M + 10 := by
    have g := R.goal
    change advance 0 (t.Γ.p t.n) = advance 0 (Zig.P M (2 * M + 10)) at g
    rw [Zig.adv0, Zig.adv0] at g; have a := Zig.P_at (M := M) (2 * M + 10); omega
  by_cases hA : ∀ i, i < 2 * M + 1 → i < t.n ∧ t.Γ.D i = Zig.D M i
  · have pO := pa (2 * M + 1) hA
    have ho : 2 * M + 1 < t.n := by
      have a := (hA (2 * M) (by omega)).1
      rcases Nat.lt_or_ge (2 * M + 1) t.n with h | h
      · exact h
      · have e : t.n = 2 * M + 1 := by omega
        have e' : (t.Γ.p t.n).1 = (t.Γ.p (2 * M + 1)).1 := congrArg (fun j => (t.Γ.p j).1) e
        rw [goal, pO] at e'; omega
    have he := dir6_lt (t.Γ.D (2 * M + 1))
    have eO : org (t.Γ.p (2 * M + 1)) (dir6 (t.Γ.D (2 * M + 1))) 0 = (3 * ((M : ℤ) + 1), 3 * (M : ℤ)) := by
      rw [org0, pO]; exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)
    by_cases c : t.o ≤ 2 * M + 1
    · obtain ⟨T, n1, n2⟩ := seed_near (3 * ((M : ℤ) + 1), 3 * (M : ℤ)) he
      have op := F.clear (t.Γ.p (2 * M + 1)) (dir6 (t.Γ.D (2 * M + 1))) ⟨2 * M + 1, c, ho, rfl, Or.inl rfl⟩ 0 (by omega)
      exact op.tri T (InWin.seed T (by rw [eO]; exact n1) (by rw [eO]; exact n2)) (Or.inr (hwin T (star_of_side he n2)))
    · obtain ⟨-, T, h1, h2⟩ := F.chain (Win.stp (org (t.Γ.p (2 * M + 1)) (dir6 (t.Γ.D (2 * M + 1))) 0) (dir6 (t.Γ.D (2 * M + 1)))) ⟨2 * M + 1, by omega, by omega, Or.inl (by simp [Win.fine])⟩
      rw [eO] at h1
      exact h2 (hwin T (star_of_side he h1))
  · classical
    have ex : ∃ i, i < 2 * M + 1 ∧ ¬ (i < t.n ∧ t.Γ.D i = Zig.D M i) := by
      by_contra h; exact hA fun i hi => by
        by_contra h'; exact h ⟨i, hi, h'⟩
    obtain ⟨k, ⟨k1, k2⟩, kmin⟩ : ∃ k, (k < 2 * M + 1 ∧ ¬ (k < t.n ∧ t.Γ.D k = Zig.D M k)) ∧ ∀ i, i < k → ¬ (i < 2 * M + 1 ∧ ¬ (i < t.n ∧ t.Γ.D i = Zig.D M i)) := ⟨Nat.find ex, Nat.find_spec ex, fun i h => Nat.find_min ex h⟩
    have ag : ∀ i, i < k → i < t.n ∧ t.Γ.D i = Zig.D M i := fun i hi => by
      by_contra c; exact kmin i hi ⟨by omega, c⟩
    have pk := pa k ag
    have Pk := Zig.P_at (M := M) k
    have sk := Zig.sum (M := M) k
    have kn : k < t.n := by
      by_contra c
      rcases Nat.eq_zero_or_pos k with rfl | k0
      · omega
      · have a := (ag (k - 1) (by omega)).1
        have e : t.n = k := by omega
        have e' : (t.Γ.p t.n).1 = (t.Γ.p k).1 := congrArg (fun j => (t.Γ.p j).1) e
        rw [goal, pk] at e'; omega
    have kd : t.Γ.D k ≠ Zig.D M k := fun e => k2 ⟨kn, e⟩
    have yk : y ≤ k := by by_contra c; exact kd (RD k (by omega))
    have tr := t.Γ.turn (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega, (ag (k - 1) (by omega)).2] at tr
    have Dk := Zig.D_at (M := M) k; have Dk' := Zig.D_at (M := M) (k - 1)
    obtain ⟨d, hd, dd⟩ : ∃ d : ℕ, (d = 0 ∨ d = 1) ∧ Zig.D M k = d := by
      rcases Zig.D_or (M := M) k with h | h
      · exact ⟨0, Or.inl rfl, by simpa using h⟩
      · exact ⟨1, Or.inr rfl, by simpa using h⟩
    have dk : dir6 (Zig.D M k) = d := by rw [dd]; rcases hd with rfl | rfl <;> decide
    have inz : Win.stp (3 * (Zig.P M k).1, 3 * (Zig.P M k).2) d ∈ ((⟨∅, (Zig.board M).chainCut⟩ : Cell).lose ((Zig.board M).stepAt 0)).M := by
      refine ⟨⟨k, by show 1 ≤ k; omega, k1, Or.inl ?_⟩, ((3 * (Zig.P M k).1, 3 * (Zig.P M k).2), true), by rcases hd with rfl | rfl <;> simp [Win.stp, sides], fun h => ?_⟩
      · change _ ∈ Win.fine (Zig.P M k) (dir6 (Zig.D M k)); rw [dk]; simp [Win.fine, org0]
      · rw [hw] at h
        have a : 3 * (Zig.P M k).1 - 3 * ((M : ℤ) + 1) ≤ -3 → 1 ≤ 3 * (Zig.P M k).2 - 3 * (M : ℤ) := far_patch _ (inWin_near (M := (Zig.board M).chainCut) (p := (3 * ((M : ℤ) + 1), 3 * (M : ℤ))) (d := 0) h)
        have a' := a (by omega)
        omega
    rcases F.only _ inz with ⟨k', a1, a2, h⟩ | h | ⟨X, d', d6, h, r1, r2⟩
    · rcases h with h | ⟨-, h⟩
      · have pk' := pa k' fun i hi => ag i (by omega)
        have sk' := Zig.sum (M := M) k'
        rcases first_step hd (dir6_lt _) h with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · have : k' = k := by
            rw [pk'] at e1; rw [e1] at sk'; omega
          rw [this] at e2
          unfold dir6 at e2; omega
        · rw [pk'] at e1; rw [e1] at sk'
          rcases hd with rfl | rfl <;> simp only [U] at sk' <;> omega
      · rcases Nat.lt_or_ge k' k with c | c
        · have pk' := pa (k' + 1) fun i hi => ag i (by omega)
          have sk' := Zig.sum (M := M) (k' + 1)
          rcases first_step hd (dir6_lt _) h with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · rw [pk'] at e1; rw [e1] at sk'
            have : k' = k - 1 := by push_cast at sk'; omega
            rw [this, (ag (k - 1) (by omega)).2] at e2; unfold dir6 at e2; omega
          · rw [pk'] at e1; rw [e1] at sk'
            rcases hd with rfl | rfl <;> simp only [U] at sk' <;> push_cast at sk' <;> omega
        · have : k' = k := by omega
          rw [this] at h
          rcases first_step hd (dir6_lt _) h with ⟨e1, e2⟩ | ⟨e1, e2⟩
          · exact t.Γ.simple k (k + 1) (by omega) (by omega) (pk.trans e1.symm)
          · rw [t.Γ.step k kn, pk, u_dir6, e2] at e1
            have e3 := congrArg Prod.fst e1; have e4 := congrArg Prod.snd e1
            rcases hd with rfl | rfl <;> simp [U] at e3 e4 <;> omega
    · have := hK _ h
      rcases hd with rfl | rfl <;> simp [Win.stp] at this <;> omega
    · rcases first_step hd d6 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact r1.off kn.le (pk.trans e1.symm)
      · refine r2.off kn.le (pk.trans ?_)
        rw [e1, e2]
        rcases hd with rfl | rfl <;> refine Prod.ext ?_ ?_ <;> simp [U]

end KagomeFront

#print axioms KagomeFront.not_legalises
