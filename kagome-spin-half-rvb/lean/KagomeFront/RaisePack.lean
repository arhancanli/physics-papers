/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaisePre
import KagomeFront.RaiseSeen

/-! # The straight board of a raise, and its base path -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem pack_of {c : Params} {K Kf : ℝ} {Λ : Law} {s : State c K Kf Λ} {B₁ : Board} {z : ℕ} (Q : RaiseCorner s B₁ z) (h4 : s.ph ≤ 4) (p3 : s.ph ≠ 3) (E : s.B.Tagged s.tag) (U : s.B.Base s.ph) (lo : s.B.Low) (N M : ℕ) (hM : s.B.n + 8 ≤ M) :
    ∃ (A : ℕ) (b : Walk A) (T : B₁.Turn b s.B.a (z - s.B.a) M), T.board.Fine ∧ advance (s.B.g + 1) (b.p 0) ≤ -(N : ℤ) ∧ (s.ph ≤ 2 → ∀ i, i < A → b.D i = 1 ∨ b.D i = 2) ∧ (3 ≤ s.ph → ∀ i, i < A → b.D i = 4) ∧
      (s.ph = 0 → (∀ i, i ≤ A → b.p i = ((s.B.Γ.p s.B.a).1, (s.B.Γ.p s.B.a).2 - ((A : ℤ) - i))) ∧ b.D (A - 1) = 1) ∧
      (1 ≤ s.ph → (∀ i, i < A → (∃ i', i' < s.B.a ∧ b.p i = s.B.Γ.p i') ∨ advance s.B.g (b.p i) < advance s.B.g (s.B.Γ.p 0)) ∧ b.D (A - 1) = s.B.Γ.D (s.B.a - 1)) ∧
      (1 ≤ s.ph → s.ph ≤ 2 → ∀ i, i < A → (∃ i', i' < s.B.a ∧ b.p i = s.B.Γ.p i') ∨ (b.p i).2 < (s.B.Γ.p 0).2 ∧ ((b.p i).1 = (s.B.Γ.p 0).1 ∨ (b.p i).2 ≤ (s.B.Γ.p 0).2 - N)) ∧
      (s.ph = 4 → (N : ℤ) ≤ (b.p 0).2) := by
  obtain ⟨F₁, hp, hD, hg, ha, hn', o1, o2, z1, z2, z0, z3, zo, zf, z4, b1, b2, a2, -, zn, ray, tips⟩ := Q
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have on := s.B.o_lt; have a0 := s.B.a_pos
  have pl : s.ph = 0 → ∀ i, B₁.a ≤ i → i < B₁.n → 0 ≤ B₁.Γ.D i := fun p i i1 i2 => by
    rw [hD]
    rcases Nat.lt_or_ge i s.B.o with q | q
    · have := E i (by omega) q; omega
    · have := s.B.plan_ge (s.B.n - i - 1) i (by omega) q; rw [g, p] at this; exact this
  have gp : B₁.g = (s.ph : ℤ) := by rw [hg, g]
  have pack := base_choice B₁ s.ph N M z F₁ h4 p3 gp ⟨fun p i hi => by rw [hD]; exact U.1 p i (by omega), fun p q i hi => by rw [hD]; exact U.2.1 p q i (by omega), fun p i hi => by rw [hD]; exact U.2.2 p i (by omega)⟩
    (by unfold Board.Low at lo ⊢; rw [hD, hg, ha]; exact lo) pl z1 (by omega) (by rw [hD, hg]; exact z3 z le_rfl z2) (fun e => by rw [hD, hg]; exact z4 e) (by rw [hD, hg]; exact b1) (by rw [hD, hg]; exact b2)
    (fun i t hi ht => by rw [hp, hp, hg]; exact ray 0 (by omega) i hi t ht) tips (by omega)
  rw [ha, hg] at pack
  simp only [hp, hD] at pack
  exact pack

/-- the base path of the new board -/
theorem foot_of {B t : Board} {N ph A : ℕ} {b : Walk A} (ta : t.a = A) (gT : t.g = B.g + 1) (A1 : 1 ≤ A) (g : B.g = ph) (U : B.Base ph) (pl' : ph = 0 → ∀ i, B.a ≤ i → i < B.n → 0 ≤ B.Γ.D i) (bp : ∀ i, i ≤ A → t.Γ.p i = b.p i) (bD : ∀ i, i < A → t.Γ.D i = b.D i)
    (q0 : advance (B.g + 1) (b.p 0) ≤ -(N : ℤ)) (qn : (N : ℤ) ≤ advance (B.g + 1) (t.Γ.p t.n))
    (qc : ph = 0 → (∀ i, i ≤ A → b.p i = ((B.Γ.p B.a).1, (B.Γ.p B.a).2 - ((A : ℤ) - i))) ∧ b.D (A - 1) = 1)
    (qb : 1 ≤ ph → (∀ i, i < A → (∃ i', i' < B.a ∧ b.p i = B.Γ.p i') ∨ advance B.g (b.p i) < advance B.g (B.Γ.p 0)) ∧ b.D (A - 1) = B.Γ.D (B.a - 1))
    (ql : 1 ≤ ph → ph ≤ 2 → ∀ i, i < A → (∃ i', i' < B.a ∧ b.p i = B.Γ.p i') ∨ (b.p i).2 < (B.Γ.p 0).2 ∧ ((b.p i).1 = (B.Γ.p 0).1 ∨ (b.p i).2 ≤ (B.Γ.p 0).2 - N))
    (qt : ph = 4 → (N : ℤ) ≤ (b.p 0).2) : RaiseFoot N ph B t := by
  subst ta
  have a0 := B.a_pos; have al := B.a_le; have on := B.o_lt
  refine ⟨fun v bv => ?_, fun p => ?_, fun p => ⟨fun i hi => ?_, ?_⟩, fun p1 p2 i hi => ?_, fun p => ?_⟩
  · rw [gT, bp 0 (Nat.zero_le _)]
    have h1 := bv.ge (B.g + 1); have h2 := bv (B.g + 1)
    omega
  · obtain ⟨c1, c2⟩ := qc p
    have g0 : B.g = 0 := by rw [g, p]; rfl
    have str : ∀ i, i < B.a → B.Γ.D i = 0 := U.1 p
    have pl' := pl' p
    have Upp := B.Γ.upper (d := 0) a0 str (fun i hi => by have := B.base i hi; rwa [g0] at this) pl'
    have run : ∀ i, i ≤ B.a → B.Γ.p i = ((B.Γ.p B.a).1 - ((B.a : ℤ) - i), (B.Γ.p B.a).2) := by
      have key : ∀ m i, i + m = B.a → B.Γ.p i = ((B.Γ.p B.a).1 - (m : ℤ), (B.Γ.p B.a).2) := by
        intro m
        induction m with
        | zero => intro i hi; rw [show i = B.a by omega]; exact Prod.ext (by simp) rfl
        | succ m ih =>
          intro i hi
          have a := ih (i + 1) (by omega)
          rw [B.Γ.step i (by omega), str i (by omega), uZero] at a
          have a1 := congrArg Prod.fst a; have a2 := congrArg Prod.snd a
          rw [Prod.fst_add] at a1; rw [Prod.snd_add] at a2
          (try dsimp only at a1 a2)
          exact Prod.ext (by push_cast; (try dsimp only); omega) (by (try dsimp only); omega)
      intro i hi
      rw [key (B.a - i) i (by omega), Nat.cast_sub hi]
    refine ⟨g0, fun i hi => ?_, ?_, str _ (by omega), pl' _ le_rfl (by omega), fun j j1 j2 => ?_, fun v v2 v0 v1 => ?_⟩
    · rw [bp i hi, c1 i hi]
    · rw [bD _ (by omega)]; exact c2
    · have := Upp j j1 j2
      rw [show (0 : ℤ) + 2 = 2 by norm_num, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at this
      exact this
    · rw [(adv_xy _).1, (adv_xy _).1, run 0 (Nat.zero_le _)] at v0
      push_cast at v0; (try dsimp only at v0)
      refine ⟨((B.a : ℤ) - ((B.Γ.p B.a).1 - v.1)).toNat, by omega, ?_⟩
      rw [run _ (by omega), Int.toNat_of_nonneg (by omega)]
      exact Prod.ext (by (try dsimp only); ring) v2.symm
  · rw [bp i hi.le]; exact (qb p).1 i hi
  · rw [bD _ (by omega)]; exact (qb p).2
  · rw [bp i hi.le]; exact ql p1 p2 i hi
  · rw [bp 0 (Nat.zero_le _)]; exact qt p

end KagomeFront

#print axioms KagomeFront.pack_of
#print axioms KagomeFront.foot_of
