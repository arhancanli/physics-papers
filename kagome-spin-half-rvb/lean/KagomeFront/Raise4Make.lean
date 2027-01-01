/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Str
import KagomeFront.RaiseWay

/-! # The state after the raise 3 to 4

`make4`: from the premises of the field `turn` at `ph = 3` (law `lawF`, `Round`, `Sector`, `Due`) a raised state `t` with `Pair4 N s.B t.B`, for every `N` that bounds the old chain.  The cut is at the LAST node on `x = 0` (`last_cross`), the base path is the column from above (`turn_h_fine`), the state is `board_law` and, if the last corner of the old plan is the new front, `way_off`, `Board.bend`, `bend_state`. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {ι : Type*} [Fintype ι]

/-- **the raised state** -/
theorem make4 (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (big : 32 ≤ c.n / 1048576) (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (p : s.ph = 3)
    (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) (N : ℕ) (hs : ∀ i, s.B.a ≤ i → i ≤ s.B.o → Bd ((N : ℤ) - 1) (s.B.Γ.p i)) :
    ∃ (t : State c K Kf (lawF f c.n)) (q₀ fr z cc : ℕ), TurnMove s t ∧ Pair4 N s.B t.B q₀ fr z cc := by
  have h4 : s.ph ≤ 4 := by omega
  obtain ⟨E, U, -, -, l, T₁, N₁, So, -⟩ := s.legal.2 ns (by omega)
  have F := So.fine
  have al := F.a_lt; have on := s.B.o_lt; have a0 := s.B.a_pos
  obtain ⟨a', Cu⟩ := cut3 Rm hf big C p ns R S d E U al
  obtain ⟨B₁, z, Se⟩ := seen3 Rm K3 hf C p ns tn sf R S d
  obtain ⟨t, A, M, MV, HF', ta, tN, nM, ry', rD'⟩ := straight4 P Rm hη hK K3 hf h2 C p ns tn sf R S d F N hs Cu Se
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have g3 : s.B.g = 3 := by rw [g, p]; rfl
  have g4 : s.B.g + 1 = 4 := by rw [g3]; norm_num
  have aa := Cu.aa; have a5 := Cu.a5; have b1 := Se.b1; have b2 := Se.b2; have z1 := Se.z1; have z2 := Se.z2; have o1 := Se.o1; have o2 := Se.o2; have zn := Se.zn; have old := Cu.old
  by_cases bc : B₁.o = z ∧ s.B.Γ.D (z - 1) = s.B.g + 1
  swap
  · -- the straight plan
    refine ⟨t, a', B₁.o, z, 0, MV, ?_⟩
    have fm : Form4 N s.B t.B a' B₁.o z 0 := ⟨HF', Or.inr ⟨rfl, fun e => by by_contra q; exact bc ⟨e, by omega⟩⟩, by rw [ta, rD' _ le_rfl]; simp, fun i i1 _ => by rw [ta]; exact rD' _ (by omega)⟩
    refine ⟨fm, fun i i1 i2 j hj => ?_, fun k q1 q2 ne i i1 i2 => ?_⟩
    · rw [ta, ry']; exact Se.ray 0 (by omega) j (by omega) i i1
    · rw [ta, ry']; exact (Se.tipo k i q1 (by omega) ne i1).symm
  · -- the way out
    obtain ⟨fz, dz⟩ := bc
    have pe := MV.ph
    obtain ⟨Et, -, -, -, l', T', N', So', -⟩ := t.legal.2 MV.start (by omega)
    have Ft := So'.fine
    have Rt : Round t := by
      obtain ⟨a'', m, c1, c2, c3, c4, c5⟩ := MV.chain
      intro i i1 i2 i3
      obtain ⟨i', rfl⟩ : ∃ i', i = t.B.a + i' := ⟨i - t.B.a, by omega⟩
      obtain ⟨d1, d2⟩ := c5 i' (by omega)
      rw [d2] at i3
      rw [d1, d2]; exact R (a'' + i') (by omega) (by omega) i3
    have tZ : t.B.o = A + (z - a') := by have := HF'.o; rw [ta, fz] at this; exact this
    have gt' : t.B.g = s.B.g + 1 := HF'.gt.trans g4.symm
    have st : ∀ k, t.B.o ≤ k → k < t.B.n → t.B.Γ.D k = t.B.g := fun k a _ => by rw [gt']; exact rD' k (by omega)
    have la : t.B.Γ.D (t.B.o - 1) = t.B.g := by
      have := HF'.D (z - 1 - a') (by omega)
      rw [show a' + (z - 1 - a') = z - 1 by omega, dz, show t.B.a + (z - 1 - a') = t.B.o - 1 by omega] at this
      rw [this, gt']
    have pz : t.B.Γ.p t.B.o = s.B.Γ.p z := by have := ry' 0; rw [ku_zero, Nat.add_zero, ← tZ] at this; exact this
    have hz : 7 ≤ advance (s.B.g + 1) (s.B.Γ.p z) := by
      have past := d.2.2
      have a := av_next s.B.g (s.B.Γ.p s.B.o)
      have b : ((8 : ℤ) : ℝ) ≤ av (s.B.g + 1) (s.B.Γ.p s.B.o) := by rw [a]; push_cast; linarith
      unfold av at b
      have b := Int.cast_le.1 b
      have l := (s.B.Γ.lip (s.B.g + 1) z (s.B.o - z) (by omega)).2
      rw [show z + (s.B.o - z) = s.B.o by omega] at l
      omega
    have xz : (s.B.Γ.p z).1 ≤ -2 := by
      have q := (S (by change s.ph ≤ 5; omega)).2
      rw [dir_g, g3] at q
      change c.n / 524288 ≤ ((advance 3 (s.B.Γ.p s.B.o) : ℤ) : ℝ) at q
      have q : ((3 : ℤ) : ℝ) ≤ ((advance 3 (s.B.Γ.p s.B.o) : ℤ) : ℝ) := le_trans (by push_cast; linarith) q
      have q := Int.cast_le.1 q
      have l := (s.B.Γ.lip 3 z (s.B.o - z) (by omega)).2
      rw [show z + (s.B.o - z) = s.B.o by omega] at l
      rw [(adv_xy _).2.2.2.1] at q l
      rw [(adv_xy _).2.2.2.1] at l
      omega
    obtain ⟨q1, q2, q3⟩ := way_off Rm big (by omega) (by omega) Rt Et Ft st la (by rw [pz, gt']; exact hz)
    obtain ⟨B', hg', hn2, ha', ho', hp2, hD2, hr, D0, D1, F'⟩ := t.B.bend Ft st la q1 q2 q3
    obtain ⟨t', M', eB'⟩ := bend_state P Rm hη hK h2 C ns S MV F' hg' hn2 ha' ho' hp2 hD2 hr D0 D1 st (by omega)
    refine ⟨t', a', B₁.o, z, 1, M', ?_⟩
    rw [eB']
    have fm : Form4 N s.B B' a' B₁.o z 1 := ⟨HF'.bend fz hg' hn2 ha' ho' hp2 hD2 hr F', Or.inl ⟨rfl, fz, dz, xz⟩, by rw [ha', ta, ← tZ, D0, gt']; push_cast; ring, fun i i1 _ => by rw [ha', ta, ← tZ, D1 _ (by omega), gt']⟩
    exact fm.pair_old old (by rw [g4, Col4.A4] at hz; omega)

end

end KagomeFront

#print axioms KagomeFront.make4
