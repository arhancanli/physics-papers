/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Sect
import KagomeFront.Raise4Seen

/-! # The state after the raise 3 to 4, straight plan (split from Raise4Make.lean because of the memory) -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {ι : Type*} [Fintype ι]

theorem straight4 (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (p : s.ph = 3)
    (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) (F : s.B.Fine) (N : ℕ) (hs : ∀ i, s.B.a ≤ i → i ≤ s.B.o → Bd ((N : ℤ) - 1) (s.B.Γ.p i)) {a' z : ℕ} {B₁ : Board} (Cu : Cut3 s.B a') (Se : Seen3 s B₁ z) :
    ∃ (t : State c K Kf (lawF f c.n)) (A M : ℕ), TurnMove s t ∧ Half4 N s.B t.B a' B₁.o z ∧ t.B.a = A ∧ t.B.n = A + (z - a') + M ∧ s.B.n ≤ M ∧ (∀ i : ℕ, t.B.Γ.p (A + (z - a') + i) = s.B.Γ.p z + ku i (s.B.g + 1)) ∧ ∀ k, A + (z - a') ≤ k → t.B.Γ.D k = s.B.g + 1 := by
  obtain ⟨aa, a5, x0, y0, after, e1, e2, up, foot, up', old⟩ := Cu
  obtain ⟨F₁, hp, hD, hg, ha, hn', o1, o2, z1, z2, z3, zo, zf, z4, b1, b2, sh, zn, ray, tipo⟩ := Se
  have h4 : s.ph ≤ 4 := by omega
  have al := F.a_lt; have on := s.B.o_lt; have a0 := s.B.a_pos
  have a3 := aa.le
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have g3 : s.B.g = 3 := by rw [g, p]; rfl
  have g4 : s.B.g + 1 = 4 := by rw [g3]; norm_num
  have k1 : ∀ P : ℤ × ℤ, P + ku 1 (s.B.g + 1) = P + u (s.B.g + 1) := fun P => by have := ku_succ 0 (s.B.g + 1) P; rw [ku_zero] at this; exact this.symm
  -- the straight board
  have g3' : B₁.g = 3 := by rw [hg]; exact g3
  have b1' : B₁.g ≤ B₁.Γ.D (z - 1) := by rw [hg, hD]; exact b1
  have b2' : B₁.Γ.D (z - 1) ≤ B₁.g + 1 := by rw [hg, hD]; exact b2
  have z3' : ∀ k, z ≤ k → k < B₁.n → B₁.Γ.D k = B₁.g := fun k k1 k2 => by rw [hD, hg]; exact z3 k k1 (by omega)
  have z4' : B₁.o < z → B₁.Γ.D (z - 1) = B₁.g + 1 := fun e => by rw [hD, hg]; exact z4 e
  have tips' : ∀ k t : ℕ, a' ≤ k → k + 1 < z → B₁.Γ.D (k + 1) ≠ B₁.Γ.D k → 1 ≤ t → B₁.Γ.fin k ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun k t k1 k2 tu ht => by
    have tu' : s.B.Γ.D (k + 1) ≠ s.B.Γ.D k := fun e => tu (by rw [hD, hD]; exact e)
    have f : B₁.Γ.fin k = s.B.Γ.fin k := by
      show B₁.Γ.p (k + 1) + u (B₁.Γ.D k) = s.B.Γ.p (k + 1) + u (s.B.Γ.D k)
      rw [hp, hD]
    rw [f, hp, hg]; exact tipo k t (by omega) k2 tu' ht
  obtain ⟨k₀, hk⟩ := exists_nat_ge (c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))| + ((s.B.n : ℕ) : ℝ))
  have W := Int.toNat_of_nonneg (show 0 ≤ |(s.B.Γ.p z).1| + |(s.B.Γ.p z).2| by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = s.B.n + 8 + k₀ + N + (|(s.B.Γ.p z).1| + |(s.B.Γ.p z).2|).toNat := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = s.B.n + N + 2 := ⟨_, rfl⟩
  obtain ⟨T, FT⟩ := B₁.turn_h_fine F₁ g3' (a' := a') (by omega) (by omega) z1 (by omega) z3' z4' b1' b2' (by rw [hp]; exact x0) (fun i i1 i2 => by rw [hp]; exact after i i1 (by omega)) (by rw [hD]; exact ⟨e1, e2⟩)
    (fun i i1 i2 => by rw [hD]; exact up i i1 (by omega)) (fun i t _ i2 ht => by rw [hp, hp, hg]; exact ray 0 (by omega) i (by omega) t ht) tips' (A := A) (M := M) (by omega) (by omega)
  have hi3 : 3 ≤ s.ph → ∃ i i' : ℕ, s.B.Γ.p a' = (-(i' : ℤ), (i : ℤ) + i') := fun _ => ⟨(s.B.Γ.p a').2.toNat, 0, Prod.ext (by change (s.B.Γ.p a').1 = -((0 : ℕ) : ℤ); rw [x0]; rfl) (by change (s.B.Γ.p a').2 = (((s.B.Γ.p a').2.toNat : ℕ) : ℤ) + ((0 : ℕ) : ℤ); omega)⟩
  obtain ⟨t, MV, eB, -⟩ := board_law P Rm hη hK K3 hf h2 C h4 ns tn sf R S d hk T FT hp hD hg hn' o1 o2 z1 z2 z3 sh (fun e => ⟨zo e, z4 e⟩) ⟨zf, b1, b2⟩ a3 (by omega) (by omega) (by omega) (fun q => absurd q (by omega)) hi3 (fun q => absurd q (by omega)) (fun _ _ _ => rfl)
  have az : a' + (z - a') = z := by omega
  have tg : T.board.g = s.B.g + 1 := by change B₁.g + 1 = _; rw [hg]
  have bp : ∀ i, i ≤ A → T.board.Γ.p i = ((0 : ℤ), (s.B.Γ.p a').2 + ((A : ℤ) - i)) := fun i hi => by
    rw [show T.board.Γ.p i = (downPath (B₁.Γ.p a').2 A).p i from T.old hi]
    exact Prod.ext rfl (by change (B₁.Γ.p a').2 + (A : ℤ) - i = (s.B.Γ.p a').2 + ((A : ℤ) - i); rw [hp]; ring)
  have ry : ∀ i : ℕ, T.board.Γ.p (A + (z - a') + i) = s.B.Γ.p z + ku i (s.B.g + 1) := fun i => by
    have e : B₁.Γ.p (a' + (z - a')) + ku i (B₁.g + 1) = s.B.Γ.p z + ku i (s.B.g + 1) := by rw [az, hp, hg]
    exact (T.ray i).trans e
  have rD : ∀ k, A + (z - a') ≤ k → T.board.Γ.D k = s.B.g + 1 := fun k hk => by
    obtain ⟨i, rfl⟩ : ∃ i, k = A + (z - a') + i := ⟨k - (A + (z - a')), by omega⟩
    change (T.sp.walk M).D _ = _; rw [T.rayD, hg]
  have HF : Half4 N s.B T.board a' B₁.o z :=
    { g3 := g3, F := F, Ft := FT, ab := aa, af := by omega, fo := o1, oo := o2, fz := z1, zn := zn, fzo := fun e => (zo e).symm, zg := z3, lo := b1, hi := b2, corner := z4
      atF := fun e => by
        rcases Nat.lt_or_ge B₁.o z with q | q
        · exact z4 q
        · exact zf (by omega)
      x0 := x0, y1 := y0, west := fun i i1 i2 => by have := after i i1 i2; omega
      foot := fun i hi => by have := foot i hi; omega
      up := up', dir := e2
      side := fun s' hs' j hj => by rw [← k1]; exact ray s' hs' j (by omega) 1 le_rfl
      gt := tg.trans g4, o := rfl, Zn := by change A + (z - a') + 2 ≤ A + (z - a') + M; omega, long := by change A + (z - a') + z ≤ A + (z - a') + M; omega
      p := fun j hj => (T.mid hj).trans (hp _), D := fun j hj => (T.midD hj).trans (hD _), q := bp, Dt := fun i hi => spD_base B₁.Γ _ a' (z - a') (B₁.g + 1) hi
      strip := fun v bv => by
        have h1 := bv.ge (s.B.g + 1); have h2 := bv (s.B.g + 1)
        rw [tg, bp 0 (Nat.zero_le _)]
        refine ⟨?_, ?_⟩
        · rw [g4] at h1 ⊢
          rw [Col4.A4 ((0 : ℤ), (s.B.Γ.p a').2 + ((A : ℤ) - ((0 : ℕ) : ℤ)))]
          dsimp only; push_cast; omega
        · change _ ≤ advance (s.B.g + 1) (T.board.Γ.p (A + (z - a') + M))
          rw [ry, (adv_ku_self (s.B.g + 1) (s.B.Γ.p z) M).1]
          have := advance_abs' (s.B.g + 1) (s.B.Γ.p z)
          omega
      tall := by change (N : ℤ) + 2 ≤ (A : ℤ); omega
      size := hs }
  exact ⟨t, A, M, MV, by rw [eB]; exact HF, by rw [eB]; rfl, by rw [eB]; rfl, by omega, by rw [eB]; exact ry, by rw [eB]; exact rD⟩

end

end KagomeFront

#print axioms KagomeFront.straight4
