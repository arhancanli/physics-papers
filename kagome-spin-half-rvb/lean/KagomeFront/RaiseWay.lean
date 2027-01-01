/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseOff
import KagomeFront.RaiseMake

/-! # The way out, second part: `way_out`, from the pieces of RaiseOff.lean and RaiseMake.lean -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {ι : Type*} [Fintype ι]

/-- **The way out**: if the last corner `g + 1 -> g` of the old plan is the new front, and the front has the advance `g + 1` at least `n / 2^22` (`past`, the third part of `Due`), then for every `N` there is a raised state whose plan begins with ONE edge `g + 2`. -/
theorem way_out (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (big : 32 ≤ c.n / 1048576) (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (p3 : s.ph ≠ 3)
    (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) (past : av (s.B.g - 1) (s.B.Γ.p s.B.o) + c.n / 4194304 ≤ av s.B.g (s.B.Γ.p s.B.o)) (lo : s.B.Low) (lc : s.B.LastCorner) (N : ℕ) :
    ∃ (t : State c K Kf (lawF f c.n)) (fr z Z : ℕ), TurnMove s t ∧ Raised N s.ph s.B t.B fr z 1 Z := by
  obtain ⟨t, fr, z, Z, M, -, Si, H⟩ := make_turn P Rm hη hK K3 hf h2 C h4 p3 ns tn sf R S d lo N
  obtain ⟨fz, dz⟩ := H.corner_front lc
  have pe := M.ph
  obtain ⟨E, -, -, -, l, T, N', So, -⟩ := t.legal.2 M.start (by omega)
  obtain ⟨-, U, -⟩ := s.legal.2 ns (by omega)
  have F := So.fine
  have gs := s.dir_eq
  rw [if_pos (by omega)] at gs
  have h1 := H.o; have h3 := H.af; have h5 := H.Zn; have h6 := H.hZ; have h7 := H.oo; have h8 := H.fo; have on := s.B.o_lt
  have Rt : Round t := by
    obtain ⟨a', m, c1, c2, c3, c4, c5⟩ := M.chain
    intro i i1 i2 i3
    obtain ⟨i', rfl⟩ : ∃ i', i = t.B.a + i' := ⟨i - t.B.a, by omega⟩
    obtain ⟨d1, d2⟩ := c5 i' (by omega)
    rw [d2] at i3
    rw [d1, d2]; exact R (a' + i') (by omega) (by omega) i3
  have st : ∀ k, t.B.o ≤ k → k < t.B.n → t.B.Γ.D k = t.B.g := fun k a b => by rw [H.g]; exact H.ray k (by omega) b
  have la : t.B.Γ.D (t.B.o - 1) = t.B.g := by
    have := H.D (z - 1 - s.B.a) (by omega)
    rw [show t.B.a + (z - 1 - s.B.a) = t.B.o - 1 by omega, show s.B.a + (z - 1 - s.B.a) = z - 1 by omega, dz] at this
    rw [this, H.g]
  have hi : 7 ≤ advance t.B.g (t.B.Γ.p t.B.o) := by
    have a := av_next s.B.g (s.B.Γ.p s.B.o)
    have b : ((8 : ℤ) : ℝ) ≤ av (s.B.g + 1) (s.B.Γ.p s.B.o) := by rw [a]; push_cast; linarith
    unfold av at b
    have b := Int.cast_le.1 b
    have q := H.p (z - s.B.a) le_rfl
    rw [show t.B.a + (z - s.B.a) = t.B.o by omega, show s.B.a + (z - s.B.a) = z by omega] at q
    rw [q, H.g]
    have l := (s.B.Γ.lip (s.B.g + 1) z (s.B.o - z) (by omega)).2
    rw [show z + (s.B.o - z) = s.B.o by omega] at l
    omega
  have foot := foot_neg t (by omega) (by omega)
  obtain ⟨o1, o2, o3⟩ := way_off Rm big (by omega) (by omega) Rt E F st la hi
  obtain ⟨B', hg, hn, ha, ho, hp, hD, hr, D0, D1, F'⟩ := t.B.bend F st la o1 o2 o3
  obtain ⟨t', M', eB⟩ := bend_state P Rm hη hK h2 C ns S M F' hg hn ha ho hp hD hr D0 D1 st (by omega)
  refine ⟨t', fr, z, Z, M', ?_⟩
  rw [eB]
  exact (Si.bend hg hn ha hp hD hr F.a_lt).raised (H.up1 hg hn ha ho hp hD hr D0 D1 fz dz h4 p3 gs U foot hi o1)
end

end KagomeFront

#print axioms KagomeFront.way_out
