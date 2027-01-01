/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseCore
import KagomeFront.RaiseState
import KagomeFront.Strand

/-! # The last corner of the old plan, seen from the state that is raised -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- `B₁`: the old board, its front perhaps one node back; `z`: the last corner of the old plan, or the front -/
structure RaiseCorner {c : Params} {K Kf : ℝ} {Λ : Law} (s : State c K Kf Λ) (B₁ : Board) (z : ℕ) : Prop where
  F₁ : B₁.Fine
  hp : ∀ i, B₁.Γ.p i = s.B.Γ.p i
  hD : ∀ i, B₁.Γ.D i = s.B.Γ.D i
  hg : B₁.g = s.B.g
  ha : B₁.a = s.B.a
  hn' : B₁.n = s.B.n
  o1 : B₁.o ≤ s.B.o
  o2 : s.B.o ≤ B₁.o + 1
  z1 : B₁.o ≤ z
  z2 : z < s.B.n
  z0 : s.B.o ≤ z + 1
  z3 : ∀ k, z ≤ k → k < s.B.n → s.B.Γ.D k = s.B.g
  zo : B₁.o < z → B₁.o = s.B.o
  zf : B₁.o = s.B.o → s.B.Γ.D (z - 1) = s.B.g + 1
  z4 : B₁.o < z → s.B.Γ.D (z - 1) = s.B.g + 1
  b1 : s.B.g ≤ s.B.Γ.D (z - 1)
  b2 : s.B.Γ.D (z - 1) ≤ s.B.g + 1
  a2 : s.B.a < s.B.o - 1
  sh : c.η * ((z : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K
  zn : z + 3 ≤ s.B.n
  ray : ∀ s', s' ≤ 2 → ∀ i, i < z + s' → ∀ t : ℕ, 1 ≤ t → s.B.Γ.p i ≠ s.B.Γ.p (z + s') + ku t (s.B.g + 1)
  tips : ∀ k t : ℕ, B₁.a ≤ k → k + 1 < z → B₁.Γ.D (k + 1) ≠ B₁.Γ.D k → 1 ≤ t → B₁.Γ.fin k ≠ B₁.Γ.p z + ku t (B₁.g + 1)

theorem seen_of {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) {f : List ℕ → ℕ → ℕ → ℕ} {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) : ∃ (B₁ : Board) (z : ℕ), RaiseCorner s B₁ z := by
  obtain ⟨E, U, Sm, tu, l, T₁, N₁, So, -⟩ := s.legal.2 ns (by omega)
  have rd := (tu.1 tn).2.2
  have F := So.fine
  have al := F.a_lt; have on := s.B.o_lt; have a0 := s.B.a_pos
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  have a2 : s.B.a < s.B.o - 1 := by
    have ga := plan_off' Rm K3 ns (by omega) sf (k := s.B.o - 1) (by omega) (by omega)
    rcases Nat.eq_or_lt_of_le (show s.B.a ≤ s.B.o - 1 by omega) with e | e
    · rw [← e] at ga; exact absurd ga (lt_irrefl _)
    · exact e
  obtain ⟨B₁, z, F₁, hp, hD, hg, ha, hn', o1, o2, z1, z2, z0, z3, ⟨zo, zf⟩, z4, b1, b2⟩ := rd.seen2 F a2
  have sh : c.η * ((z : ℝ) - B₁.o) ≤ s.V - c.η * ((s.B.rr : ℤ) : ℝ) + K := by
    rcases Nat.eq_or_lt_of_le z1 with e | e
    · have := short_before Rm ns (by omega) le_rfl on (fun q => absurd q (lt_irrefl _))
      rw [sub_self, mul_zero] at this
      rw [← e, sub_self, mul_zero]; exact this
    · rw [zo e]; exact short_before Rm ns (by omega) (by omega) z2 (fun _ => z4 e)
  have zn : z + 3 ≤ s.B.n := by
    obtain ⟨z', c1, c2, c3, c4, -⟩ := s.B.corner
    have r7 : 3 ≤ s.B.rr := by
      obtain ⟨i, i1, i2, i3⟩ := s.B.top_at
      have q1 := F.far (s.B.o - 1) (by omega)
      have l := (s.B.Γ.lip s.B.g (s.B.o - 1) 1 (by omega)).2
      rw [show s.B.o - 1 + 1 = s.B.o by omega] at l
      have e : s.B.rr = advance s.B.g (s.B.Γ.p s.B.n) - s.B.top := rfl
      rcases Nat.lt_or_ge i s.B.o with q | q
      · have := F.far i q; omega
      · obtain rfl : i = s.B.o := by omega
        push_cast at l; omega
    have : z ≤ z' := by
      by_contra q
      have h1 := c3 (z - 1) (by omega) (by omega)
      have h2 := z4 (by omega); omega
    omega
  have ray : ∀ s', s' ≤ 2 → ∀ i, i < z + s' → ∀ t : ℕ, 1 ≤ t → s.B.Γ.p i ≠ s.B.Γ.p (z + s') + ku t (s.B.g + 1) := fun s' hs i hi t ht => by
    have d' : s.B.g ≤ s.B.Γ.D (z + s' - 1) ∧ s.B.Γ.D (z + s' - 1) ≤ s.B.g + 1 := by
      rcases Nat.eq_zero_or_pos s' with rfl | q
      · rw [Nat.add_zero]; exact ⟨b1, b2⟩
      · rw [z3 (z + s' - 1) (by omega) (by omega)]; omega
    rcases Nat.lt_or_ge i s.B.a with q | q
    · exact ray_base Rm K3 ns (by omega) sf (by omega) (by omega) q.le
    · exact ray_chain Rm hf (by omega) ns S d R E (by omega) (by omega) (fun k k1 k2 => z3 k (by omega) k2) (by omega) d'.2 q hi ht
  have tips : ∀ k t : ℕ, B₁.a ≤ k → k + 1 < z → B₁.Γ.D (k + 1) ≠ B₁.Γ.D k → 1 ≤ t → B₁.Γ.fin k ≠ B₁.Γ.p z + ku t (B₁.g + 1) := fun k t k1 k2 tu ht => by
    have tu' : s.B.Γ.D (k + 1) ≠ s.B.Γ.D k := fun e => tu (by rw [hD, hD]; exact e)
    have f : B₁.Γ.fin k = s.B.Γ.fin k := by
      show B₁.Γ.p (k + 1) + u (B₁.Γ.D k) = s.B.Γ.p (k + 1) + u (s.B.Γ.D k)
      rw [hp, hD]
    rw [f, hp, hg]
    exact tip_off Rm hf (by omega) ns S d R E z0 z2 z3 b1 b2 (by omega) k2 tu' (fun i hi => F.ends_ k (by omega) (by omega) tu' i hi) ht
  exact ⟨B₁, z, F₁, hp, hD, hg, ha, hn', o1, o2, z1, z2, z0, z3, zo, zf, z4, b1, b2, a2, sh, zn, ray, tips⟩

end KagomeFront

#print axioms KagomeFront.seen_of
