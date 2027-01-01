/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaisePack
import KagomeFront.RaiseLaw
import KagomeFront.RaiseSame
import KagomeFront.RaiseState

/-! # The raised state for 1, 2, 3, 5 with a straight plan

`Raised N ph B t f z c Z`: what the later files use of the new board: `Up` (RaiseUp.lean), the strip is wider than `N`, and the base path.  Raise to 1: the column below `A` (`Col`).  Raises to 2, 3: first (next to the old base path) a COLUMN of more than `N` edges `u(1)`, below it edges `u(g)`; the run `u(2)` alone moves one column to the right per row and
violates the clause `base` of the invariant.  Raise to 5: edges `u(4)`.  **`make_straight`**: the state is there for every `N`.  `Board.LastCorner`: the case that is left out; there the first edge of the straight ray is cut already, and the plan has to begin with one edge `g + 2` (`c = 1` in `Up`). -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Win Pic Cost

/-- **the raised state with a straight plan**, whatever the last corner is; `Pre` says what its board has in common with the old one -/
theorem make_turn {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (p3 : s.ph ≠ 3) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) (lo : s.B.Low) (N : ℕ) :
    ∃ (t : State c K Kf (lawF f c.n)) (fr z Z : ℕ), TurnMove s t ∧ (∀ q ∈ t.B.chainCut, q ∈ s.B.chainCut) ∧ RaiseFoot N s.ph s.B t.B ∧ Pre s.B t.B fr z Z := by
  obtain ⟨E, U, -, -, l, T₁, N₁, So, -⟩ := s.legal.2 ns (by omega)
  have F := So.fine
  clear So
  obtain ⟨B₁, z, Q⟩ := seen_of Rm K3 hf C h4 ns tn sf R S d
  have g := s.dir_eq
  rw [if_pos (by omega)] at g
  obtain ⟨k₀, hk⟩ := exists_nat_ge (c.n + |av (s.B.g + 1) (s.B.Γ.p s.B.o)| + |av (s.B.g + 1) (s.B.Γ.p (s.B.o - 1))| + ((s.B.n : ℕ) : ℝ))
  have W := Int.toNat_of_nonneg (show 0 ≤ |(s.B.Γ.p z).1| + |(s.B.Γ.p z).2| by positivity)
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = s.B.n + 8 + k₀ + N + (|(s.B.Γ.p z).1| + |(s.B.Γ.p z).2|).toNat := ⟨_, rfl⟩
  obtain ⟨A, b, T, FT, q0, new2, new3, qc, qb, ql, qt⟩ := pack_of Q h4 p3 E U lo N M (by clear * - hM; omega)
  have pl' : s.ph = 0 → ∀ i, s.B.a ≤ i → i < s.B.n → 0 ≤ s.B.Γ.D i := fun p i i1 i2 => by
    rcases Nat.lt_or_ge i s.B.o with q | q
    · have := E i i1 q; omega
    · have := s.B.plan_ge (s.B.n - i - 1) i (by omega) q; rw [g, p] at this; exact this
  have az : s.B.a ≤ z := by have a := Q.a2; have b := Q.z0; clear * - a b; omega
  obtain ⟨t, MV, eB, ch⟩ := law_of P Rm hη hK K3 hf h2 C h4 p3 ns tn sf R S d hk Q T FT (by clear * - hM; omega) new2 new3
  have UP := pre_of F Q T (by clear * - hM; omega)
  have gT : T.board.g = s.B.g + 1 := by change B₁.g + 1 = _; rw [Q.hg]
  have qn : (N : ℤ) ≤ advance (s.B.g + 1) (T.board.Γ.p T.board.n) := by
    rw [end_of Q T az]
    have := advance_abs' (s.B.g + 1) (s.B.Γ.p z)
    clear * - this W hM
    omega
  have Ft : RaiseFoot N s.ph s.B T.board := foot_of (b := b) rfl gT T.sp.A1 g U pl' (fun i hi => T.old hi) (fun i hi => spD_base B₁.Γ b s.B.a (z - s.B.a) (B₁.g + 1) hi) q0 qn qc qb ql qt
  exact ⟨t, B₁.o, z, A + (z - s.B.a), MV, ch, by rw [eB]; exact Ft, by rw [eB]; exact UP⟩

/-- **the raised state, straight case** -/
theorem make_straight {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} (P : Fare f η) {c : Params} {K Kf : ℝ} (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) {ι : Type*} [Fintype ι]
    (C : Coins (State c K Kf (lawF f c.n)) ι) {s : State c K Kf (lawF f c.n)} (h4 : s.ph ≤ 4) (p3 : s.ph ≠ 3) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (R : Round s) (S : (ruleOf C).Sector c s) (d : Due s) (lo : s.B.Low) (nl : ¬ s.B.LastCorner) (N : ℕ) :
    ∃ (t : State c K Kf (lawF f c.n)) (fr z Z : ℕ), TurnMove s t ∧ (∀ q ∈ t.B.chainCut, q ∈ s.B.chainCut) ∧ Raised N s.ph s.B t.B fr z 0 Z := by
  obtain ⟨t, fr, z, Z, M, ch, Si, H⟩ := make_turn P Rm hη hK K3 hf h2 C h4 p3 ns tn sf R S d lo N
  refine ⟨t, fr, z, Z, M, ch, Si.raised (H.up0 fun e => ?_)⟩
  have h1 := H.lo; have h2 := H.up; have h3 := H.fo; have h4 := H.oo; have h5 := H.zn; have af := H.af
  by_contra q
  have d1 : s.B.Γ.D (z - 1) = s.B.g + 1 := by omega
  refine nl ⟨H.zg _ (by omega) s.B.o_lt, ?_⟩
  rcases Nat.lt_or_ge fr s.B.o with q1 | q1
  · exact Or.inr ⟨H.zg _ (by omega) (by omega), by rw [show s.B.o - 2 = z - 1 by omega]; exact d1⟩
  · exact Or.inl (by rw [show s.B.o = z by omega]; exact d1)

end KagomeFront

#print axioms KagomeFront.make_turn
#print axioms KagomeFront.make_straight
