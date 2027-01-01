/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Completed

/-! # `Goes.fail` from the sentence of the text

Section 9 (a): "the next start lies nearer to `e_0` on `K'`, so high that the horizontal line through it is above all nodes and tips of the earlier tries and above every dead node of their lost cells".  `UnderRow B t`: this, for the boards.
`right_bare`: the right side of a start is everything below its row, as wide as its board.  **`over_fail`**: `UnderRow` gives `GeoOver`; **`fail_in`**: so the fitting states go over after a failed try. -/

namespace KagomeFront

open Win

theorem bare_node {t : Board} (D0 : ∀ k, t.Γ.D k = 0) : ∀ i, i ≤ t.n → t.Γ.p i = ((t.Γ.p 0).1 + i, (t.Γ.p 0).2)
  | 0, _ => by simp
  | i + 1, h => by
    rw [t.Γ.step i (by omega), bare_node D0 i (by omega), D0, show u 0 = ((1 : ℤ), (0 : ℤ)) from rfl]
    refine Prod.ext ?_ ?_ <;> simp [add_assoc]

/-- a walk along the row, down, and to the side -/
def hook (x₀ y₀ sg σ : ℤ) (a h e : ℕ) (h1 : 1 ≤ h) (hs : σ = 0 ∧ sg = 1 ∨ σ = -3 ∧ sg = -1) : Walk (a + h + e) where
  p i := (if i ≤ a then x₀ + i else if i ≤ a + h then x₀ + a else x₀ + a + sg * ((i : ℤ) - a - h), if i ≤ a then y₀ else if i ≤ a + h then y₀ - ((i : ℤ) - a) else y₀ - h)
  D i := if i < a then 0 else if i < a + h then -2 else σ
  step i hi := by
    have u0 : u 0 = ((1 : ℤ), (0 : ℤ)) := rfl
    have u2 : u (-2) = ((0 : ℤ), (-1 : ℤ)) := rfl
    have u3 : u (-3) = ((-1 : ℤ), (0 : ℤ)) := rfl
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> split_ifs <;> simp only [u0, u2, u3] <;> push_cast <;> omega
  simple i j hij hj q := by
    have q1 := congrArg Prod.fst q
    have q2 := congrArg Prod.snd q
    simp only at q1 q2
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs at q1 q2 <;> omega
  turn i hi := by rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega

/-- **the right side of a start: everything below its row**, between the beginning of its base path and its target line -/
theorem right_bare {t : Board} (D0 : ∀ k, t.Γ.D k = 0) {v : ℤ × ℤ} (h1 : v.2 < (t.Γ.p t.a).2) (h2 : (t.Γ.p 0).1 ≤ v.1) (h3 : v.1 ≤ (t.Γ.p t.n).1) : t.Right v := by
  have al := t.a_le
  have ol := t.o_lt
  have g0 : t.g = 0 := by rw [← t.last (t.n - 1) (by omega)]; exact D0 _
  have na := bare_node D0 t.a (by omega)
  have nn := bare_node D0 t.n le_rfl
  rw [na] at h1
  rw [nn] at h3
  have h1 : v.2 < (t.Γ.p 0).2 := h1
  have h3 : v.1 ≤ (t.Γ.p 0).1 + t.n := h3
  obtain ⟨h, eh⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (t.Γ.p 0).2 - v.2 by omega)
  obtain ⟨e, σ, sg, ev, hs⟩ : ∃ (e : ℕ) (σ sg : ℤ), v.1 = (t.Γ.p 0).1 + t.a + sg * e ∧ (σ = 0 ∧ sg = 1 ∨ σ = -3 ∧ sg = -1) := by
    rcases le_total ((t.Γ.p 0).1 + (t.a : ℤ)) v.1 with q | q
    · obtain ⟨e, ee⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v.1 - ((t.Γ.p 0).1 + t.a) by omega)
      exact ⟨e, 0, 1, by omega, Or.inl ⟨rfl, rfl⟩⟩
    · obtain ⟨e, ee⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ (t.Γ.p 0).1 + t.a - v.1 by omega)
      exact ⟨e, -3, -1, by omega, Or.inr ⟨rfl, rfl⟩⟩
  have adv0 : ∀ w : ℤ × ℤ, advance 0 w = w.1 := fun w => by simp [advance, adv]
  refine ⟨t.a, le_rfl, al, t.a + h + e, hook (t.Γ.p 0).1 (t.Γ.p 0).2 sg σ t.a h e (by omega) hs, ?_⟩
  rw [g0]
  refine ⟨by omega, fun i hi => ?_, fun i hi => ?_, ?_, ?_, fun i i1 i2 j hj q => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [bare_node D0 i (by omega)]; simp [hook, hi]
  · rw [D0]; simp [hook, hi]
  · rw [D0]; simp only [hook]; rw [if_neg (by omega), if_pos (by omega)]; norm_num
  · refine Prod.ext ?_ ?_ <;> simp only [hook] <;> rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> push_cast <;> omega
  · rw [bare_node D0 j hj] at q
    have q2 := congrArg Prod.snd q
    simp only [hook] at q2
    split_ifs at q2 <;> omega
  · rw [adv0, adv0]; simp only [hook]
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega
  · rw [adv0, adv0, nn]; simp only [hook]
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> split_ifs <;> omega

/-- **the sentence of the text**: the right side of the old try, the nodes of its chain and the tips of its corners lie below the row of the new start, not farther out than its board -/
def UnderRow (B t : Board) : Prop := ∀ v : ℤ × ℤ, B.Right v ∨ (∃ k, B.a ≤ k ∧ k ≤ B.o ∧ v = B.Γ.p k) ∨ (∃ k, B.a ≤ k ∧ k < B.o ∧ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.p (k + 1) + U (dir6 (B.Γ.D k))) →
  v.2 < (t.Γ.p t.a).2 ∧ (t.Γ.p 0).1 ≤ v.1 ∧ v.1 ≤ (t.Γ.p t.n).1

theorem over_fail {Ω : Set (ℤ × ℤ)} {B t : Board} (b : Bare t) (H : UnderRow B t) : GeoOver Ω B t := by
  obtain ⟨-, ao, D0⟩ := b
  have on := t.o_lt
  have Rt : ∀ v, B.Right v ∨ (∃ k, B.a ≤ k ∧ k ≤ B.o ∧ v = B.Γ.p k) ∨ (∃ k, B.a ≤ k ∧ k < B.o ∧ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.p (k + 1) + U (dir6 (B.Γ.D k))) → t.Right v := fun v hv =>
    right_bare D0 (H v hv).1 (H v hv).2.1 (H v hv).2.2
  have node : ∀ k, B.a ≤ k → k ≤ B.o → t.Right (B.Γ.p k) := fun k k1 k2 => Rt _ (Or.inr (Or.inl ⟨k, k1, k2, rfl⟩))
  have row : ∀ i, i ≤ t.n → ∀ v : ℤ × ℤ, v.2 = (t.Γ.p i).2 → ¬ (v.2 < (t.Γ.p t.a).2) := fun i hi v e q => by
    rw [e, bare_node D0 i hi, bare_node D0 t.a (by omega)] at q; exact lt_irrefl _ q
  refine ⟨fun s k => ?_, fun _ _ _ _ _ s _ k => Or.inr ?_, fun e => ?_, fun X d p _ _ => ?_, fun X d _ _ _ k => ?_⟩
  · obtain ⟨k, k1, k2, -⟩ := k; omega
  · rcases k with ⟨k, k1, k2, e | ⟨e1, e⟩⟩ | ⟨X, d, d6, e, a, b⟩
    · refine ⟨_, _, dir6_lt _, e, Or.inl (node k k1 k2.le), ?_⟩
      rw [← u_dir6, ← B.Γ.step k (by have := B.o_lt; omega)]; exact node _ (by omega) k2
    · exact ⟨_, _, dir6_lt _, e, Or.inl (node _ (by omega) k2), Rt _ (Or.inr (Or.inr ⟨k, k1, k2, e1, rfl⟩))⟩
    · refine ⟨X, d, d6, e, Or.inl ?_, Rt _ (Or.inl b)⟩
      rcases a with a | ⟨k, k1, rfl, k2⟩
      · exact Rt _ (Or.inl a)
      · exact node k k1 (by omega)
  · rw [D0, D0] at e; norm_num at e
  · obtain ⟨k, k1, k2, rfl, e⟩ := p
    obtain rfl : X = t.Γ.p k := by
      rcases e with e | ⟨-, e, -⟩
      · exact e
      · exact absurd ((D0 _).trans (D0 _).symm) e
    have r0 := row k k2.le
    have r1 : (t.Γ.p k + U (dir6 (t.Γ.D k))).2 = (t.Γ.p k).2 := by rw [D0, ← u_dir6]; exact add_zero _
    refine ⟨fun q => r0 _ rfl (H _ (Or.inl q)).1, fun q => r0 _ r1 (H _ (Or.inl q)).1, fun q => ?_⟩
    obtain ⟨j, j1, j2, ⟨e, -⟩ | ⟨e, -⟩⟩ := q
    · exact r0 _ rfl (H _ (Or.inr (Or.inl ⟨j, j1, j2.le, e⟩))).1
    · exact r0 _ rfl (H _ (Or.inr (Or.inl ⟨j + 1, by omega, j2, e⟩))).1
  · rcases k with k | k | ⟨k, k1, k2, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩
    · exact Or.inl (Rt _ (Or.inl k))
    · exact Or.inr (Or.inl (Rt _ (Or.inl k)))
    · exact Or.inl (node k k1 k2.le)
    · exact Or.inl (node _ (by omega) k2)

/-- **`Goes.fail` for one pair of states** -/
theorem fail_in {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)} {K₀ : Set Win.Step} {m : Model} {s t : State c K Kf (lawI c K Kf Λ x W I)}
    (st : t.start) (p0 : t.ph = 0) (hΩ : Ω t ⊆ Ω s) (H : UnderRow s.B t.B) : fitZin Ω K₀ m s ⊆ fitZin Ω K₀ m t := by
  have b := t.legal.2.1 st
  exact over_in (by omega) hΩ (over_fail b H) fun e => by rw [b.2.2, b.2.2] at e; norm_num at e

end KagomeFront

#print axioms KagomeFront.right_bare
#print axioms KagomeFront.fail_in
