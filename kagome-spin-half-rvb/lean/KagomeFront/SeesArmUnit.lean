/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeesArmSeen
import KagomeFront.FitZ

/-! # `UnitSix` at `K'`: `two`, `room`, `opn`, `away`, `keep` proved

**`unitSix_line`**: `UnitSix` for a unit of phase 6 whose tries begin on the left of `K'`, from `num`, `loss`, `off`, `arm`; for cells that fit on the region `NearK` (`FitsInZ.seen`).  **`num_line`**: the numbers `f₁` of a unit that touches `K'`.  `off_left`: the field `off` for a new start on the left of `K'`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win

variable {x : ℕ → ℤ} {w : ℤ}

theorem FitsInZ.seen {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {B : Board} {z : Cell} (F : FitsInZ Ω K₀ B z) : Seen Ω K₀ B z := ⟨F.chain, F.only, F.whole⟩

theorem num_line (k : KLine x w) {m : Model} {f₁ : ℝ} (E : ∀ A C j z w, LooksWideW A C j z w → m.Num z w f₁) {N : ℕ} {B : Board} {z : Cell} (F : Seen (NearK x) (kSteps x N) B z) (hF : B.Fine) (co : z.Coarse) (inK : ∀ q ∈ kSteps x N, q ∈ z.M) {n : ℕ} (n6 : n ≤ 6) (o2 : B.o + 1 < B.n)
    (l : LeftK x (B.Γ.p B.o)) (l' : 3 < n → LeftK x (B.Γ.p (B.o + 1))) (deep : (B.Γ.p B.o).2 ≤ -8) (big : -(N : ℤ) + 7 ≤ (B.Γ.p B.o).2) : ∀ i (h : i < (List.replicate n f₁).length), m.Num (z.cuts (B.steps i)) (B.stepAt i) (List.replicate n f₁)[i] := fun i h => by
  rw [List.getElem_replicate]
  obtain ⟨-, A, C, j, q⟩ := unit_line k F hF co inK n6 o2 l l' deep big i (by simpa using h)
  exact E _ _ _ _ _ q

theorem off_left {t : Board} {N : ℕ} (h : LeftK x (t.Γ.p t.o)) : t.Off (kSteps x N) := fun _ s hs => off_line (left_ne h) _ (dir6_lt _) s hs

/-- a set of triangles far below the row 0 is far from the step `e_0` -/
theorem far_deep {X : Set Tri} (h : ∀ T ∈ X, T.1.2 ≤ -4) : FarFrom ((0, 0), 1) X := by
  rintro s ⟨v, hv, hv'⟩ T hT hX
  have q := h T hX
  obtain ⟨⟨a, b⟩, β⟩ := T
  dsimp only at q
  have v2 : 0 ≤ v.2 := by
    simp [stepEnds, Win.go, Win.U] at hv'
    rcases hv' with rfl | rfl <;> norm_num
  cases β <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hT <;> rcases hT with rfl | rfl | rfl <;> simp [stepEnds, Win.go, Win.U] at hv <;> rcases hv with rfl | rfl <;> dsimp only at v2 <;> omega

theorem win_rows_up {M : Set Win.Step} {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {T : Tri} (h : InWin M p d T) : T.1.2 ≤ p.2 + 9 := by
  have nr : Near p d T := by cases h <;> assumption
  have q := (patch_rows d d6 _ nr).2
  dsimp only at q; omega

/-- **`UnitSix` in phase 6**, also at `K'` -/
theorem unitSix_line (k : KLine x w) {Ω₀ : Set (ℤ × ℤ)} {N : ℕ} {m : Model} (e0 : m.e₀ = ((0, 0), 1)) {Z : Set Cell} {A : Past} {B : Board} {fs : List ℝ} {Rs : Fin 7 → Board} (sub : NearK x ⊆ Ω₀)
    (hZ : ∀ u ∈ Z, Seen (NearK x) (kSteps x N) B u ∧ u.Coarse ∧ ∀ q ∈ kSteps x N, q ∈ u.M) (hF : B.Fine) (l6 : fs.length ≤ 6) (o2 : B.o + 1 < B.n) (l : LeftK x (B.Γ.p B.o)) (l' : 3 < fs.length → LeftK x (B.Γ.p (B.o + 1)))
    (deep : (B.Γ.p B.o).2 ≤ -8) (big : -(N : ℤ) + 7 ≤ (B.Γ.p B.o).2) (num : ∀ u ∈ Z, ∀ i (h : i < fs.length), m.Num (u.cuts (B.steps i)) (B.stepAt i) fs[i]) (loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo B (Rs i) i)
    (off : ∀ i : Fin 7, (i : ℕ) < fs.length → LeftK x ((Rs i).Γ.p (Rs i).o)) (arm : ∀ u ∈ Z, ∀ i, i < fs.length → ∀ q ∈ armSteps A.p A.e, (u.cuts (B.steps i)).Kept (B.stepAt i) q) : UnitSix Ω₀ (kSteps x N) m Z A B fs Rs := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have r1 := next_near k l (by omega)
  have bg : ∀ i, i < fs.length → LeftK x (B.beg i) ∧ (B.beg i).2 ≤ -7 ∧ -(N : ℤ) + 6 ≤ (B.beg i).2 := fun i hi => by
    by_cases c : i < 3
    · have e : B.beg i = B.Γ.p B.o := by unfold Board.beg; rw [if_pos (by omega), add_zero]
      rw [e]; exact ⟨l, by omega, by omega⟩
    · have e : B.beg i = B.Γ.p (B.o + 1) := by unfold Board.beg; rw [if_neg (by omega), ← B.Γ.step B.o B.o_lt]
      rw [e]; exact ⟨l' (by omega), by omega, by omega⟩
  refine ⟨l6, fun _ => o2, fun i hi => ?_, fun u hu i hi => ?_, fun u hu i hi => ?_, fun u hu i hi => ?_, num, loss, fun i hi => off_left (off i hi), arm⟩
  · obtain ⟨b1, b2, -⟩ := bg i hi
    have q := near_fan k b1 (by omega)
    exact ⟨sub q.1, sub (q.2 _ d6)⟩
  · obtain ⟨F, co, inK⟩ := hZ u hu
    exact (unit_line k F hF co inK l6 o2 l l' deep big i hi).1
  · obtain ⟨b1, b2, -⟩ := bg i hi
    rw [e0]
    refine far_deep fun T hT => ?_
    have q := win_rows_up (M := (u.cuts (B.steps i)).M) d6 hT
    have t3 : i % 3 < 3 := Nat.mod_lt _ (by norm_num)
    have o3 := org_snd (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)
    have o4 : (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 ≤ 3 * (B.beg i).2 + 2 := by
      rw [o3]; rcases U_val d6 with ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ | ⟨-, b⟩ <;> rw [b] <;> omega
    have q : T.1.2 ≤ (org (B.beg i) (dir6 (B.Γ.D B.o)) (i % 3)).2 + 9 := q
    omega
  · obtain ⟨b1, b2, b3⟩ := bg i hi
    exact unit_keep k (hZ u hu).2.2 b1 (by omega) (by omega)

end KagomeFront

#print axioms KagomeFront.num_line
#print axioms KagomeFront.unitSix_line
