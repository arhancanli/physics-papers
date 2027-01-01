/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.HolesIn
import KagomeFront.NewSides

/-! # One unit inside a region: two fields of `UnitIn` from the board

`Board.Fine.two_edges`: the plan has at least two edges (field `two`).  `opn_in`: a step of the unit that is not cut on the BOARD is not cut in any fitting state (field `opn`).  `UnitRest`: what is left of `UnitIn`; `UnitRest.unit`. -/

namespace KagomeFront

open Win

variable {c : Params} {K Kf : ℝ} {Λ : Law} {m : Model} {K₀ : Set Win.Step} {Ω : State c K Kf Λ → Set (ℤ × ℤ)}

/-- the plan of a fine board has at least seven edges -/
theorem Board.Fine.two_edges {B : Board} (F : B.Fine) : B.o + 7 ≤ B.n := by
  have a := F.a_lt
  have on := B.o_lt
  have f := F.far (B.o - 1) (by omega)
  have l := (B.Γ.lip B.g (B.o - 1) (B.n - (B.o - 1)) (by omega)).2
  rw [show B.o - 1 + (B.n - (B.o - 1)) = B.n by omega] at l
  have : (8 : ℤ) ≤ ((B.n - (B.o - 1) : ℕ) : ℤ) := by linarith
  omega

/-- the step `i` of the unit is new on the board: a statement about the board and `K'` only -/
structure Board.Fresh (B : Board) (K₀ : Set Win.Step) (i : ℕ) : Prop where
  chain : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ B.chainCut
  line : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ K₀
  given : ¬ B.Given (Win.stp (B.stepAt i).1 (B.stepAt i).2)
  tried : ∀ v ∈ B.steps i, Win.stp (B.stepAt i).1 (B.stepAt i).2 ≠ Win.stp v.1 v.2

/-- **field `opn`** -/
theorem opn_in {s : State c K Kf Λ} {u : Cell} (hu : u ∈ fitZin Ω K₀ m s) {i : ℕ} (o1 : s.B.beg i ∈ Ω s) (o2 : s.B.beg i + U (dir6 (s.B.Γ.D s.B.o)) ∈ Ω s) (F : s.B.Fresh K₀ i) :
    Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∉ (u.cuts (s.B.steps i)).M := by
  intro h
  rcases (Cell.mem_cuts _ _).1 h with h | ⟨v, v1, v2⟩
  · have f : Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2 ∈ fine (s.B.beg i) (dir6 (s.B.Γ.D s.B.o)) := mem_fine (Nat.mod_lt i (by decide))
    rcases hu.1.only _ _ (dir6_lt _) o1 o2 _ f h with h | h | h
    exacts [F.chain h, F.line h, F.given h]
  · exact F.tried v v1 v2

/-- **What is left of `UnitIn`.**  `fresh`, `loss`, `off`: boards (and `K'`); `room`, `small`: the region; `ph`: the law; `away`, `keep`, `num`, `win`: windows in the state -/
structure UnitRest (Ω : State c K Kf Λ → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (s : State c K Kf Λ) (fs : List ℕ) (t : Fin 7 → State c K Kf Λ) : Prop where
  room : ∀ i, i < fs.length → s.B.beg i ∈ Ω s ∧ s.B.beg i + U (dir6 (s.B.Γ.D s.B.o)) ∈ Ω s
  small : ∀ i : Fin 7, (i : ℕ) < fs.length → Ω (t i) ⊆ Ω s
  fresh : ∀ i, i < fs.length → s.B.Fresh K₀ i
  away : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → FarFrom m.e₀ ((u.cuts (s.B.steps i)).win (s.B.stepAt i))
  keep : ∀ u ∈ fitZin Ω K₀ m s, ∀ i, i < fs.length → ∀ x ∈ K₀, (u.cuts (s.B.steps i)).Kept (s.B.stepAt i) x
  num : ∀ u ∈ fitZin Ω K₀ m s, ∀ i (h : i < fs.length), m.Num (u.cuts (s.B.steps i)) (s.B.stepAt i) ((fs[i] : ℕ) / 10000)
  loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo s.B (t i).B i
  off : ∀ i : Fin 7, (i : ℕ) < fs.length → (t i).B.Off K₀
  win : ∀ u ∈ fitZin Ω K₀ m s, FitsIn (Ω (t 6)) K₀ (t 6).B (u.cuts (s.B.steps fs.length))
  ph : ∀ i : Fin 7, (i : ℕ) < fs.length ∨ i = 6 → (t i).ph ≠ 7

theorem UnitRest.unit {s : State c K Kf Λ} {fs : List ℕ} {t : Fin 7 → State c K Kf Λ} (F : s.B.Fine) (R : UnitRest Ω K₀ m s fs t) : UnitIn Ω K₀ m s fs t where
  two _ := by have := F.two_edges; omega
  room := R.room
  small := R.small
  opn u hu i hi := opn_in hu (R.room i hi).1 (R.room i hi).2 (R.fresh i hi)
  away := R.away
  keep := R.keep
  num := R.num
  loss := R.loss
  off := R.off
  win := R.win
  ph := R.ph

end KagomeFront

#print axioms KagomeFront.Board.Fine.two_edges
#print axioms KagomeFront.opn_in
#print axioms KagomeFront.UnitRest.unit
