/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RotatorCurrents.Reflect

/-! # Symmetric ends (Lemma 5.3) in the box `[-M, M]^d`

The second point `v` is moved to `-v` by one reflection for each coordinate. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

open Finset
open scoped Classical Nat

namespace RotatorCurrents

noncomputable section

/-- The box `[-M, M]^d`. -/
abbrev Box (d M : ℕ) := Fin d → Set.Icc (-(M : ℤ)) (M : ℤ)

variable {d M : ℕ}

/-- Nearest neighbours. -/
def Nb (u w : Box d M) : Prop := ∑ k, |(u k : ℤ) - (w k : ℤ)| = 1

/-- The bonds of the box, each of them in both directions. -/
abbrev Bonds (d M : ℕ) := {q : Box d M × Box d M // Nb q.1 q.2}

/-- The mean of `∏ p_x ^ s_x` in the rotator model on the box with the coupling `β` on every bond: `β / 2` for each of its two directions. -/
def boxMean (d M : ℕ) (β : ℝ) (s : Box d M → ℤ) : ℝ := corr (fun q : Bonds d M => q.1.1) (fun q : Bonds d M => q.1.2) (fun _ => β / 2) s

/-- Change of the sign of the coordinates in `S`. -/
def mirror (S : Finset (Fin d)) (w : Box d M) : Box d M := fun k =>
  if k ∈ S then ⟨-(w k : ℤ), by have := (w k).2; rw [Set.mem_Icc] at this ⊢; constructor <;> omega⟩ else w k

lemma mirror_val (S : Finset (Fin d)) (w : Box d M) (k : Fin d) : (mirror S w k : ℤ) = if k ∈ S then -(w k : ℤ) else (w k : ℤ) := by
  unfold mirror; split_ifs <;> rfl

lemma box_ext {u w : Box d M} (h : ∀ k, (u k : ℤ) = w k) : u = w := funext fun k => Subtype.ext (h k)

lemma mirror_mirror (S : Finset (Fin d)) (w : Box d M) : mirror S (mirror S w) = w := box_ext fun k => by
  rw [mirror_val, mirror_val]; split_ifs <;> simp

lemma mirror_nb (S : Finset (Fin d)) {u w : Box d M} (h : Nb u w) : Nb (mirror S u) (mirror S w) := by
  unfold Nb at h ⊢
  rw [← h]
  refine sum_congr rfl fun k _ => ?_
  rw [mirror_val, mirror_val]
  split_ifs
  · rw [show -(u k : ℤ) - -(w k : ℤ) = -((u k : ℤ) - (w k : ℤ)) by ring, abs_neg]
  · rfl

lemma mirror_fix (i : Fin d) {w : Box d M} (hw : (w i : ℤ) = 0) : mirror {i} w = w := box_ext fun k => by
  rw [mirror_val]
  by_cases hk : k = i
  · subst hk; simp [hw]
  · simp [hk]

/-- One reflection: `y` and `v` have the same `i`-th coordinate; `X`, `O` lie on the plane `{w i = 0}` or are mirror images of each other. -/
lemma box_step {β : ℝ} (hβ : 0 ≤ β) (i : Fin d) {v y X O : Box d M} (h : (y i : ℤ) = v i)
    (hX : mirror {i} X = X ∧ mirror {i} O = O ∨ mirror {i} X = O) :
    boxMean d M β (pt X + pt O - pt v - pt y) ≤ boxMean d M β (pt X + pt O - pt v - pt (mirror {i} y)) := by
  by_cases h0 : (v i : ℤ) = 0
  · rw [mirror_fix i (h.trans h0)]
  obtain ⟨t, ht, tv⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ 0 < t * (v i : ℤ) := by
    rcases lt_or_gt_of_ne h0 with c | c
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have val : ∀ w : Box d M, (mirror {i} w i : ℤ) = -(w i : ℤ) := fun w => by rw [mirror_val]; simp
  have zero : ∀ w : Box d M, t * (w i : ℤ) = 0 → mirror {i} w = w := fun w hw => mirror_fix i (by rcases ht with c | c <;> rw [c] at hw <;> omega)
  let L : Set (Box d M) := {w | 0 < t * (w i : ℤ)}
  have mL : ∀ w : Box d M, w ∈ L ↔ 0 < t * (w i : ℤ) := fun w => Iff.rfl
  have mL' : ∀ w : Box d M, mirror {i} w ∈ L ↔ t * (w i : ℤ) < 0 := fun w => by rw [mL, val]; constructor <;> intro K <;> linarith
  have up : ∀ w : Box d M, 0 ≤ t * (w i : ℤ) → w ∈ L ∨ mirror {i} w = w := fun w hw => by
    rcases hw.lt_or_eq with c | c
    · exact Or.inl ((mL w).2 c)
    · exact Or.inr (zero w c.symm)
  have down : ∀ w : Box d M, t * (w i : ℤ) ≤ 0 → mirror {i} w ∈ L ∨ mirror {i} w = w := fun w hw => by
    rcases hw.lt_or_eq with c | c
    · exact Or.inl ((mL' w).2 c)
    · exact Or.inr (zero w c)
  let ε : Bonds d M ≃ Bonds d M := Function.Involutive.toPerm (fun q : Bonds d M => (⟨(mirror {i} q.1.1, mirror {i} q.1.2), mirror_nb {i} q.2⟩ : Bonds d M))
    fun q => Subtype.ext (Prod.ext (mirror_mirror _ _) (mirror_mirror _ _))
  have side : ∀ q : Bonds d M, (q.1.1 ∈ L ∨ mirror {i} q.1.1 = q.1.1) ∧ (q.1.2 ∈ L ∨ mirror {i} q.1.2 = q.1.2) ∨
      (mirror {i} q.1.1 ∈ L ∨ mirror {i} q.1.1 = q.1.1) ∧ (mirror {i} q.1.2 ∈ L ∨ mirror {i} q.1.2 = q.1.2) := fun q => by
    have nb : ∑ k, |(q.1.1 k : ℤ) - (q.1.2 k : ℤ)| = 1 := q.2
    have h1 : |(q.1.1 i : ℤ) - (q.1.2 i : ℤ)| ≤ 1 :=
      (single_le_sum (f := fun k => |(q.1.1 k : ℤ) - (q.1.2 k : ℤ)|) (fun _ _ => abs_nonneg _) (mem_univ i)).trans (le_of_eq nb)
    rw [abs_le] at h1
    have h2 : (0 ≤ t * (q.1.1 i : ℤ) ∧ 0 ≤ t * (q.1.2 i : ℤ)) ∨ (t * (q.1.1 i : ℤ) ≤ 0 ∧ t * (q.1.2 i : ℤ) ≤ 0) := by
      rcases ht with c | c <;> rw [c] <;> omega
    exact h2.imp (fun h => ⟨up _ h.1, up _ h.2⟩) fun h => ⟨down _ h.1, down _ h.2⟩
  have hv : v ∈ L := (mL v).2 tv
  have hy : y ∈ L := (mL y).2 (by rw [h]; exact tv)
  have R := reflection (src := fun q : Bonds d M => q.1.1) (tgt := fun q : Bonds d M => q.1.2) (b := fun _ => β / 2) (fun _ => div_nonneg hβ (by norm_num))
    (mirror_mirror {i}) (L := L) (fun w hw K => by rw [mL] at hw; rw [mL'] at K; linarith) (fun w => by
      rcases le_total 0 (t * (w i : ℤ)) with c | c
      · exact (up w c).elim (fun K => Or.inr (Or.inl K)) Or.inl
      · exact (down w c).elim (fun K => Or.inr (Or.inr K)) Or.inl) ε (fun q => ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩) side hv hy
  exact R.1 X O hX

/-- **Symmetric ends (Lemma 5.3).** In the box `[-M, M]^d` let `X` lie on a coordinate axis and `O = -X`. Then `<p_X p_O (p*_v)²> ≤ <p_X p_O p*_v p*_{-v}>` for every `v`. -/
theorem symmetric_ends {β : ℝ} (hβ : 0 ≤ β) (j : Fin d) {X : Box d M} (hX : ∀ k, k ≠ j → (X k : ℤ) = 0) (v : Box d M) :
    boxMean d M β (pt X + pt (mirror univ X) - (2 : ℤ) • pt v) ≤ boxMean d M β (pt X + pt (mirror univ X) - pt v - pt (mirror univ v)) := by
  have key : ∀ S : Finset (Fin d), boxMean d M β (pt X + pt (mirror univ X) - (2 : ℤ) • pt v) ≤ boxMean d M β (pt X + pt (mirror univ X) - pt v - pt (mirror S v)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : mirror ∅ v = v := box_ext fun k => by rw [mirror_val]; simp
      exact le_of_eq (by rw [this, two_smul, sub_sub])
    | insert i S hi ih =>
      have e : mirror {i} (mirror S v) = mirror (insert i S) v := box_ext fun k => by
        rw [mirror_val, mirror_val, mirror_val]
        by_cases hk : k = i
        · subst hk; simp [hi]
        · simp [hk]
      rw [← e]
      refine ih.trans (box_step hβ i (by rw [mirror_val]; simp [hi]) ?_)
      by_cases hij : i = j
      · refine Or.inr (box_ext fun k => ?_)
        rw [mirror_val, mirror_val]
        by_cases hk : k = i
        · simp [hk]
        · simp [hk, hX k (by rw [← hij]; exact hk)]
      · exact Or.inl ⟨mirror_fix i (hX i hij), mirror_fix i (by rw [mirror_val]; simp [hX i hij])⟩
  exact key univ

end

end RotatorCurrents
