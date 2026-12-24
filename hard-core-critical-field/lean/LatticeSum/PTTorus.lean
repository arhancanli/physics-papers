/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTMirror

/-!
# The torus and its mirrors

Sites `Fin d → ZMod (2 n)`, `n ≥ 1`; the bond `(x, i)` joins `x` to `x + e_i`. For a direction `μ` and `j : ZMod (2 n)` the mirror `mir μ j` cuts the
bonds between the coordinates `j` and `j + 1` and the opposite ones. Every bond is cut by some mirror, and the torus is connected.
So the chessboard estimate and Gaussian domination hold on the torus: `torus_chessboard`, `torus_gaussian_domination`.
-/

open Finset

namespace Potts
variable {d n : ℕ}

abbrev Tor (d n : ℕ) := Fin d → ZMod (2 * n)
/-- The first end of a bond. -/
def bs (e : Tor d n × Fin d) : Tor d n := e.1
/-- The second end of a bond. -/
def bt (e : Tor d n × Fin d) : Tor d n := e.1 + Pi.single e.2 1

section Ring
variable [hn : NeZero n]

instance neZero_two_mul : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩

theorem val_reflect (z : ZMod (2 * n)) : (-z - 1).val = 2 * n - 1 - z.val := by
  have h := ZMod.val_lt z
  have hn := NeZero.ne n
  have e : (-z - 1 : ZMod (2 * n)) = ((2 * n - 1 - z.val : ℕ) : ZMod (2 * n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    push_cast; ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem val_succ (z : ZMod (2 * n)) (h : z.val ≠ 2 * n - 1) : (z + 1).val = z.val + 1 := by
  have h1 := ZMod.val_lt z
  have e : (z + 1 : ZMod (2 * n)) = ((z.val + 1 : ℕ) : ZMod (2 * n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem val_neg_one : (-1 : ZMod (2 * n)).val = 2 * n - 1 := by
  have h := val_reflect (0 : ZMod (2 * n))
  simpa using h

/-- If `z` and `z + 1` lie in different halves of the ring, then `2 z + 2 = 0`. -/
theorem two_mul_of_cross (z : ZMod (2 * n)) (h : ¬ (z.val < n ↔ (z + 1).val < n)) : 2 * z + 2 = 0 := by
  have hz : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
    have := ZMod.natCast_self (2 * n); push_cast at this; exact this
  have h0 := NeZero.ne n
  have h2 : (z.val : ZMod (2 * n)) = z := ZMod.natCast_zmod_val _
  by_cases h1 : z.val = 2 * n - 1
  · rw [← h2, h1, Nat.cast_sub (by omega)]; push_cast; rw [hz]; ring
  · rw [val_succ z h1] at h
    have h3 : z.val = n - 1 := by omega
    rw [← h2, h3, Nat.cast_sub (by omega), mul_sub, hz]; push_cast; ring

end Ring

/-- The reflection `x_μ ↦ 2 j + 1 - x_μ`. -/
def refl (μ : Fin d) (j : ZMod (2 * n)) (x : Tor d n) : Tor d n := fun i => if i = μ then 2 * j + 1 - x i else x i

theorem refl_refl (μ : Fin d) (j : ZMod (2 * n)) (x : Tor d n) : refl μ j (refl μ j x) = x := by
  funext i; unfold refl; split_ifs <;> ring

theorem refl_shift_ne (μ : Fin d) (j : ZMod (2 * n)) (x : Tor d n) {ν : Fin d} (h : ν ≠ μ) :
    refl μ j (x + Pi.single ν 1) = refl μ j x + Pi.single ν 1 := by
  funext i
  by_cases hi : i = μ
  · subst hi; simp [refl, Pi.single_apply, h.symm]
  · simp [refl, hi]

theorem refl_shift_self (μ : Fin d) (j : ZMod (2 * n)) (x : Tor d n) :
    refl μ j (x + Pi.single μ 1) + Pi.single μ 1 = refl μ j x := by
  funext i
  by_cases hi : i = μ
  · subst hi; simp [refl]; ring
  · simp [refl, hi, Pi.single_apply]

variable [hn : NeZero n]

/-- The mirror of direction `μ` at `j`: the left half is `j + 1 ≤ x_μ < j + 1 + n`. -/
def mir (μ : Fin d) (j : ZMod (2 * n)) : Mirror (bs (d := d) (n := n)) bt where
  r := refl μ j
  left x := (x μ - (j + 1)).val < n
  dec _ := inferInstance
  ρ e := if e.2 = μ then (refl μ j (bt e), e.2) else (refl μ j (bs e), e.2)
  rr := refl_refl μ j
  left_r x := by
    have h1 : refl μ j x μ - (j + 1) = -(x μ - (j + 1)) - 1 := by simp [refl]; ring
    have h2 := ZMod.val_lt (x μ - (j + 1))
    have h3 := NeZero.ne n
    rw [h1, val_reflect]; omega
  ρρ e := by
    obtain ⟨x, ν⟩ := e
    by_cases h : ν = μ
    · subst h; simp only [if_true, bt, refl_shift_self, refl_refl]
    · simp only [h, if_false, bs, refl_refl]
  cross_eq e h := by
    obtain ⟨x, ν⟩ := e
    simp only [bs, bt] at h ⊢
    by_cases hν : ν = μ
    · subst hν
      have h1 : (x + Pi.single ν 1 : Tor d n) ν - (j + 1) = (x ν - (j + 1)) + 1 := by
        rw [Pi.add_apply, Pi.single_eq_same]; ring
      rw [h1] at h
      have h2 := two_mul_of_cross _ h
      funext i
      by_cases hi : i = ν
      · subst hi; simp only [Pi.add_apply, Pi.single_eq_same, refl, if_true]; linear_combination h2
      · simp [refl, hi]
    · exact absurd (by simp [Pi.single_apply, Ne.symm hν]) h
  ends e h := by
    obtain ⟨x, ν⟩ := e
    by_cases hν : ν = μ
    · subst hν; right; simp only [if_true, bs, bt, refl_shift_self, and_self]
    · left; simp only [hν, if_false, bs, bt, refl_shift_ne _ _ _ hν, and_self]

theorem cut_mir (e : Tor d n × Fin d) : e ∈ (mir e.2 (e.1 e.2)).cut := by
  obtain ⟨x, ν⟩ := e
  have h3 := NeZero.ne n
  have h1 : x ν - (x ν + 1) = -1 := by ring
  have h2 : (x + Pi.single ν 1 : Tor d n) ν - (x ν + 1) = 0 := by rw [Pi.add_apply, Pi.single_eq_same, sub_self]
  rw [Mirror.cut, mem_filter]
  refine ⟨mem_univ _, ?_⟩
  show ¬ ((x ν - (x ν + 1)).val < n ↔ ((x + Pi.single ν 1 : Tor d n) ν - (x ν + 1)).val < n)
  rw [h1, h2, val_neg_one, ZMod.val_zero]
  omega

theorem tor_conn {A : Type*} (h : Tor d n → A) (hh : ∀ e, h (bs e) = h (bt e)) (x y : Tor d n) : h x = h y := by
  have h1 : ∀ (i : Fin d) (m : ℕ) (x : Tor d n), h (x + Pi.single i (m : ZMod (2 * n))) = h x := by
    intro i m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have := hh (x + Pi.single i (m : ZMod (2 * n)), i)
      simp only [bs, bt] at this
      rw [← ih x, this, add_assoc, ← Pi.single_add]; push_cast; rfl
  have h2 : ∀ (s : Finset (Fin d)) (x : Tor d n), h (∑ i ∈ s, Pi.single i (x i)) = h 0 := by
    intro s x
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [sum_insert hi, add_comm, ← ih]
      have := h1 i (x i).val (∑ i ∈ s, Pi.single i (x i))
      rwa [ZMod.natCast_zmod_val] at this
  have h3 : ∀ x, h x = h 0 := fun x => by rw [← h2 univ x, univ_sum_single]
  rw [h3 x, h3 y]

variable {X S I : Type*} [Fintype S] [Nonempty S] [Fintype I] (w : X × S → ℝ) (ξ : X × S → I → ℝ)

/-- **The chessboard estimate on the torus** of side `2 n` in any dimension. -/
theorem torus_chessboard (z : X → ℝ) (hz : ∀ u, 0 < z u)
    (hconst : ∀ u, |Zf (bs (d := d) (n := n)) bt w ξ (fun _ => u)| = z u ^ Fintype.card (Tor d n)) (h : Tor d n → X) :
    |Zf bs bt w ξ h| ≤ ∏ x, z (h x) :=
  chessboard w ξ (fun p : Fin d × ZMod (2 * n) => mir p.1 p.2) (fun e => ⟨(e.2, e.1 e.2), cut_mir e⟩)
    (fun h hh => tor_conn h hh) z hz hconst h

/-- **Gaussian domination on the torus** of side `2 n` in any dimension. -/
theorem torus_gaussian_domination (u0 : X)
    (hw : ∀ u a, w (u, a) = w (u0, a)) (hξ : ∀ u a b, bw ξ (u, a) (u, b) = bw ξ (u0, a) (u0, b))
    (hpos : 0 < Zf (bs (d := d) (n := n)) bt w ξ (fun _ => u0)) (h : Tor d n → X) :
    |Zf bs bt w ξ h| ≤ Zf (bs (d := d) (n := n)) bt w ξ (fun _ => u0) :=
  gaussian_domination w ξ (fun p : Fin d × ZMod (2 * n) => mir p.1 p.2) (fun e => ⟨(e.2, e.1 e.2), cut_mir e⟩)
    (fun h hh => tor_conn h hh) u0 hw hξ hpos h

end Potts
