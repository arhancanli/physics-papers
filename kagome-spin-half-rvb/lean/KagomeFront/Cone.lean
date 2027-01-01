/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Fast

/-! # The cone of Lemma 9.1 (iii)

The end `E` of the plan on the target line moves only in the direction `g + 1` (`VirtualPlan.end_moves_left`, for each new plan).  If the front is `E - r u_g` up to an error at both times
(Lemma 9.1 (ii)), it has moved by `m u_(g+1) + (r - r') u_g` up to the two errors, with `m ≥ 0`: this is the cone between the directions `g` and `g + 1`. -/

namespace KagomeFront

theorem adv_cases (g x y : ℤ) : (g % 6 = 0 ∧ adv g x y = x) ∨ (g % 6 = 1 ∧ adv g x y = x + y) ∨ (g % 6 = 2 ∧ adv g x y = y) ∨ (g % 6 = 3 ∧ adv g x y = -x) ∨
    (g % 6 = 4 ∧ adv g x y = -x - y) ∨ (g % 6 = 5 ∧ adv g x y = -y) := by
  unfold adv
  split_ifs <;> omega

/-- two points on the same line parallel to the target line, the second not on the right of the first -/
theorem on_line {g : ℤ} {E E' : ℤ × ℤ} (h : advance g E = advance g E') (h2 : advance (g + 2) E ≤ advance (g + 2) E') : ∃ m : ℕ, E' = E + ku m (g + 1) := by
  refine ⟨(advance (g + 2) E' - advance (g + 2) E).toNat, ?_⟩
  have e : ((advance (g + 2) E' - advance (g + 2) E).toNat : ℤ) = advance (g + 2) E' - advance (g + 2) E := Int.toNat_of_nonneg (by omega)
  have key : E'.1 = E.1 + (advance (g + 2) E' - advance (g + 2) E) * ux (g + 1) ∧ E'.2 = E.2 + (advance (g + 2) E' - advance (g + 2) E) * uy (g + 1) := by
    have a1 := adv_sub g E'.1 E'.2 E.1 E.2
    have a2 := adv_sub (g + 2) E'.1 E'.2 E.1 E.2
    change _ = advance g E' - advance g E at a1
    change _ = advance (g + 2) E' - advance (g + 2) E at a2
    rw [← a2]
    have c1 := adv_cases g (E'.1 - E.1) (E'.2 - E.2)
    have c2 := adv_cases (g + 2) (E'.1 - E.1) (E'.2 - E.2)
    generalize adv g (E'.1 - E.1) (E'.2 - E.2) = A at *
    generalize adv (g + 2) (E'.1 - E.1) (E'.2 - E.2) = B at *
    rcases u_cases (g + 1) with ⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩ | ⟨k, a, b⟩ <;> rw [a, b] <;> omega
  apply Prod.ext
  · change E'.1 = E.1 + ((advance (g + 2) E' - advance (g + 2) E).toNat : ℤ) * ux (g + 1); rw [e]; exact key.1
  · change E'.2 = E.2 + ((advance (g + 2) E' - advance (g + 2) E).toNat : ℤ) * uy (g + 1); rw [e]; exact key.2

/-- **The cone.**  `E i` the end of the plan after `i` units (`i = 0, ..., N`), `O i` the front, `r i` the distance, `err i` the error: the front moves in the cone between `g` and `g + 1`. -/
theorem cone {g : ℤ} {N : ℕ} (E O err : ℕ → ℤ × ℤ) (r : ℕ → ℤ) (line : ∀ i, i < N → advance g (E (i + 1)) = advance g (E i))
    (left : ∀ i, i < N → advance (g + 2) (E i) ≤ advance (g + 2) (E (i + 1)))
    (front : ∀ i, i ≤ N → O i = ((E i).1 - r i * ux g + (err i).1, (E i).2 - r i * uy g + (err i).2)) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) :
    ∃ m : ℕ, (O t).1 - (O s).1 = m * ux (g + 1) + (r s - r t) * ux g + ((err t).1 - (err s).1) ∧
      (O t).2 - (O s).2 = m * uy (g + 1) + (r s - r t) * uy g + ((err t).2 - (err s).2) := by
  have mono : ∀ k, s + k ≤ N → advance g (E s) = advance g (E (s + k)) ∧ advance (g + 2) (E s) ≤ advance (g + 2) (E (s + k)) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, le_rfl⟩
    | succ k ih =>
      intro hk
      have a := ih (by omega)
      have b1 := line (s + k) (by omega)
      have b2 := left (s + k) (by omega)
      rw [show s + (k + 1) = s + k + 1 by omega]
      exact ⟨a.1.trans b1.symm, a.2.trans b2⟩
  obtain ⟨m, hm⟩ := (fun h => on_line h.1 h.2) (mono (t - s) (by omega))
  rw [show s + (t - s) = t by omega] at hm
  refine ⟨m, ?_, ?_⟩
  · rw [front t ht, front s (by omega), hm]
    change (E s).1 + (m : ℤ) * ux (g + 1) - r t * ux g + (err t).1 - ((E s).1 - r s * ux g + (err s).1) = _
    ring
  · rw [front t ht, front s (by omega), hm]
    change (E s).2 + (m : ℤ) * uy (g + 1) - r t * uy g + (err t).2 - ((E s).2 - r s * uy g + (err s).2) = _
    ring

end KagomeFront
