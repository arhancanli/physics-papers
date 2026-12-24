/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Block

/-!
# Positive integer matrices from integer Cholesky factors, up to a diagonally dominant rest
A sector of the block is a list of rows `(code, entry of the trial vector, row of L)`, the last row first.  `segOK` is the check that the kernel evaluates:
`T (8 K + 567 + v vᵀ) = L Lᵀ + R` with `|R_ij| ≤ ρ` for `i ≠ j` and `R_ii ≥ δ`.  If `δ ≥ (number of rows) ρ`, then `8 K + 567 + v vᵀ ≥ 0` on the sector (`sec_pos`).
-/

open Finset

noncomputable section

namespace RB

abbrev Row := ℕ × ℤ × List ℤ
def dot : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + dot l m
  | _, _ => 0
def rowOK (T ρ : ℤ) (c : ℕ) (v : ℤ) (l : List ℤ) : List Row → Bool
  | [] => true
  | r :: t => (Int.natAbs (T * (8 * Kz c r.1 + v * r.2.1) - dot l r.2.2)).ble ρ.toNat && rowOK T ρ c v l t
/-- The check of the first `n` rows of a list against all rows behind them. -/
def segOK (T ρ δ : ℤ) : ℕ → List Row → Bool
  | 0, _ => true
  | _ + 1, [] => true
  | n + 1, r :: t => decide (δ ≤ T * (8 * Kz r.1 r.1 + 567 + r.2.1 * r.2.1) - dot r.2.2 r.2.2) && rowOK T ρ r.1 r.2.1 r.2.2 t && segOK T ρ δ n t
/-- What the check means. -/
def Good (T ρ δ : ℤ) : List Row → Prop
  | [] => True
  | r :: t => δ ≤ T * (8 * Kz r.1 r.1 + 567 + r.2.1 * r.2.1) - dot r.2.2 r.2.2 ∧ (∀ s ∈ t, |T * (8 * Kz r.1 s.1 + r.2.1 * s.2.1) - dot r.2.2 s.2.2| ≤ ρ) ∧ Good T ρ δ t

theorem rowOK_sound {T ρ : ℤ} (hρ : 0 ≤ ρ) {c : ℕ} {v : ℤ} {l : List ℤ} : ∀ {t : List Row}, rowOK T ρ c v l t = true → ∀ s ∈ t, |T * (8 * Kz c s.1 + v * s.2.1) - dot l s.2.2| ≤ ρ
  | [], _, s, hs => absurd hs List.not_mem_nil
  | r :: t, h, s, hs => by
    unfold rowOK at h
    rw [Bool.and_eq_true] at h
    rcases List.mem_cons.1 hs with e | e
    · subst e
      have h1 := Nat.le_of_ble_eq_true h.1
      rw [Int.abs_eq_natAbs]; omega
    · exact rowOK_sound hρ h.2 s e
theorem segOK_sound {T ρ δ : ℤ} (hρ : 0 ≤ ρ) : ∀ {n : ℕ} {t : List Row}, segOK T ρ δ n t = true → Good T ρ δ (t.drop n) → Good T ρ δ t
  | 0, _, _, h => h
  | _ + 1, [], _, _ => trivial
  | n + 1, r :: t, h, h' => by
    unfold segOK at h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    exact ⟨of_decide_eq_true h.1.1, rowOK_sound hρ h.1.2, segOK_sound hρ h.2 h'⟩

/-! ### Quadratic forms on lists -/
section quad
variable {β : Type}
/-- `∑_{r, s in t} f r s x_r x_s` for symmetric `f`. -/
def Qf (f : β → β → ℝ) (x : β → ℝ) : List β → ℝ
  | [] => 0
  | r :: t => f r r * x r ^ 2 + 2 * x r * (t.map fun s => f r s * x s).sum + Qf f x t
theorem sum_mul_list (c : ℝ) (g : β → ℝ) (t : List β) : c * (t.map g).sum = (t.map fun s => c * g s).sum := by
  induction t with
  | nil => simp
  | cons a t ih => simp only [List.map_cons, List.sum_cons, mul_add, ih]
theorem Qf_gram (g : β → ℕ → ℝ) (x : β → ℝ) (K : ℕ) (t : List β) : Qf (fun r s => ∑ k ∈ range K, g r k * g s k) x t = ∑ k ∈ range K, ((t.map fun s => g s k * x s).sum) ^ 2 := by
  induction t with
  | nil => simp [Qf]
  | cons r t ih =>
    have h1 : (t.map fun s => (∑ k ∈ range K, g r k * g s k) * x s).sum = ∑ k ∈ range K, g r k * (t.map fun s => g s k * x s).sum := by
      clear ih; induction t with
      | nil => simp
      | cons a t ih => simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]; rw [ih, sum_mul]; congr 1; exact sum_congr rfl fun k _ => by ring
    simp only [Qf, ih, h1, List.map_cons, List.sum_cons]
    rw [sum_mul, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun k _ => by ring
theorem Qf_congr {f g : β → β → ℝ} (x : β → ℝ) : ∀ {t : List β}, (∀ r ∈ t, ∀ s ∈ t, f r s = g r s) → Qf f x t = Qf g x t
  | [], _ => rfl
  | r :: t, h => by
    unfold Qf
    rw [h r List.mem_cons_self r List.mem_cons_self, Qf_congr x fun r hr s hs => h r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs),
      List.map_congr_left fun s hs => by rw [h r List.mem_cons_self s (List.mem_cons_of_mem _ hs)]]
theorem Qf_full {f : β → β → ℝ} (hf : ∀ r s, f r s = f s r) (x : β → ℝ) (t : List β) : Qf f x t = (t.map fun r => (t.map fun s => f r s * x r * x s).sum).sum := by
  induction t with
  | nil => simp [Qf]
  | cons r t ih =>
    have h1 : (t.map fun s => f r s * x r * x s).sum = x r * (t.map fun s => f r s * x s).sum := by
      rw [sum_mul_list]; congr 1; exact List.map_congr_left fun s _ => by ring
    have h2 : (t.map fun s => f s r * x s * x r).sum = x r * (t.map fun s => f r s * x s).sum := by
      rw [sum_mul_list]; congr 1; exact List.map_congr_left fun s _ => by rw [hf s r]; ring
    simp only [Qf, ih, List.map_cons, List.sum_cons, List.sum_map_add, h1, h2]; ring
end quad

theorem dot_sum : ∀ (l m : List ℤ) (K : ℕ), m.length ≤ K → ((dot l m : ℤ) : ℝ) = ∑ k ∈ range K, ((l.getD k 0 : ℤ) : ℝ) * ((m.getD k 0 : ℤ) : ℝ)
  | [], m, K, _ => by simp [dot]
  | a :: l, [], K, _ => by simp [dot]
  | a :: l, b :: m, 0, h => by simp at h
  | a :: l, b :: m, K + 1, h => by
    rw [sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [← dot_sum l m K (by simpa using h)]
    show ((a * b + dot l m : ℤ) : ℝ) = _
    push_cast; ring

/-- The bound with the rest: pairs cost at most `ρ (∑ |x|)²`. -/
theorem good_bound {T ρ δ : ℤ} (hρ : 0 ≤ ρ) (x : Row → ℝ) : ∀ {t : List Row}, Good T ρ δ t →
    Qf (fun r s => ((dot r.2.2 s.2.2 : ℤ) : ℝ)) x t + (δ : ℝ) * (t.map fun r => x r ^ 2).sum - ρ * ((t.map fun r => |x r|).sum ^ 2 - (t.map fun r => x r ^ 2).sum)
      ≤ T * (Qf (fun r s => 8 * (Kz r.1 s.1 : ℝ) + r.2.1 * s.2.1) x t + 567 * (t.map fun r => x r ^ 2).sum)
  | [], _ => by simp [Qf]
  | r :: t, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have ih := good_bound hρ x h3
    have h1' : (δ : ℝ) ≤ T * (8 * (Kz r.1 r.1 : ℝ) + 567 + r.2.1 * r.2.1) - (dot r.2.2 r.2.2 : ℤ) := by exact_mod_cast h1
    have h2' : x r * (t.map fun s => ((dot r.2.2 s.2.2 : ℤ) : ℝ) * x s).sum - ρ * |x r| * (t.map fun s => |x s|).sum ≤ T * (x r * (t.map fun s => (8 * (Kz r.1 s.1 : ℝ) + r.2.1 * s.2.1) * x s).sum) := by
      clear ih h3 h1 h1'
      induction t with
      | nil => simp
      | cons s t ih =>
        have h4 := ih fun q hq => h2 q (List.mem_cons_of_mem _ hq)
        have h5 : |(T * (8 * (Kz r.1 s.1 : ℝ) + r.2.1 * s.2.1) - (dot r.2.2 s.2.2 : ℤ))| ≤ ρ := by exact_mod_cast h2 s List.mem_cons_self
        have h6 : |(T * (8 * (Kz r.1 s.1 : ℝ) + r.2.1 * s.2.1) - (dot r.2.2 s.2.2 : ℤ)) * (x r * x s)| ≤ ρ * (|x r| * |x s|) := by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right h5 (by positivity)
        have h7 := (abs_le.1 h6).1
        simp only [List.map_cons, List.sum_cons, mul_add] at h4 ⊢
        nlinarith
    have h8 := mul_le_mul_of_nonneg_right h1' (sq_nonneg (x r))
    simp only [Qf, List.map_cons, List.sum_cons]
    have h9 : (ρ : ℝ) * |x r| ^ 2 = ρ * x r ^ 2 := by rw [sq_abs]
    linarith
theorem sq_sum_le (x : Row → ℝ) (t : List Row) : (t.map fun r => |x r|).sum ^ 2 ≤ t.length * (t.map fun r => x r ^ 2).sum := by
  induction t with
  | nil => simp
  | cons r t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]; push_cast
    have h1 := sq_abs (x r)
    set s := (t.map fun r => |x r|).sum
    set q := (t.map fun r => x r ^ 2).sum
    have hq : 0 ≤ q := List.sum_nonneg (by intro y hy; obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; positivity)
    have hs : 0 ≤ s := List.sum_nonneg (by intro y hy; obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; positivity)
    rcases Nat.eq_zero_or_pos t.length with h0 | h0
    · have : t = [] := List.length_eq_zero_iff.1 h0
      subst this; simp [s, q, h1]
    have hn : (0 : ℝ) < t.length := by exact_mod_cast h0
    -- `2 |x| s ≤ n x² + s²/n ≤ n x² + q`
    have h3 : 0 ≤ (t.length * |x r| - s) ^ 2 := sq_nonneg _
    have h1n : (t.length : ℝ) ^ 2 * |x r| ^ 2 = (t.length : ℝ) ^ 2 * x r ^ 2 := by rw [h1]
    have h4 : t.length * (2 * |x r| * s) ≤ t.length * (t.length * x r ^ 2 + q) := by linarith
    have h5 := le_of_mul_le_mul_left h4 hn
    linarith
/-- **A checked sector is positive.** -/
theorem sec_pos {T ρ δ : ℤ} (hT : 0 < T) (hρ : 0 ≤ ρ) {t : List Row} (h : Good T ρ δ t) (hδ : t.length * ρ ≤ δ) (x : Row → ℝ) :
    0 ≤ Qf (fun r s => 8 * (Kz r.1 s.1 : ℝ) + r.2.1 * s.2.1) x t + 567 * (t.map fun r => x r ^ 2).sum := by
  have h1 := good_bound hρ x h
  obtain ⟨K, hK⟩ : ∃ K, ∀ r ∈ t, r.2.2.length ≤ K := by
    clear h1 h hδ
    induction t with
    | nil => exact ⟨0, by simp⟩
    | cons r t ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨max K r.2.2.length, fun s hs => ?_⟩
      rcases List.mem_cons.1 hs with e | e
      · subst e; exact le_max_right _ _
      · exact (hK s e).trans (le_max_left _ _)
  have h2 : 0 ≤ Qf (fun r s : Row => ((dot r.2.2 s.2.2 : ℤ) : ℝ)) x t := by
    rw [Qf_congr (g := fun r s : Row => ∑ k ∈ range K, ((r.2.2.getD k 0 : ℤ) : ℝ) * ((s.2.2.getD k 0 : ℤ) : ℝ)) x fun r _ s hs => dot_sum _ _ K (hK s hs), Qf_gram]
    exact sum_nonneg fun k _ => sq_nonneg _
  have h3 := sq_sum_le x t
  have hq : 0 ≤ (t.map fun r => x r ^ 2).sum := List.sum_nonneg (by intro y hy; obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy; positivity)
  have hδ' : (t.length : ℝ) * ρ ≤ δ := by exact_mod_cast hδ
  have hρ' : (0 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have h4 := mul_le_mul_of_nonneg_left h3 hρ'
  have h5 := mul_le_mul_of_nonneg_right hδ' hq
  have h6 : 0 ≤ (T : ℝ) * (Qf (fun r s => 8 * (Kz r.1 s.1 : ℝ) + r.2.1 * s.2.1) x t + 567 * (t.map fun r => x r ^ 2).sum) := by nlinarith [mul_nonneg hρ' hq]
  exact nonneg_of_mul_nonneg_right h6 hT'
end RB
#print axioms RB.sec_pos
