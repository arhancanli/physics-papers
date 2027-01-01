/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.EarCheck
import KagomeFront.Ears
/-! # Lemma 9.2 (ears): the triangles and steps of the patch as numbers -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace KagomeFront.Ear
open Win
def codeP (p : ℤ × ℤ) : ℕ := ((p.1 + 8) * 16 + (p.2 + 8)).toNat
def codeS (s : Win.Step) : ℕ := 3 * codeP s.1 + s.2
def codeT (T : Win.Tri) : ℕ := 2 * codeP T.1 + (if T.2 then 1 else 0)
def decT (n : ℕ) : Win.Tri := ((((n / 2 / 16 : ℕ) : ℤ) - 8, ((n / 2 % 16 : ℕ) : ℤ) - 8), n % 2 == 1)
def rs (s : Win.Step) : Bool := decide (-8 ≤ s.1.1 ∧ s.1.1 < 8 ∧ -8 ≤ s.1.2 ∧ s.1.2 < 8 ∧ s.2 < 3)
theorem codeS_inj {s t : Win.Step} (h : rs s = true) (h' : rs t = true) (e : codeS s = codeS t) : s = t := by
  simp only [rs, decide_eq_true_eq] at h h'
  obtain ⟨⟨a, b⟩, k⟩ := s; obtain ⟨⟨a', b'⟩, k'⟩ := t
  simp only [codeS, codeP] at h h' e
  have : a = a' ∧ b = b' ∧ k = k' := by omega
  obtain ⟨rfl, rfl, rfl⟩ := this; rfl
/-- the numbers of the 62 triangles of the patch -/
def PC : List ℕ := [179, 181, 207, 208, 209, 210, 211, 212, 213, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 330, 331, 332, 333, 334, 335, 336, 337, 338, 339, 362, 363, 364, 365, 366, 367, 368, 394, 396]
def w0 : ℕ := 408
theorem w0_eq : codeS (Win.stp (0, 0) 0) = w0 := by decide +kernel
theorem patch_code : ∀ T ∈ patch 0, codeT T ∈ PC := by decide +kernel
theorem patch_dec : ∀ n ∈ PC, ∃ T ∈ patch 0, codeT T = n := by decide +kernel
theorem patch_side : ∀ T ∈ patch 0, ∀ k : Fin 3, rs (ring3 T k) = true ∧ sideN (codeT T) k.1 = codeS (ring3 T k) := by decide +kernel
theorem patch_own : ∀ T ∈ patch 0, ∀ k k' : Fin 3, ring3 T k = ring3 T k' → k = k' := by decide +kernel
theorem patch_back : ∀ T ∈ patch 0, decT (codeT T) = T := by decide +kernel
theorem patch_inj {T T' : Win.Tri} (h : T ∈ patch 0) (h' : T' ∈ patch 0) (e : codeT T = codeT T') : T = T' := by rw [← patch_back T h, e, patch_back T' h']
/-- the other triangle at a side -/
def opp (n k : ℕ) : ℕ := if n % 2 = 1 then (if k = 0 then 3 * (2 * (n / 2 + 15)) + 1 else if k = 1 then 3 * (2 * (n / 2 + 16)) + 2 else 3 * (2 * (n / 2)))
  else (if k = 0 then 3 * (2 * (n / 2) + 1) + 2 else if k = 1 then 3 * (2 * (n / 2 - 15) + 1) else 3 * (2 * (n / 2 - 16) + 1) + 1)
theorem opp_gen {n n' : ℕ} (h : 32 ≤ n) (h' : 32 ≤ n') (k k' : Fin 3) (e : sideN n k.1 = sideN n' k'.1) : (n = n' ∧ k = k') ∨ opp n k.1 = 3 * n' + k'.1 := by
  rcases Nat.mod_two_eq_zero_or_one n with a | a <;> rcases Nat.mod_two_eq_zero_or_one n' with b | b <;> fin_cases k <;> fin_cases k' <;> simp [sideN, opp, a, b] at e ⊢ <;> omega
theorem mem3 : ∀ k : Fin 3, k.1 ∈ [0, 1, 2] := by decide
theorem PC_big : ∀ n ∈ PC, 32 ≤ n := by decide +kernel
theorem opp_spec {n n' : ℕ} (h : n ∈ PC) (h' : n' ∈ PC) (k k' : Fin 3) (e : sideN n k.1 = sideN n' k'.1) : (n = n' ∧ k = k') ∨ opp n k.1 = 3 * n' + k'.1 := opp_gen (PC_big n h) (PC_big n' h') k k' e
theorem mem_ring {T : Win.Tri} {s : Win.Step} : s ∈ sides T ↔ ∃ k, ring3 T k = s := by
  obtain ⟨p, _ | _⟩ := T
  · constructor
    · intro h; simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [sides, ring3]
  · constructor
    · intro h; simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨2, rfl⟩, ⟨1, rfl⟩]
    · rintro ⟨k, rfl⟩; fin_cases k <;> simp [sides, ring3]
theorem near_iff {T : Win.Tri} : Near (0, 0) 0 T ↔ T ∈ patch 0 := by unfold Near; simp

end KagomeFront.Ear
