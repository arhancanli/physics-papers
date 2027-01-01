/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Costs

/-! # Lemma 7.4: the inequalities for the last plan, for all lengths

Every plan that the replacements of Lemma 7.3 can produce from `N = (x; Λ, Q, ...)` has one of three forms in front of an unchanged piece of `N` (file LegalList).  `Loop`: these forms cost at most `E` more
than `N`.  The proof is by the period of the costs from finite lists for lengths below 8; the table `T l s` bounds what `s` more edges on a ray cost, `U b` a run straight on at a tip.
Second program:  -/

namespace KagomeFront.Cost

variable {w : List ℕ} {h : ℕ}

/-- a table for `0, ..., 7`, continued with the period -/
def ext (h : ℕ) (T : List ℕ) (s : ℕ) : ℕ := if s < 8 then T.getD s 0 else T.getD (6 + s % 2) 0 + h * ((s - 6) / 2)

theorem ext_small (h : ℕ) (T : List ℕ) {s : ℕ} (hs : s < 8) : ext h T s = T.getD s 0 := if_pos hs

theorem ext_per (h : ℕ) (T : List ℕ) {s : ℕ} (hs : 6 ≤ s) : ext h T (s + 2) = ext h T s + h := by
  unfold ext
  rw [if_neg (by omega), show (s + 2) % 2 = s % 2 by omega, show (s + 2 - 6) / 2 = (s - 6) / 2 + 1 by omega, Nat.mul_add, Nat.mul_one]
  split_ifs with h1
  · have : s = 6 ∨ s = 7 := by omega
    rcases this with rfl | rfl <;> simp
  · exact (Nat.add_assoc _ _ _).symm

theorem down2 {F : ℕ → ℕ → Prop} (base : ∀ b < 8, ∀ j < 8, F b j) (s1 : ∀ b j, 6 ≤ b → F b j → F (b + 2) j) (s2 : ∀ b j, 6 ≤ j → F b j → F b (j + 2)) : ∀ b j, F b j := fun b =>
  down (P := fun b => ∀ j, F b j) (fun b hb => down (P := fun j => F b j) (fun j hj => base b hb j hj) (fun j hj => s2 b j hj)) (fun b hb ih j => s1 b j hb (ih j)) b

theorem down3 {F : ℕ → ℕ → ℕ → Prop} (base : ∀ b < 8, ∀ s < 8, ∀ j < 8, F b s j) (s1 : ∀ b s j, 6 ≤ b → F b s j → F (b + 2) s j) (s2 : ∀ b s j, 6 ≤ s → F b s j → F b (s + 2) j)
    (s3 : ∀ b s j, 6 ≤ j → F b s j → F b s (j + 2)) : ∀ b s j, F b s j := fun b =>
  down (P := fun b => ∀ s j, F b s j) (fun b hb => down2 (fun s hs j hj => base b hb s hs j hj) (fun s j hs => s2 b s j hs) (fun s j hj => s3 b s j hj)) (fun b hb ih s j => s1 b s j hb (ih s j)) b

/-- **The inequalities behind the form of the last plan.** -/
structure Loop (w : List ℕ) (h E : ℕ) : Prop where
  /-- two rays in one -/
  merge : ∀ (l : Bool) (x : Fin 6) (A B : ℕ), 1 ≤ A → (x.val = 1 → 2 ≤ A) → 2 ≤ B → X w l 1 (A + B) ≤ X w false x A + X w l 1 B
  g1 : ∀ (l : Bool) (x : Fin 6) (b s j Q : ℕ), 1 ≤ b → (x.val = 1 ∨ 1 ≤ s + j) → (x.val = 1 → 2 ≤ b + s + j) → 2 ≤ Q → X w false 0 b + X w l 1 (Q + s) ≤ X w false x (b + s + j) + X w l 1 Q + E
  g1l : ∀ (x : Fin 6) (b j : ℕ), 1 ≤ b → X w true 0 b ≤ X w true x (b + j) + E
  g2 : ∀ (l : Bool) (x : Fin 6) (K s j Q : ℕ), 2 ≤ K → 2 ≤ Q → X w false 0 1 + X w false 1 K + X w l 1 (Q + s) ≤ X w false x (K + s + 3 + j) + X w l 1 Q + E
  g2l : ∀ (x : Fin 6) (K j : ℕ), 2 ≤ K → X w false 0 1 + X w true 1 K ≤ X w true x (K + 3 + j) + E
  g3 : ∀ (l : Bool) (x z : Fin 6) (b s j Q : ℕ), 2 ≤ z.val → 1 ≤ b → 2 ≤ Q → X w false z b + X w l 1 (Q + s) ≤ X w false x (b + s + 1 + j) + X w l 1 Q + E
  g3l : ∀ (x z : Fin 6) (b j : ℕ), 2 ≤ z.val → 1 ≤ b → X w true z b ≤ X w true x (b + 1 + j) + E

/-- the finite lists -/
abbrev LoopBox (w : List ℕ) (E : ℕ) (T : Bool → List ℕ) (U : List ℕ) : Prop :=
  (∀ (l : Bool), ∀ s < 8, ∀ Q < 8, 2 ≤ Q → X w l 1 (Q + s) ≤ X w l 1 Q + (T l).getD s 0) ∧
  (∀ (z : Fin 6), ∀ b < 8, 2 ≤ z.val → 1 ≤ b → X w false z b ≤ U.getD b 0) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ A < 8, ∀ B < 8, 1 ≤ A → (x.val = 1 → 2 ≤ A) → 2 ≤ B → X w l 1 (A + B) ≤ X w false x A + X w l 1 B) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ b < 8, ∀ s < 8, ∀ j < 8, 1 ≤ b → (x.val = 1 ∨ 1 ≤ s + j) → (x.val = 1 → 2 ≤ b + s + j) → X w false 0 b + (T l).getD s 0 ≤ X w false x (b + s + j) + E) ∧
  (∀ (x : Fin 6), ∀ b < 8, ∀ j < 8, 1 ≤ b → X w true 0 b ≤ X w true x (b + j) + E) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ K < 8, ∀ s < 8, ∀ j < 8, 2 ≤ K → X w false 0 1 + X w false 1 K + (T l).getD s 0 ≤ X w false x (K + s + 3 + j) + E) ∧
  (∀ (x : Fin 6), ∀ K < 8, ∀ j < 8, 2 ≤ K → X w false 0 1 + X w true 1 K ≤ X w true x (K + 3 + j) + E) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ b < 8, ∀ s < 8, ∀ j < 8, 1 ≤ b → U.getD b 0 + (T l).getD s 0 ≤ X w false x (b + s + 1 + j) + E) ∧
  (∀ (x z : Fin 6), ∀ b < 8, ∀ j < 8, 2 ≤ z.val → 1 ≤ b → X w true z b ≤ X w true x (b + 1 + j) + E)

theorem loop_of {E : ℕ} {T : Bool → List ℕ} {U : List ℕ} (P : Period w h) (B : LoopBox w E T U) : Loop w h E := by
  obtain ⟨bT, bU, b3, b4, b5, b6, b7, b8, b9⟩ := B
  have tT : ∀ (l : Bool) (s Q : ℕ), 2 ≤ Q → X w l 1 (Q + s) ≤ X w l 1 Q + ext h (T l) s := fun l =>
    down2 (fun s hs Q hQ h2 => by rw [ext_small _ _ hs]; exact bT l s hs Q hQ h2)
      (fun s Q hs ih h2 => by rw [show Q + (s + 2) = Q + s + 2 by omega, per P l 1 (by omega), ext_per _ _ hs]; have := ih h2; omega)
      (fun s Q hQ ih h2 => by rw [show Q + 2 + s = Q + s + 2 by omega, per P l 1 (by omega), per P l 1 hQ]; have := ih (by omega); omega)
  have tU : ∀ (z : Fin 6) (b : ℕ), 2 ≤ z.val → 1 ≤ b → X w false z b ≤ ext h U b := fun z =>
    down (P := fun b => 2 ≤ z.val → 1 ≤ b → X w false z b ≤ ext h U b) (fun b hb h1 h2 => by rw [ext_small _ _ hb]; exact bU z b hb h1 h2)
      (fun b hb ih h1 h2 => by rw [per P false z hb, ext_per _ _ hb]; have := ih h1 (by omega); omega)
  have t4 : ∀ (l : Bool) (x : Fin 6) (b s j : ℕ), 1 ≤ b → (x.val = 1 ∨ 1 ≤ s + j) → (x.val = 1 → 2 ≤ b + s + j) → X w false 0 b + ext h (T l) s ≤ X w false x (b + s + j) + E := fun l x =>
    down3 (fun b hb s hs j hj h1 h2 h3 => by rw [ext_small _ _ hs]; exact b4 l x b hb s hs j hj h1 h2 h3)
      (fun b s j hb ih h1 h2 h3 => by rw [show b + 2 + s + j = b + s + j + 2 by omega, per P false 0 hb, per P false x (by omega)]; have := ih (by omega) h2 (by omega); omega)
      (fun b s j hb ih h1 h2 h3 => by rw [show b + (s + 2) + j = b + s + j + 2 by omega, ext_per _ _ hb, per P false x (by omega)]; have := ih h1 (by omega) (by omega); omega)
      (fun b s j hb ih h1 h2 h3 => by rw [show b + s + (j + 2) = b + s + j + 2 by omega, per P false x (by omega)]; have := ih h1 (by omega) (by omega); omega)
  have t6 : ∀ (l : Bool) (x : Fin 6) (K s j : ℕ), 2 ≤ K → X w false 0 1 + X w false 1 K + ext h (T l) s ≤ X w false x (K + s + 3 + j) + E := fun l x =>
    down3 (fun b hb s hs j hj h1 => by rw [ext_small _ _ hs]; exact b6 l x b hb s hs j hj h1)
      (fun b s j hb ih h1 => by rw [show b + 2 + s + 3 + j = b + s + 3 + j + 2 by omega, per P false 1 hb, per P false x (by omega)]; have := ih (by omega); omega)
      (fun b s j hb ih h1 => by rw [show b + (s + 2) + 3 + j = b + s + 3 + j + 2 by omega, ext_per _ _ hb, per P false x (by omega)]; have := ih h1; omega)
      (fun b s j hb ih h1 => by rw [show b + s + 3 + (j + 2) = b + s + 3 + j + 2 by omega, per P false x (by omega)]; have := ih h1; omega)
  have t8 : ∀ (l : Bool) (x : Fin 6) (b s j : ℕ), 1 ≤ b → ext h U b + ext h (T l) s ≤ X w false x (b + s + 1 + j) + E := fun l x =>
    down3 (fun b hb s hs j hj h1 => by rw [ext_small _ _ hs, ext_small _ _ hb]; exact b8 l x b hb s hs j hj h1)
      (fun b s j hb ih h1 => by rw [show b + 2 + s + 1 + j = b + s + 1 + j + 2 by omega, ext_per _ _ hb, per P false x (by omega)]; have := ih (by omega); omega)
      (fun b s j hb ih h1 => by rw [show b + (s + 2) + 1 + j = b + s + 1 + j + 2 by omega, ext_per _ _ hb, per P false x (by omega)]; have := ih h1; omega)
      (fun b s j hb ih h1 => by rw [show b + s + 1 + (j + 2) = b + s + 1 + j + 2 by omega, per P false x (by omega)]; have := ih h1; omega)
  refine ⟨fun l x => ?_, fun l x b s j Q h1 h2 h3 h4 => ?_, fun x => ?_, fun l x K s j Q h1 h2 => ?_, fun x => ?_, fun l x z b s j Q h1 h2 h3 => ?_, fun x z => ?_⟩
  · exact down2 (fun A hA B hB => b3 l x A hA B hB)
      (fun A B hA ih h1 h2 h3 => by rw [show A + 2 + B = A + B + 2 by omega, per P l 1 (by omega), per P false x hA]; have := ih (by omega) (by omega) h3; omega)
      (fun A B hB ih h1 h2 h3 => by rw [show A + (B + 2) = A + B + 2 by omega, per P l 1 (by omega), per P l 1 hB]; have := ih h1 h2 (by omega); omega)
  · have := tT l s Q h4; have := t4 l x b s j h1 h2 h3; omega
  · exact down2 (fun b hb j hj => b5 x b hb j hj)
      (fun b j hb ih h1 => by rw [show b + 2 + j = b + j + 2 by omega, per P true 0 hb, per P true x (by omega)]; have := ih (by omega); omega)
      (fun b j hj ih h1 => by rw [show b + (j + 2) = b + j + 2 by omega, per P true x (by omega)]; have := ih h1; omega)
  · have := tT l s Q h2; have := t6 l x K s j h1; omega
  · exact down2 (fun b hb j hj => b7 x b hb j hj)
      (fun b j hb ih h1 => by rw [show b + 2 + 3 + j = b + 3 + j + 2 by omega, per P true 1 hb, per P true x (by omega)]; have := ih (by omega); omega)
      (fun b j hj ih h1 => by rw [show b + 3 + (j + 2) = b + 3 + j + 2 by omega, per P true x (by omega)]; have := ih h1; omega)
  · have := tT l s Q h3; have := tU z b h1 h2; have := t8 l x b s j h2; omega
  · exact down2 (fun b hb j hj => b9 x z b hb j hj)
      (fun b j hb ih h1 h2 => by rw [show b + 2 + 1 + j = b + 1 + j + 2 by omega, per P true z hb, per P true x (by omega)]; have := ih h1 (by omega); omega)
      (fun b j hj ih h1 h2 => by rw [show b + 1 + (j + 2) = b + 1 + j + 2 by omega, per P true x (by omega)]; have := ih h1 h2; omega)

def tA (l : Bool) : List ℕ := if l then [0, 683025, 1299202, 1915379, 2531556, 3147733, 3763910, 4380087] else [0, 689142, 1292584, 1912802, 2532702, 3145254, 3765056, 4377608]
def tB (l : Bool) : List ℕ := if l then [0, 169493, 322162, 474831, 627500, 780169, 932838, 1085507] else [0, 171390, 320902, 474546, 628158, 779872, 933496, 1085210]
def tC (l : Bool) : List ℕ := if l then [0, 131705, 250586, 369467, 488348, 607229, 726110, 844991] else [0, 134102, 250860, 370576, 490178, 608338, 727940, 846100]
def uA : List ℕ := [0, 1994490, 2743926, 3382500, 4004422, 4614952, 5236734, 5847306]
def uB : List ℕ := [0, 496662, 682594, 840946, 995094, 1146272, 1300354, 1451610]
def uC : List ℕ := [0, 387770, 532612, 656018, 775912, 893780, 1013640, 1131542]

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 1000000

theorem loopA : Loop wA 1232354 75548 := loop_of (T := tA) (U := uA) (by decide +kernel)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem loopB : Loop wB 305338 19450 := loop_of (T := tB) (U := uB) (by decide +kernel)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
theorem loopC : Loop wC 237762 15802 := loop_of (T := tC) (U := uC) (by decide +kernel)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end KagomeFront.Cost
