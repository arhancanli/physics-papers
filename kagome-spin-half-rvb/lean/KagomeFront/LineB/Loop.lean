/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LineB.Costs
import KagomeFront.LegalCost

/-! # Lemma 7.4 with an allowance that depends on the first ray

`price`: cost of the first run of the plan of a picture with its allowance.  `LoopP`: every last plan that the replacements of Lemma 7.3 can produce costs at most the price of the plan of the picture.
The proof is that of `LegalCost` with a price `p` in place of `cost + E`. -/

namespace KagomeFront.Cost

variable {w : List ℕ} {h : ℕ} {p : Bool → Fin 6 → ℕ → ℕ}

/-- **The inequalities behind the form of the last plan.** -/
structure LoopP (w : List ℕ) (p : Bool → Fin 6 → ℕ → ℕ) : Prop where
  /-- the price of a run is at least its cost -/
  own : ∀ (l : Bool) (x : Fin 6) (L : ℕ), X w l x L ≤ p l x L
  /-- two rays in one -/
  merge : ∀ (l : Bool) (x : Fin 6) (A B : ℕ), 1 ≤ A → (x.val = 1 → 2 ≤ A) → 2 ≤ B → p l 1 (A + B) ≤ p false x A + X w l 1 B
  g1 : ∀ (l : Bool) (x : Fin 6) (b s j Q : ℕ), 1 ≤ b → (x.val = 1 ∨ 1 ≤ s + j) → (x.val = 1 → 2 ≤ b + s + j) → 2 ≤ Q → X w false 0 b + X w l 1 (Q + s) ≤ p false x (b + s + j) + X w l 1 Q
  g1l : ∀ (x : Fin 6) (b j : ℕ), 1 ≤ b → X w true 0 b ≤ p true x (b + j)
  g2 : ∀ (l : Bool) (x : Fin 6) (K s j Q : ℕ), 2 ≤ K → 2 ≤ Q → X w false 0 1 + X w false 1 K + X w l 1 (Q + s) ≤ p false x (K + s + 3 + j) + X w l 1 Q
  g2l : ∀ (x : Fin 6) (K j : ℕ), 2 ≤ K → X w false 0 1 + X w true 1 K ≤ p true x (K + 3 + j)
  g3 : ∀ (l : Bool) (x z : Fin 6) (b s j Q : ℕ), 2 ≤ z.val → 1 ≤ b → 2 ≤ Q → X w false z b + X w l 1 (Q + s) ≤ p false x (b + s + 1 + j) + X w l 1 Q
  g3l : ∀ (x z : Fin 6) (b j : ℕ), 2 ≤ z.val → 1 ≤ b → X w true z b ≤ p true x (b + 1 + j)

/-- the finite lists -/
abbrev LoopPBox (w : List ℕ) (p : Bool → Fin 6 → ℕ → ℕ) (T : Bool → List ℕ) (U : List ℕ) : Prop :=
  (∀ (l : Bool), ∀ s < 8, ∀ Q < 8, 2 ≤ Q → X w l 1 (Q + s) ≤ X w l 1 Q + (T l).getD s 0) ∧
  (∀ (z : Fin 6), ∀ b < 8, 2 ≤ z.val → 1 ≤ b → X w false z b ≤ U.getD b 0) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ A < 8, ∀ B < 8, 1 ≤ A → (x.val = 1 → 2 ≤ A) → 2 ≤ B → p l 1 (A + B) ≤ p false x A + X w l 1 B) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ b < 8, ∀ s < 8, ∀ j < 8, 1 ≤ b → (x.val = 1 ∨ 1 ≤ s + j) → (x.val = 1 → 2 ≤ b + s + j) → X w false 0 b + (T l).getD s 0 ≤ p false x (b + s + j)) ∧
  (∀ (x : Fin 6), ∀ b < 8, ∀ j < 8, 1 ≤ b → X w true 0 b ≤ p true x (b + j)) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ K < 8, ∀ s < 8, ∀ j < 8, 2 ≤ K → X w false 0 1 + X w false 1 K + (T l).getD s 0 ≤ p false x (K + s + 3 + j)) ∧
  (∀ (x : Fin 6), ∀ K < 8, ∀ j < 8, 2 ≤ K → X w false 0 1 + X w true 1 K ≤ p true x (K + 3 + j)) ∧
  (∀ (l : Bool) (x : Fin 6), ∀ b < 8, ∀ s < 8, ∀ j < 8, 1 ≤ b → U.getD b 0 + (T l).getD s 0 ≤ p false x (b + s + 1 + j)) ∧
  (∀ (x z : Fin 6), ∀ b < 8, ∀ j < 8, 2 ≤ z.val → 1 ≤ b → X w true z b ≤ p true x (b + 1 + j))

theorem loopP_of {T : Bool → List ℕ} {U : List ℕ} (P : Period w h) (own : ∀ l x L, X w l x L ≤ p l x L) (pp : ∀ (l : Bool) (x : Fin 6) {L : ℕ}, 6 ≤ L → p l x (L + 2) = p l x L + h) (B : LoopPBox w p T U) : LoopP w p := by
  obtain ⟨bT, bU, b3, b4, b5, b6, b7, b8, b9⟩ := B
  have tT : ∀ (l : Bool) (s Q : ℕ), 2 ≤ Q → X w l 1 (Q + s) ≤ X w l 1 Q + ext h (T l) s := fun l =>
    down2 (fun s hs Q hQ h2 => by rw [ext_small _ _ hs]; exact bT l s hs Q hQ h2)
      (fun s Q hs ih h2 => by rw [show Q + (s + 2) = Q + s + 2 by omega, per P l 1 (by omega), ext_per _ _ hs]; have := ih h2; omega)
      (fun s Q hQ ih h2 => by rw [show Q + 2 + s = Q + s + 2 by omega, per P l 1 (by omega), per P l 1 hQ]; have := ih (by omega); omega)
  have tU : ∀ (z : Fin 6) (b : ℕ), 2 ≤ z.val → 1 ≤ b → X w false z b ≤ ext h U b := fun z =>
    down (P := fun b => 2 ≤ z.val → 1 ≤ b → X w false z b ≤ ext h U b) (fun b hb h1 h2 => by rw [ext_small _ _ hb]; exact bU z b hb h1 h2)
      (fun b hb ih h1 h2 => by rw [per P false z hb, ext_per _ _ hb]; have := ih h1 (by omega); omega)
  have t4 : ∀ (l : Bool) (x : Fin 6) (b s j : ℕ), 1 ≤ b → (x.val = 1 ∨ 1 ≤ s + j) → (x.val = 1 → 2 ≤ b + s + j) → X w false 0 b + ext h (T l) s ≤ p false x (b + s + j) := fun l x =>
    down3 (fun b hb s hs j hj h1 h2 h3 => by rw [ext_small _ _ hs]; exact b4 l x b hb s hs j hj h1 h2 h3)
      (fun b s j hb ih h1 h2 h3 => by rw [show b + 2 + s + j = b + s + j + 2 by omega, per P false 0 hb, pp false x (by omega)]; have := ih (by omega) h2 (by omega); omega)
      (fun b s j hb ih h1 h2 h3 => by rw [show b + (s + 2) + j = b + s + j + 2 by omega, ext_per _ _ hb, pp false x (by omega)]; have := ih h1 (by omega) (by omega); omega)
      (fun b s j hb ih h1 h2 h3 => by rw [show b + s + (j + 2) = b + s + j + 2 by omega, pp false x (by omega)]; have := ih h1 (by omega) (by omega); omega)
  have t6 : ∀ (l : Bool) (x : Fin 6) (K s j : ℕ), 2 ≤ K → X w false 0 1 + X w false 1 K + ext h (T l) s ≤ p false x (K + s + 3 + j) := fun l x =>
    down3 (fun b hb s hs j hj h1 => by rw [ext_small _ _ hs]; exact b6 l x b hb s hs j hj h1)
      (fun b s j hb ih h1 => by rw [show b + 2 + s + 3 + j = b + s + 3 + j + 2 by omega, per P false 1 hb, pp false x (by omega)]; have := ih (by omega); omega)
      (fun b s j hb ih h1 => by rw [show b + (s + 2) + 3 + j = b + s + 3 + j + 2 by omega, ext_per _ _ hb, pp false x (by omega)]; have := ih h1; omega)
      (fun b s j hb ih h1 => by rw [show b + s + 3 + (j + 2) = b + s + 3 + j + 2 by omega, pp false x (by omega)]; have := ih h1; omega)
  have t8 : ∀ (l : Bool) (x : Fin 6) (b s j : ℕ), 1 ≤ b → ext h U b + ext h (T l) s ≤ p false x (b + s + 1 + j) := fun l x =>
    down3 (fun b hb s hs j hj h1 => by rw [ext_small _ _ hs, ext_small _ _ hb]; exact b8 l x b hb s hs j hj h1)
      (fun b s j hb ih h1 => by rw [show b + 2 + s + 1 + j = b + s + 1 + j + 2 by omega, ext_per _ _ hb, pp false x (by omega)]; have := ih (by omega); omega)
      (fun b s j hb ih h1 => by rw [show b + (s + 2) + 1 + j = b + s + 1 + j + 2 by omega, ext_per _ _ hb, pp false x (by omega)]; have := ih h1; omega)
      (fun b s j hb ih h1 => by rw [show b + s + 1 + (j + 2) = b + s + 1 + j + 2 by omega, pp false x (by omega)]; have := ih h1; omega)
  refine ⟨own, fun l x => ?_, fun l x b s j Q h1 h2 h3 h4 => ?_, fun x => ?_, fun l x K s j Q h1 h2 => ?_, fun x => ?_, fun l x z b s j Q h1 h2 h3 => ?_, fun x z => ?_⟩
  · exact down2 (fun A hA B hB => b3 l x A hA B hB)
      (fun A B hA ih h1 h2 h3 => by rw [show A + 2 + B = A + B + 2 by omega, pp l 1 (by omega), pp false x hA]; have := ih (by omega) (by omega) h3; omega)
      (fun A B hB ih h1 h2 h3 => by rw [show A + (B + 2) = A + B + 2 by omega, pp l 1 (by omega), per P l 1 hB]; have := ih h1 h2 (by omega); omega)
  · have := tT l s Q h4; have := t4 l x b s j h1 h2 h3; omega
  · exact down2 (fun b hb j hj => b5 x b hb j hj)
      (fun b j hb ih h1 => by rw [show b + 2 + j = b + j + 2 by omega, per P true 0 hb, pp true x (by omega)]; have := ih (by omega); omega)
      (fun b j hj ih h1 => by rw [show b + (j + 2) = b + j + 2 by omega, pp true x (by omega)]; have := ih h1; omega)
  · have := tT l s Q h2; have := t6 l x K s j h1; omega
  · exact down2 (fun b hb j hj => b7 x b hb j hj)
      (fun b j hb ih h1 => by rw [show b + 2 + 3 + j = b + 3 + j + 2 by omega, per P true 1 hb, pp true x (by omega)]; have := ih (by omega); omega)
      (fun b j hj ih h1 => by rw [show b + 3 + (j + 2) = b + 3 + j + 2 by omega, pp true x (by omega)]; have := ih h1; omega)
  · have := tT l s Q h3; have := tU z b h1 h2; have := t8 l x b s j h2; omega
  · exact down2 (fun b hb j hj => b9 x z b hb j hj)
      (fun b j hb ih h1 h2 => by rw [show b + 2 + 1 + j = b + 1 + j + 2 by omega, per P true z hb, pp true x (by omega)]; have := ih h1 (by omega); omega)
      (fun b j hj ih h1 h2 => by rw [show b + 1 + (j + 2) = b + 1 + j + 2 by omega, pp true x (by omega)]; have := ih h1 h2; omega)

end KagomeFront.Cost

namespace KagomeFront.Pic.Gen

open Cost

/-- price of a first run of type `x`: its cost, the allowance of its start and length, the constant allowance -/
def price (ℓ : Line) (l : Bool) (x : Fin 6) (L : ℕ) : ℕ := X ℓ.w l x L + ℓ.al (if 2 ≤ x.val then 1 else 0) l L + ℓ.allow

theorem price_own (ℓ : Line) (l : Bool) (x : Fin 6) (L : ℕ) : X ℓ.w l x L ≤ price ℓ l x L := by unfold price; omega

theorem price_per {ℓ : Line} (P : Period ℓ.w ℓ.h) (l : Bool) (x : Fin 6) {L : ℕ} (hL : 6 ≤ L) : price ℓ l x (L + 2) = price ℓ l x L + ℓ.h := by
  unfold price; rw [per P l x hL, ℓ.al_per _ _ hL]; omega

set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 1000000

/-- **Lemma 7.4 for line A with the allowance table `e`** -/
theorem loop_lineA : LoopP lineA.w (price lineA) := loopP_of (h := lineA.h) (T := tA) (U := uA) (by decide +kernel) (price_own _) (fun l x _ hL => price_per (by decide +kernel) l x hL)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Lemma 7.4 for line B with the allowance table `e`** -/
theorem loop_lineB : LoopP lineB.w (price lineB) := loopP_of (h := lineB.h) (T := tB) (U := uB) (by decide +kernel) (price_own _) (fun l x _ hL => price_per (by decide +kernel) l x hL)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **Lemma 7.4 for line C with the allowance table `e`** -/
theorem loop_lineC : LoopP lineC.w (price lineC) := loopP_of (h := lineC.h) (T := tC) (U := uC) (by decide +kernel) (price_own _) (fun l x _ hL => price_per (by decide +kernel) l x hL)
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end KagomeFront.Pic.Gen
