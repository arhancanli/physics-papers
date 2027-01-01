/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WindowAll

/-! # Lemma 6.1 (iii): an edge without a dead end is allowed, whatever else is cut

`allowed_free`: no window of an edge with two ends outside `Pic.dead 3 j` meets the lost cell, on the whole lattice.  Near the lost edge already the patches of the edge do not meet the window of the lost cell
(a finite list, checked by the kernel); far away the patches are apart.  Then (iv'') and (iv''') for a present ray of at least three edges, without the older line. -/

namespace KagomeFront.Win

open Pic (force force_eq)

def wide : List (ℤ × ℤ) := (List.range 13).flatMap fun a : ℕ => (List.range 13).map fun b : ℕ => ((a : ℤ) - 6, (b : ℤ) - 6)

/-- the whole patch of the step `t` has nothing in common with the window `(A, B)` -/
noncomputable def quick (gU gD d A B e0 e1 e2 : ℕ) (X : ℤ × ℤ) (t : ℕ) : Bool :=
  decide (Box 50 (org X d t)) && force (off (org X d t)) fun o => force (gU <<< o) fun pU => force (gD <<< o) fun pD => apart pU pD 0 0 0 A B e0 e1 e2

/-- all edges near the lost edge, in the direction `d`, that have no dead end -/
noncomputable def freeOK (j d : ℕ) : Bool :=
  force (patchMask 0 true) fun u0 => force (patchMask 0 false) fun d0 => force (patchMask d true) fun gU => force (patchMask d false) fun gD =>
  fill (stepMask [] 0) (stepMask [] 1) (stepMask [] 2) u0 d0 (0, 0) 0 j fun A B e0 e1 e2 => force A fun A => force B fun B => force e0 fun e0 => force e1 fun e1 => force e2 fun e2 =>
    wide.all fun X => Pic.dead 3 j X || Pic.dead 3 j (go X d 1) || (quick gU gD d A B e0 e1 e2 X 0 && quick gU gD d A B e0 e1 e2 X 1 && quick gU gD d A B e0 e1 e2 X 2)

set_option maxRecDepth 100000 in
theorem free0 : (List.range 6).all (freeOK 0) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem free1 : (List.range 6).all (freeOK 1) = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem free2 : (List.range 6).all (freeOK 2) = true := by decide +kernel

theorem win_patch {M : List Step} {X : ℤ × ℤ} {d t : ℕ} {T : Tri} (w : Win M X d t T) : InPatch X d t T := by
  cases w with
  | seed => assumption
  | pass => assumption

theorem knows_patch {M : List Step} {X : ℤ × ℤ} {d t : ℕ} (hd : d < 6) (hc : Box 50 (org X d t)) :
    Knows M X d t (patchMask d true <<< off (org X d t)) (patchMask d false <<< off (org X d t)) 0 0 0 :=
  ⟨fun _ w => patch_bit hd hc (win_patch w), fun s _ _ h => by rw [pick_zero rfl rfl rfl, Nat.zero_testBit] at h; exact absurd h (by decide)⟩

theorem free_near {j d : ℕ} (hd : d < 6) (k : freeOK j d = true) {X : ℤ × ℤ} (hX : X ∈ wide) (a1 : Pic.dead 3 j X = false) (a2 : Pic.dead 3 j (go X d 1) = false) : Allowed [] j X d := by
  unfold freeOK at k
  simp only [force_eq] at k
  obtain ⟨A, B, e0, e1, e2, h, K⟩ := fill_sound (M := []) (fun s hs => absurd hs List.not_mem_nil) (show 0 < 6 by omega) k
  have h := List.all_eq_true.1 h X hX
  simp only [a1, a2, Bool.false_or, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have fin : ∀ t, quick (patchMask d true) (patchMask d false) d A B e0 e1 e2 X t = true → ¬ Clash [] X d t j := fun t h => by
    unfold quick at h
    simp only [force_eq] at h
    rw [Bool.and_eq_true, decide_eq_true_iff] at h
    exact apart_sound (knows_patch hd h.1) K h.2
  intro t ht
  interval_cases t
  · exact fin 0 h0
  · exact fin 1 h1
  · exact fin 2 h2

theorem side_near {T : Tri} {s : Step} (h : s ∈ sides T) : -1 ≤ s.1.1 - T.1.1 ∧ s.1.1 - T.1.1 ≤ 1 ∧ -1 ≤ s.1.2 - T.1.2 ∧ s.1.2 - T.1.2 ≤ 1 := by
  obtain ⟨p, b⟩ := T
  cases b <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> dsimp only <;> omega

theorem org_near {X : ℤ × ℤ} {d t : ℕ} (hd : d < 6) (ht : t < 3) : 3 * X.1 - 2 ≤ (org X d t).1 ∧ (org X d t).1 ≤ 3 * X.1 + 2 ∧ 3 * X.2 - 2 ≤ (org X d t).2 ∧ (org X d t).2 ≤ 3 * X.2 + 2 := by
  interval_cases d <;> simp only [org, go, U] <;> omega

theorem free_far {M : List Step} {j d : ℕ} {X : ℤ × ℤ} (hj : j < 3) (hd : d < 6) (hX : ¬ (-6 ≤ X.1 ∧ X.1 ≤ 6 ∧ -6 ≤ X.2 ∧ X.2 ≤ 6)) : Allowed M j X d := by
  intro t ht c
  have near : ∀ {T T' : Tri}, Win M X d t T → Win M (0, 0) 0 j T' → (-2 ≤ T.1.1 - T'.1.1 ∧ T.1.1 - T'.1.1 ≤ 2 ∧ -2 ≤ T.1.2 - T'.1.2 ∧ T.1.2 - T'.1.2 ≤ 2) → False := by
    intro T T' w w' n
    have b := patch_box d hd _ (win_patch w)
    have b' := patch_box 0 (by omega) _ (win_patch w')
    have o := org_near (X := X) hd ht
    have o' := org_near (X := (0, 0)) (show 0 < 6 by omega) hj
    unfold Box at b b'
    dsimp only at b b' o'
    omega
  rcases c with ⟨T, h1, h2⟩ | ⟨T, T', s, h1, h2, h3, h4, -, -⟩
  · exact near h1 h2 (by omega)
  · have a := side_near h3
    have b := side_near h4
    exact near h1 h2 (by omega)

/-- **Lemma 6.1 (iii)**: an edge without a dead end is allowed -/
theorem allowed_free {M : List Step} {j d : ℕ} {X : ℤ × ℤ} (hj : j < 3) (hd : d < 6) (a1 : Pic.dead 3 j X = false) (a2 : Pic.dead 3 j (go X d 1) = false) : Allowed M j X d := by
  by_cases hX : -6 ≤ X.1 ∧ X.1 ≤ 6 ∧ -6 ≤ X.2 ∧ X.2 ≤ 6
  · have e1 : (X.1 + 6).toNat < 13 := by omega
    have e2 : (X.2 + 6).toNat < 13 := by omega
    have mem : X ∈ wide := List.mem_flatMap.2 ⟨(X.1 + 6).toNat, List.mem_range.2 e1, List.mem_map.2 ⟨(X.2 + 6).toNat, List.mem_range.2 e2, Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩⟩
    have key : freeOK j d = true := by
      interval_cases j
      · exact List.all_eq_true.1 free0 d (List.mem_range.2 hd)
      · exact List.all_eq_true.1 free1 d (List.mem_range.2 hd)
      · exact List.all_eq_true.1 free2 d (List.mem_range.2 hd)
    exact Allowed.mono (fun s hs => absurd hs List.not_mem_nil) (free_near hd key mem a1 a2)
  · exact free_far hj hd hX

/-- `(iv'')` with three edges of the present ray, without the older line -/
theorem allowed_roof3 {j d : ℕ} {X : ℤ × ℤ} {M : List Step} (hj : j < 3) (hd : d < 6) (hM : ∀ s ∈ cuts 3 [] (roof 2 1), s ∈ M) (dd : Pic.dead 3 j X = true ∨ Pic.dead 3 j (go X d 1) = true)
    (h1 : 2 ≤ X.2) (h2 : 2 ≤ (go X d 1).2) : Allowed M j X d := by
  have key := roof3
  unfold roofOK at key
  have k3 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 key _ (List.mem_singleton.2 rfl)) j (List.mem_range.2 hj)) d (List.mem_range.2 hd)
  exact Allowed.mono hM (listOK_sound hd k3 X (cand_mem hj hd dd (decide_eq_true h1) (decide_eq_true h2)))

/-- `(iv''')` with three edges of the present ray, without the older line -/
theorem allowed_fence3 {j d : ℕ} {X : ℤ × ℤ} {M : List Step} (hj : j < 3) (hd : d < 6) (hM : ∀ s ∈ cuts 3 [] fence, s ∈ M) (dd : Pic.dead 3 j X = true ∨ Pic.dead 3 j (go X d 1) = true)
    (h1 : 3 ≤ X.1 + X.2) (h2 : 3 ≤ (go X d 1).1 + (go X d 1).2) : Allowed M j X d := by
  have key := fence3
  unfold fenceOK at key
  have k3 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 key _ (List.mem_singleton.2 rfl)) j (List.mem_range.2 hj)) d (List.mem_range.2 hd)
  exact Allowed.mono hM (listOK_sound hd k3 X (cand_mem hj hd dd (decide_eq_true h1) (decide_eq_true h2)))

end KagomeFront.Win

#print axioms KagomeFront.Win.allowed_free
