/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Window

/-! # The check of the windows is sound: `listOK_sound` -/

namespace KagomeFront.Win

open Pic (force force_eq)

theorem patch_box : ∀ d < 6, ∀ T ∈ patch d, Box 7 T.1 := by decide +kernel

theorem patch_bit {X : ℤ × ℤ} {d t : ℕ} (hd : d < 6) (hc : Box 50 (org X d t)) : ∀ {T : Tri}, InPatch X d t T →
    Box 60 T.1 ∧ (cond T.2 (patchMask d true <<< off (org X d t)) (patchMask d false <<< off (org X d t))).testBit (code T.1) = true := by
  rintro ⟨p, o⟩ h
  have b := patch_box d hd _ h
  unfold InPatch at h
  generalize org X d t = c at hc h b ⊢
  dsimp only at b h ⊢
  have e : code p = (128 * (p.1 - c.1 + 8) + (p.2 - c.2 + 8)).toNat + off c := by
    unfold Box at hc b; dsimp only at b; unfold code off; omega
  refine ⟨by unfold Box at hc b ⊢; dsimp only at b; omega, ?_⟩
  have key : ∀ o' : Bool, o = o' → (patchMask d o' <<< off c).testBit (code p) = true := by
    rintro o' rfl
    rw [e, Nat.testBit_shiftLeft, Nat.add_sub_cancel, decide_eq_true (Nat.le_add_left _ _), Bool.true_and]
    exact (bts_bit _ _).2 (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨h, beq_self_eq_true _⟩, rfl⟩)
  cases o
  · exact key false rfl
  · exact key true rfl

theorem step_of_bit {l : List Step} {s : Step} (hl : ∀ x ∈ l, Box 63 x.1) (hs : Box 63 s.1) (h : (stepMask l s.2).testBit (code s.1) = true) : s ∈ l := by
  obtain ⟨x, hx, e⟩ := List.mem_map.1 ((bts_bit _ _).1 h)
  obtain ⟨h1, h2⟩ := List.mem_filter.1 hx
  have e1 := code_inj (hl x h1) hs e
  have e2 : x.2 = s.2 := by simpa using h2
  rwa [← Prod.ext e1 e2]

theorem bit_of_step {l : List Step} {s : Step} (h : s ∈ l) : (stepMask l s.2).testBit (code s.1) = true :=
  (bts_bit _ _).2 (List.mem_map.2 ⟨s, List.mem_filter.2 ⟨h, beq_self_eq_true _⟩, rfl⟩)

theorem pick_app (f : ℕ → ℕ → ℕ) (a b c a' b' c' k : ℕ) : pick (f a a') (f b b') (f c c') k = f (pick a b c k) (pick a' b' c' k) := by unfold pick; split <;> rfl
theorem pick_fun (f : ℕ → ℕ) {k : ℕ} (h : k < 3) : pick (f 0) (f 1) (f 2) k = f k := by interval_cases k <;> rfl
theorem pick_zero {a b c : ℕ} (h0 : a = 0) (h1 : b = 0) (h2 : c = 0) (k : ℕ) : pick a b c k = 0 := by unfold pick; split <;> assumption

theorem no_bit {a b i : ℕ} (h : a &&& b = 0) (h1 : a.testBit i = true) (h2 : b.testBit i = true) : False := by
  have := congrArg (fun x => x.testBit i) h
  simp only [Nat.testBit_and, h1, h2, Nat.zero_testBit, Bool.and_true] at this
  exact absurd this (by decide)

theorem absorb {A B pU pD x y : ℕ} (e1 : A ||| (pU &&& x) = A) (e2 : B ||| (pD &&& y) = B) {i : ℕ} : ∀ {o : Bool}, (cond o pU pD).testBit i = true → (cond o x y).testBit i = true → (cond o A B).testBit i = true
  | true, h1, h2 => by
    have h1 : pU.testBit i = true := h1
    have h2 : x.testBit i = true := h2
    change A.testBit i = true
    rw [← e1, Nat.testBit_or, Nat.testBit_and, h1, h2]; simp
  | false, h1, h2 => by
    have h1 : pD.testBit i = true := h1
    have h2 : y.testBit i = true := h2
    change B.testBit i = true
    rw [← e2, Nat.testBit_or, Nat.testBit_and, h1, h2]; simp

/-- what the computation knows about a window: `(A, B)` contains it, and `(c0, c1, c2)` contains only cut steps -/
def Knows (M : List Step) (X : ℤ × ℤ) (d t A B c0 c1 c2 : ℕ) : Prop :=
  (∀ T, Win M X d t T → Box 60 T.1 ∧ (cond T.2 A B).testBit (code T.1) = true) ∧ ∀ s : Step, Box 63 s.1 → s.2 < 3 → (pick c0 c1 c2 s.2).testBit (code s.1) = true → Cut M X d t s

theorem closed_sound {M : List Step} {X : ℤ × ℤ} {d t c0 c1 c2 A B : ℕ} (hd : d < 6) (hc : Box 50 (org X d t)) (cut : ∀ s : Step, Box 63 s.1 → s.2 < 3 → (pick c0 c1 c2 s.2).testBit (code s.1) = true → Cut M X d t s)
    (hw : (stp (org X d t) d).2 < 3)
    (h : closed (patchMask d true <<< off (org X d t)) (patchMask d false <<< off (org X d t)) c0 c1 c2 (stepMask [stp (org X d t) d] 0) (stepMask [stp (org X d t) d] 1) (stepMask [stp (org X d t) d] 2) A B = true) :
    Knows M X d t A B c0 c1 c2 := by
  unfold closed at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have h3 := Nat.eq_of_beq_eq_true h3
  have h4 := Nat.eq_of_beq_eq_true h4
  refine ⟨fun T w => ?_, cut⟩
  induction w with
  | seed T hp hs =>
    obtain ⟨b1, b2⟩ := patch_bit hd hc hp
    refine ⟨b1, absorb h1 h2 b2 (tri_bit hs b1 ?_)⟩
    rw [pick_fun (stepMask [stp (org X d t) d]) hw]
    exact bit_of_step (List.mem_singleton.2 rfl)
  | pass T T' s _ hs nc hs' hp ih =>
    obtain ⟨b1, b2⟩ := patch_bit hd hc hp
    obtain ⟨s1, s2⟩ := side_box hs ih.1
    refine ⟨b1, absorb h3 h4 b2 (tri_bit hs' b1 ?_)⟩
    rw [pick_app dif, dif_bit, side_bit hs ih.1 ih.2, Bool.true_and]
    cases hq : (pick c0 c1 c2 s.2).testBit (code s.1) with
    | false => rfl
    | true => exact absurd (cut s s1 s2 hq) nc

theorem fill_sound {M : List Step} (hM : ∀ s ∈ M, Box 63 s.1) {X : ℤ × ℤ} {d t : ℕ} {k : ℕ → ℕ → ℕ → ℕ → ℕ → Bool} (hd : d < 6)
    (h : fill (stepMask M 0) (stepMask M 1) (stepMask M 2) (patchMask d true) (patchMask d false) X d t k = true) : ∃ A B c0 c1 c2, k A B c0 c1 c2 = true ∧ Knows M X d t A B c0 c1 c2 := by
  have hw : (stp (org X d t) d).2 < 3 := by unfold stp; split_ifs <;> dsimp only <;> omega
  unfold fill at h
  simp only [force_eq] at h
  rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨hc, hf⟩, ⟨⟨z0, z1⟩, z2⟩, h⟩ := h
  obtain ⟨A, B, h⟩ := it16_some h
  rw [Bool.and_eq_true] at h
  have z := pick_zero (Nat.eq_of_beq_eq_true z0) (Nat.eq_of_beq_eq_true z1) (Nat.eq_of_beq_eq_true z2)
  refine ⟨A, B, _, _, _, h.2, closed_sound hd hc (fun s s1 s2 hs => ?_) hw h.1⟩
  constructor
  · rw [pick_app (fun x y => x ||| y), Nat.testBit_or, Bool.or_eq_true, pick_fun (stepMask M) s2, pick_fun (stepMask ((fine X d).take t)) s2] at hs
    rcases hs with hs | hs
    · exact Or.inl (step_of_bit hM s1 hs)
    · right
      exact step_of_bit (fun x hx => hf x (List.mem_of_mem_take hx)) s1 hs
  · rintro rfl
    have y := z (stp (org X d t) d).2
    rw [pick_app (fun x y => x &&& y)] at y
    refine no_bit y hs ?_
    rw [pick_fun (stepMask [stp (org X d t) d]) hw]
    exact bit_of_step (List.mem_singleton.2 rfl)

theorem apart_sound {M : List Step} {X : ℤ × ℤ} {d t j A B c0 c1 c2 A' B' e0 e1 e2 : ℕ} (K : Knows M X d t A B c0 c1 c2) (K' : Knows M (0, 0) 0 j A' B' e0 e1 e2) (h : apart A B c0 c1 c2 A' B' e0 e1 e2 = true) :
    ¬ Clash M X d t j := by
  unfold apart at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  have h1 := Nat.eq_of_beq_eq_true h1
  have h2 := Nat.eq_of_beq_eq_true h2
  have z := pick_zero (Nat.eq_of_beq_eq_true h3) (Nat.eq_of_beq_eq_true h4) (Nat.eq_of_beq_eq_true h5)
  rintro (⟨⟨p, o⟩, w, w'⟩ | ⟨T, T', s, w, w', hs, hs', nc, nc'⟩)
  · have a := (K.1 _ w).2
    have b := (K'.1 _ w').2
    cases o
    · exact no_bit h2 a b
    · exact no_bit h1 a b
  · obtain ⟨b1, a⟩ := K.1 _ w
    obtain ⟨b2, b⟩ := K'.1 _ w'
    obtain ⟨s1, s2⟩ := side_box hs b1
    have f1 : (pick c0 c1 c2 s.2).testBit (code s.1) = false := by
      cases hq : (pick c0 c1 c2 s.2).testBit (code s.1) with
      | false => rfl
      | true => exact absurd (K.2 s s1 s2 hq) nc
    have f2 : (pick e0 e1 e2 s.2).testBit (code s.1) = false := by
      cases hq : (pick e0 e1 e2 s.2).testBit (code s.1) with
      | false => rfl
      | true => exact absurd (K'.2 s s1 s2 hq) nc'
    have y := congrArg (fun x => x.testBit (code s.1)) (z s.2)
    rw [pick_app dif, dif_bit, pick_app (fun x y => x &&& y), pick_app (fun x y => x ||| y), Nat.testBit_and, Nat.testBit_or, side_bit hs b1 a, side_bit hs' b2 b, f1, f2, Nat.zero_testBit] at y
    exact absurd y (by decide)

/-- **The check is sound.** -/
theorem listOK_sound {M : List Step} {j d : ℕ} {Xs : List (ℤ × ℤ)} (hd : d < 6) (h : listOK M j d Xs = true) : ∀ X ∈ Xs, Allowed M j X d := by
  intro X hX
  unfold listOK at h
  simp only [force_eq] at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hM, h⟩ := h
  have hM : ∀ s ∈ M, Box 63 s.1 := fun s hs => of_decide_eq_true (hM s hs)
  obtain ⟨A, B, e0, e1, e2, h, K⟩ := fill_sound hM (by omega) h
  have h := List.all_eq_true.1 h X hX
  unfold edgeOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  intro t ht
  have fin : ∀ t, fill (stepMask M 0) (stepMask M 1) (stepMask M 2) (patchMask d true) (patchMask d false) X d t (fun A' B' c0 c1 c2 => apart A' B' c0 c1 c2 A B e0 e1 e2) = true → ¬ Clash M X d t j := fun t h => by
    obtain ⟨_, _, _, _, _, a, K'⟩ := fill_sound hM hd h
    exact apart_sound K' K a
  interval_cases t
  · exact fin 0 h0
  · exact fin 1 h1
  · exact fin 2 h2

end KagomeFront.Win
