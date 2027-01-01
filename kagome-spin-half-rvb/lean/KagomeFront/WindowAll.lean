/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WindowRoof

/-! # The three additions to Lemma 6.1, for every length `m` of the present ray

`e`: direction of the older line at `(-m, 0)`, `1` or `5`; `j`: the lost step.  `M` may contain more cut steps.  An edge is tested if one of its ends is dead; then it is allowed if both ends lie in the region. -/

namespace KagomeFront.Win

theorem dead_in {j : ℕ} (hj : j < 3) {q : ℤ × ℤ} (h : Pic.dead 3 j q = true) : -3 < q.1 ∧ q.1 < 4 ∧ -3 < q.1 + q.2 ∧ q.1 + q.2 < 4 ∧ -3 < q.2 ∧ q.2 < 3 := by
  interval_cases j <;> simp [Pic.dead] at h <;> omega

theorem mem_grid {q : ℤ × ℤ} (h1 : -4 ≤ q.1) (h2 : q.1 ≤ 5) (h3 : -4 ≤ q.2) (h4 : q.2 ≤ 5) : q ∈ grid := by
  have e1 : (q.1 + 4).toNat < 10 := by omega
  have e2 : (q.2 + 4).toNat < 10 := by omega
  unfold grid
  refine List.mem_flatMap.2 ⟨(q.1 + 4).toNat, List.mem_range.2 e1, List.mem_map.2 ⟨(q.2 + 4).toNat, List.mem_range.2 e2, ?_⟩⟩
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

theorem go_near {X : ℤ × ℤ} {d : ℕ} (hd : d < 6) : X.1 - 1 ≤ (go X d 1).1 ∧ (go X d 1).1 ≤ X.1 + 1 ∧ X.2 - 1 ≤ (go X d 1).2 ∧ (go X d 1).2 ≤ X.2 + 1 := by
  interval_cases d <;> simp only [go, U] <;> omega

theorem cand_mem {j d : ℕ} (hj : j < 3) (hd : d < 6) {reg : ℤ × ℤ → Bool} {X : ℤ × ℤ} (dd : Pic.dead 3 j X = true ∨ Pic.dead 3 j (go X d 1) = true) (h1 : reg X = true) (h2 : reg (go X d 1) = true) : X ∈ cand j d reg := by
  refine List.mem_filter.2 ⟨?_, by rw [h1, h2, Bool.and_true, Bool.and_true, Bool.or_eq_true]; exact dd⟩
  have g := go_near (X := X) hd
  rcases dd with h | h <;> have b := dead_in hj h <;> exact mem_grid (by omega) (by omega) (by omega) (by omega)

/-- **`(iv')`** -/
theorem allowed_behind {m j d e : ℕ} {X : ℤ × ℤ} {M : List Step} (he : e = 1 ∨ e = 5) (hj : j < 3) (hd : d < 6) (hM : ∀ s ∈ cuts m [e] [], s ∈ M) (dd : Pic.dead 3 j X = true ∨ Pic.dead 3 j (go X d 1) = true)
    (h : (half e m X = true ∧ half e m (go X d 1) = true) ∨ (half' e m X = true ∧ half' e m (go X d 1) = true)) : Allowed M j X d := by
  refine Allowed.mono hM ?_
  rcases Nat.lt_or_ge m 3 with hm | hm
  · have key : behindOK m = true := by
      interval_cases m
      · exact behind0
      · exact behind1
      · exact behind2
    unfold behindOK at key
    have k1 := List.all_eq_true.1 key e (by rcases he with rfl | rfl <;> simp)
    have k2 := List.all_eq_true.1 k1 j (List.mem_range.2 hj)
    have k3 := List.all_eq_true.1 k2 d (List.mem_range.2 hd)
    exact listOK_sound hd k3 X (List.mem_append.2 (h.imp (fun h => cand_mem hj hd dd h.1 h.2) (fun h => cand_mem hj hd dd h.1 h.2)))
  · exfalso
    have r1 : ∀ q, half e m q = true → q.1 ≤ -4 ∨ q.1 + q.2 ≤ -4 := fun q hq => by
      unfold half at hq; split_ifs at hq <;> have := of_decide_eq_true hq <;> omega
    have r2 : ∀ q, half' e m q = true → q.1 ≤ -4 ∨ q.1 + q.2 ≤ -4 := fun q hq => by
      unfold half' at hq; split_ifs at hq <;> have := of_decide_eq_true hq <;> omega
    have r : ∀ q, (half e m q = true ∨ half' e m q = true) → Pic.dead 3 j q = true → False := fun q hq hh => by
      have b := dead_in hj hh
      rcases hq with hq | hq
      · have := r1 q hq; omega
      · have := r2 q hq; omega
    rcases dd with dd | dd
    · exact r _ (h.imp (·.1) (·.1)) dd
    · exact r _ (h.imp (·.2) (·.2)) dd

/-- three edges of the present ray are enough, and then the older line is not needed -/
theorem cuts_three {m : ℕ} (hm : 3 ≤ m) (line : List ℕ) (ext : List ((ℤ × ℤ) × ℕ)) : ∀ s ∈ cuts 3 [] ext, s ∈ cuts m line ext := by
  intro s hs
  unfold cuts at hs ⊢
  rcases List.mem_append.1 hs with hs | hs
  · rcases List.mem_append.1 hs with hs | hs
    · obtain ⟨t, h1, h2⟩ := List.mem_flatMap.1 hs
      exact List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨t, List.mem_range.2 (lt_of_lt_of_le (List.mem_range.1 h1) hm), h2⟩))
    · simp at hs
  · exact List.mem_append_right _ hs

/-- **`(iv'')`**: above the roof from `(-min(m,2)-1, 1)` to `(2, 1)` (`m = 0`) or to `(1, 1)` (`m ≥ 1`) -/
theorem allowed_roof {m j d e : ℕ} {X : ℤ × ℤ} {M : List Step} (he : e = 1 ∨ e = 5) (hj : j < 3) (hd : d < 6) (hM : ∀ s ∈ cuts m [e] (roof (min m 2) (if m = 0 then 2 else 1)), s ∈ M)
    (dd : Pic.dead 3 j X = true ∨ Pic.dead 3 j (go X d 1) = true) (h1 : 2 ≤ X.2) (h2 : 2 ≤ (go X d 1).2) : Allowed M j X d := by
  have fin : ∀ {m' n a : ℕ} {lines : List (List ℕ)} {line : List ℕ}, line ∈ lines → roofOK m' n a lines = true → Allowed (cuts m' line (roof n a)) j X d := fun hl key => by
    unfold roofOK at key
    have k1 := List.all_eq_true.1 key _ hl
    have k2 := List.all_eq_true.1 k1 j (List.mem_range.2 hj)
    have k3 := List.all_eq_true.1 k2 d (List.mem_range.2 hd)
    exact listOK_sound hd k3 X (cand_mem hj hd dd (decide_eq_true h1) (decide_eq_true h2))
  have el : [e] ∈ [[1], [5]] := by rcases he with rfl | rfl <;> simp
  refine Allowed.mono hM ?_
  rcases (show m = 0 ∨ m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | rfl | hm
  · exact fin el roof0
  · exact fin el roof1
  · exact fin el roof2
  · rw [Nat.min_eq_right (by omega), ite_eq_right (by omega)]
    exact Allowed.mono (cuts_three hm _ _) (fin (List.mem_singleton.2 rfl) roof3)

/-- **`(iv''')`**: beyond the one edge between `(2,0)` and `(1,1)`, if the lost edge is not the first one of its ray -/
theorem allowed_fence {m j d e : ℕ} {X : ℤ × ℤ} {M : List Step} (hm : 1 ≤ m) (he : e = 1 ∨ e = 5) (hj : j < 3) (hd : d < 6) (hM : ∀ s ∈ cuts m [e] fence, s ∈ M)
    (dd : Pic.dead 3 j X = true ∨ Pic.dead 3 j (go X d 1) = true) (h1 : 3 ≤ X.1 + X.2) (h2 : 3 ≤ (go X d 1).1 + (go X d 1).2) : Allowed M j X d := by
  have fin : ∀ {m' : ℕ} {lines : List (List ℕ)} {line : List ℕ}, line ∈ lines → fenceOK m' lines = true → Allowed (cuts m' line fence) j X d := fun hl key => by
    unfold fenceOK at key
    have k1 := List.all_eq_true.1 key _ hl
    have k2 := List.all_eq_true.1 k1 j (List.mem_range.2 hj)
    have k3 := List.all_eq_true.1 k2 d (List.mem_range.2 hd)
    exact listOK_sound hd k3 X (cand_mem hj hd dd (decide_eq_true h1) (decide_eq_true h2))
  have el : [e] ∈ [[1], [5]] := by rcases he with rfl | rfl <;> simp
  refine Allowed.mono hM ?_
  rcases (show m = 1 ∨ m = 2 ∨ 3 ≤ m by omega) with rfl | rfl | hm
  · exact fin el fence1
  · exact fin el fence2
  · exact Allowed.mono (cuts_three hm _ _) (fin (List.mem_singleton.2 rfl) fence3)

end KagomeFront.Win

#print axioms KagomeFront.Win.allowed_behind
#print axioms KagomeFront.Win.allowed_roof
#print axioms KagomeFront.Win.allowed_fence
