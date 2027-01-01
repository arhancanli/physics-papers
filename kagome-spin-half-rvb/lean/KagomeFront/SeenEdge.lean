/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WinMasks

/-! # The window of a step from the cut coarse edges at `O` and `O₁` (Lemma 3.1 (i), (ii) of the text, as one statement about states)

`Around z O d j A B H`: the cut steps of `z` lie on coarse edges; at `O` the edges `A` are cut, at `O₁` the edges `B`, on the edges `H` at `O` nothing is known (older rays, cut in part), no other step at `O`, `O₁` is cut.
**`Around.sameWin`**: if `H` lies behind two cut edges (`Shield`), the window of the step `j` is that of `wide A B j`; `K'` is seen only if it passes through `O` or `O₁`.  `Around.line`, `.corner` ..: then it is one of the seven. -/

namespace KagomeFront

open Win

theorem shS_inj {v : ℤ × ℤ} {s t : Win.Step} (h : shS v s = shS v t) : s = t := by
  obtain ⟨⟨a, b⟩, k⟩ := s; obtain ⟨⟨a', b'⟩, k'⟩ := t
  simp only [shS, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl

theorem shT_inj {v : ℤ × ℤ} {s t : Tri} (h : shT v s = shT v t) : s = t := by
  obtain ⟨⟨a, b⟩, k⟩ := s; obtain ⟨⟨a', b'⟩, k'⟩ := t
  simp only [shT, Prod.mk.injEq, add_left_inj] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h; rfl

theorem sides_map (v : ℤ × ℤ) (T : Tri) : sides (shT v T) = (sides T).map (shS v) := by
  obtain ⟨⟨x, y⟩, b⟩ := T; obtain ⟨a, c⟩ := v
  cases b <;> simp [sides, shS, shT] <;> omega

theorem tri_two {s : Win.Step} {T : Tri} (h : s ∈ sides T) : T = upT s ∨ T = dnT s := by
  obtain ⟨⟨x, y⟩, b⟩ := T
  cases b <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> simp [upT, dnT]

theorem stp_map (p : ℤ × ℤ) (a b : ℤ) (d : ℕ) : Win.stp (p.1 + a, p.2 + b) d = shS (a, b) (Win.stp p d) := by
  unfold Win.stp shS Win.go
  split_ifs
  · rfl
  · refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> ring

theorem org_map (O Y : ℤ × ℤ) (e t : ℕ) : org (O.1 + Y.1, O.2 + Y.2) e t = ((org Y e t).1 + 3 * O.1, (org Y e t).2 + 3 * O.2) := by
  unfold org Win.go
  refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem fine_map (O Y : ℤ × ℤ) (e : ℕ) : fine (O.1 + Y.1, O.2 + Y.2) e = (fine Y e).map (shS (3 * O.1, 3 * O.2)) := by
  simp only [fine, org_map, stp_map, List.map_cons, List.map_nil]

theorem fine_O (O : ℤ × ℤ) (e : ℕ) : fine O e = (fine (0, 0) e).map (shS (3 * O.1, 3 * O.2)) := by
  have h := fine_map O (0, 0) e
  rwa [show ((O.1 + ((0, 0) : ℤ × ℤ).1, O.2 + ((0, 0) : ℤ × ℤ).2) : ℤ × ℤ) = O from Prod.ext (add_zero _) (add_zero _)] at h

theorem U3 : ∀ d, d < 6 → (U ((d + 3) % 6)).1 = -(U d).1 ∧ (U ((d + 3) % 6)).2 = -(U d).2 := by decide

variable {O : ℤ × ℤ} {d j : ℕ}

theorem back_ray (O : ℤ × ℤ) (d6 : d < 6) (j e : ℕ) : ray (Win.go (org O d j) ((d + 3) % 6) j) e 3 = fine O e := by
  have q : Win.go (org O d j) ((d + 3) % 6) (j : ℤ) = (3 * O.1, 3 * O.2) := by
    obtain ⟨a, b⟩ := U3 d d6
    unfold org Win.go; refine Prod.ext ?_ ?_ <;> simp only [a, b] <;> ring
  rw [q]; rfl

theorem front_ray (O : ℤ × ℤ) (d j e : ℕ) : ray (Win.go (org O d j) d (3 - (j : ℤ))) e 3 = fine (O + U d) e := by
  have q : Win.go (org O d j) d (3 - (j : ℤ)) = (3 * (O + U d).1, 3 * (O + U d).2) := by
    unfold org Win.go; refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add] <;> ring
  rw [q]; rfl

theorem org_rel (O : ℤ × ℤ) (d j : ℕ) : org O d j = ((Win.go (0, 0) d j).1 + 3 * O.1, (Win.go (0, 0) d j).2 + 3 * O.2) := by
  unfold org Win.go; refine Prod.ext ?_ ?_ <;> simp only <;> ring

theorem at_rel (O : ℤ × ℤ) (d j : ℕ) (s : Win.Step) : shS (org O d j) s = shS (3 * O.1, 3 * O.2) (at0 d j s) := by
  rw [org_rel]; unfold at0 shS; refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp only <;> ring

theorem ray_map (p : ℤ × ℤ) (e k : ℕ) : ray p e k = (ray (0, 0) e k).map (shS p) := by
  unfold ray; rw [List.map_map]
  refine List.map_congr_left fun i _ => ?_
  have q : Win.go p e (i : ℤ) = ((Win.go (0, 0) e i).1 + p.1, (Win.go (0, 0) e i).2 + p.2) := by unfold Win.go; refine Prod.ext ?_ ?_ <;> simp only <;> ring
  change Win.stp (Win.go p e (i : ℤ)) e = shS p (Win.stp (Win.go (0, 0) e i) e)
  rw [q, stp_map]

theorem own_iff (O : ℤ × ℤ) (d6 : d < 6) (j3 : j < 3) {s : Win.Step} : s ∈ ray (org O d j) ((d + 3) % 6) j ↔ s ∈ (fine O d).take j := by
  rw [ray_map, fine_O O d, ← List.map_take, List.mem_map, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨_, (fin_own d d6 j j3).2 t ht, (at_rel O d j t).symm⟩
  · rintro ⟨t, ht, rfl⟩; obtain ⟨r, h1, h2⟩ := (fin_own d d6 j j3).1 t ht; exact ⟨r, h1, by rw [at_rel, h2]⟩

theorem wide_iff (O : ℤ × ℤ) (d6 : d < 6) (j3 : j < 3) {A B : List ℕ} {s : Win.Step} :
    s ∈ wide A B j (org O d j) d ↔ s ∈ (fine O d).take j ∨ (∃ a ∈ A, s ∈ fine O ((d + a) % 6)) ∨ ∃ b ∈ B, s ∈ fine (O + U d) ((d + b) % 6) := by
  unfold wide
  rw [List.mem_append, List.mem_append, own_iff O d6 j3, List.mem_flatMap, List.mem_flatMap, or_assoc]
  simp only [back_ray O d6, front_ray]

theorem onC_fine {X : ℤ × ℤ} {e : ℕ} {s : Win.Step} (e6 : e < 6) (h : s ∈ fine X e) : onC s = true := by
  obtain ⟨x, y⟩ := X
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h
  interval_cases e <;> rcases h with rfl | rfl | rfl <;> simp [onC, Win.stp, org, Win.go, U] <;> omega

theorem near_rel {p : ℤ × ℤ} {T : Tri} (h : Near p d T) : ∃ T₀ ∈ patch d, T = shT p T₀ :=
  ⟨_, h, by unfold shT; refine Prod.ext (Prod.ext ?_ ?_) rfl <;> simp⟩

/-- **a window behind two cut edges stays in the set `sMask`** -/
theorem win_mask {M : Set Win.Step} {p : ℤ × ℤ} {h : ℕ} {T : Tri} (h3 : h < 3) (d6 : d < 6) (j3 : j < 3) (hM : ∀ s ∈ shC h d j, shS p s ∈ M) (w : InWin M p d T) :
    ∃ T₀ ∈ patch d, T = shT p T₀ ∧ inb (sMask h d j) T₀ = true := by
  induction w with
  | seed T a b =>
    obtain ⟨T₀, t, rfl⟩ := near_rel a
    refine ⟨T₀, t, rfl, fin_seed h h3 d d6 j j3 T₀ t ?_⟩
    have q : Win.stp p d = shS p (Win.stp (0, 0) d) := by simpa using stp_map (0, 0) p.1 p.2 d
    rw [sides_map, q] at b
    obtain ⟨s, s1, s2⟩ := List.mem_map.1 b
    rw [shS_inj s2] at s1; exact s1
  | pass T T' s k a b c e ih =>
    obtain ⟨T₀, t, rfl, i⟩ := ih
    obtain ⟨T₁, t', rfl⟩ := near_rel e
    rw [sides_map] at a c
    obtain ⟨s₀, s1, rfl⟩ := List.mem_map.1 a
    obtain ⟨s₁, s2, s3⟩ := List.mem_map.1 c
    rw [shS_inj s3] at s2
    refine ⟨T₁, t', rfl, ?_⟩
    rcases fin_pass h h3 d d6 j j3 T₀ t i s₀ s1 with q | ⟨q1, q2⟩
    · exact absurd (hM _ q) b
    · have n := fin_patch d d6 T₁ t'
      rcases tri_two s2 with r | r
      · rw [r] at n ⊢; exact q1 n
      · rw [r] at n ⊢; exact q2 n

/-- the cut steps lie on coarse edges; this is NOT a consequence of `FitsIn` (`FitsIn.only` speaks about the steps of coarse edges only) -/
def Cell.Coarse (z : Cell) : Prop := ∀ s ∈ z.M, ∃ X e, e < 6 ∧ s ∈ fine X e

/-- **what is cut at the two ends of the tried edge** (from `O` in the direction `d`, step `j`) -/
structure Around (z : Cell) (O : ℤ × ℤ) (d j : ℕ) (A B H : List ℕ) : Prop where
  coarse : z.Coarse
  own : ∀ s ∈ (fine O d).take j, s ∈ z.M
  rest : ∀ s ∈ fine O d, s ∈ z.M → s ∈ (fine O d).take j
  inA : ∀ a ∈ A, ∀ s ∈ fine O ((d + a) % 6), s ∈ z.M
  inB : ∀ b ∈ B, ∀ s ∈ fine (O + U d) ((d + b) % 6), s ∈ z.M
  onlyO : ∀ a, 1 ≤ a → a < 6 → a ∉ A → a ∉ H → ∀ s ∈ fine O ((d + a) % 6), s ∉ z.M
  onlyB : ∀ b, b < 6 → b ≠ 3 → b ∉ B → ∀ s ∈ fine (O + U d) ((d + b) % 6), s ∉ z.M

/-- the edges `H` lie behind two cut edges of `A` -/
def Shield (A H : List ℕ) : Prop := H = [] ∨ ∃ h, h < 3 ∧ (shA h).1 ∈ A ∧ (shA h).2 ∈ A ∧ ∀ a ∈ H, a ∈ shH h

variable {z : Cell} {A B H : List ℕ}

/-- **Which window the step sees, from the cut coarse edges** -/
theorem Around.sameWin (h : Around z O d j A B H) (d6 : d < 6) (j3 : j < 3) (sh : Shield A H) : SameWin (wide A B j (org O d j) d) z (org O d j, d) := by
  refine ⟨fun s hs => ?_, fun T T' s w s1 ne s2 n m => ?_⟩
  · rcases (wide_iff O d6 j3).1 hs with q | ⟨a, a1, q⟩ | ⟨b, b1, q⟩
    exacts [h.own s q, h.inA a a1 s q, h.inB b b1 s q]
  obtain ⟨X, e, e6, he⟩ := h.coarse s m
  change InWin _ (org O d j) d T at w
  obtain ⟨T₀, t, rfl⟩ := near_rel w.near
  obtain ⟨T₁, t', rfl⟩ := near_rel (p := org O d j) (d := d) n
  rw [sides_map] at s1 s2
  obtain ⟨s₀, p1, rfl⟩ := List.mem_map.1 s1
  obtain ⟨s₁, p2, p3⟩ := List.mem_map.1 s2
  rw [shS_inj p3] at p2
  have two : upT s₀ ∈ patch d ∧ dnT s₀ ∈ patch d := by
    have ne' : T₁ ≠ T₀ := fun q => ne (by rw [q])
    rcases tri_two p1 with r | r <;> rcases tri_two p2 with r' | r'
    · exact absurd (r'.trans r.symm) ne'
    · exact ⟨r ▸ t, r' ▸ t'⟩
    · exact ⟨r' ▸ t', r ▸ t⟩
    · exact absurd (r'.trans r.symm) ne'
  have on : onC (at0 d j s₀) = true := by
    have k := fine_map O (X.1 - O.1, X.2 - O.2) e
    rw [show ((O.1 + ((X.1 - O.1, X.2 - O.2) : ℤ × ℤ).1, O.2 + ((X.1 - O.1, X.2 - O.2) : ℤ × ℤ).2) : ℤ × ℤ) = X from Prod.ext (by simp) (by simp)] at k
    rw [k, at_rel] at he
    obtain ⟨r, r1, r2⟩ := List.mem_map.1 he
    rw [shS_inj r2] at r1
    exact onC_fine e6 r1
  rcases fin_ends d d6 j j3 T₀ t s₀ p1 with q | ⟨a, a6, q⟩ | ⟨b, b6, q⟩ | q | q
  · rw [on] at q; exact absurd q (by decide)
  · have q' : shS (org O d j) s₀ ∈ fine O ((d + a) % 6) := by rw [fine_O, at_rel]; exact List.mem_map_of_mem q
    by_cases a0 : a = 0
    · subst a0; rw [add_zero, Nat.mod_eq_of_lt d6] at q'; exact (wide_iff O d6 j3).2 (Or.inl (h.rest _ q' m))
    by_cases a1 : a ∈ A
    · exact (wide_iff O d6 j3).2 (Or.inr (Or.inl ⟨a, a1, q'⟩))
    by_cases a2 : a ∈ H
    · exfalso
      rcases sh with rfl | ⟨k, k3, k1, k2, kH⟩
      · exact absurd a2 List.not_mem_nil
      obtain ⟨T₂, t2, e2, i⟩ := win_mask (j := j) k3 d6 j3 (fun s hs => by
        rcases fin_shC k k3 d d6 j j3 s hs with r | r | r
        · exact (wide_iff O d6 j3).2 (Or.inl (by rw [fine_O, ← List.map_take, at_rel]; exact List.mem_map_of_mem r))
        · exact (wide_iff O d6 j3).2 (Or.inr (Or.inl ⟨_, k1, by rw [fine_O, at_rel]; exact List.mem_map_of_mem r⟩))
        · exact (wide_iff O d6 j3).2 (Or.inr (Or.inl ⟨_, k2, by rw [fine_O, at_rel]; exact List.mem_map_of_mem r⟩))) w
      rw [← shT_inj e2] at i
      rcases fin_hid k k3 d d6 j j3 T₀ t i s₀ p1 with r | r | r
      · rw [fin_patch d d6 _ two.1] at r; exact absurd r (by decide)
      · rw [fin_patch d d6 _ two.2] at r; exact absurd r (by decide)
      · exact r a (kH a a2) q
    · exact absurd m (h.onlyO a (by omega) a6 a1 a2 _ q')
  · have q' : shS (org O d j) s₀ ∈ fine (O + U d) ((d + b) % 6) := by
      rw [show O + U d = (O.1 + (U d).1, O.2 + (U d).2) from rfl, fine_map, at_rel]; exact List.mem_map_of_mem q
    by_cases b3 : b = 3
    · subst b3
      have q2 : shS (org O d j) s₀ ∈ fine O d := by rw [fine_O, at_rel]; exact List.mem_map_of_mem (fin_rev d d6 _ q)
      exact (wide_iff O d6 j3).2 (Or.inl (h.rest _ q2 m))
    by_cases b1 : b ∈ B
    · exact (wide_iff O d6 j3).2 (Or.inr (Or.inr ⟨b, b1, q'⟩))
    · exact absurd m (h.onlyB b b6 b3 b1 _ q')
  · exact absurd two.1 q
  · exact absurd two.2 q

theorem Around.wideW (h : Around z O d j A B H) (d6 : d < 6) (j3 : j < 3) (sh : Shield A H) (ok : WideOK A B j) : LooksWideW A B j z (org O d j, d) := ⟨ok, h.sameWin d6 j3 sh⟩

/-- **`W_0, W_1, W_2`**: the older line and the edge at 60 degrees on the right; what is cut between them does not matter -/
theorem Around.cornerW (h : Around z O d j [1, 5] [] [2, 3, 4]) (d6 : d < 6) (j3 : j < 3) : LooksW (j + 4) z (org O d j, d) := by
  refine ⟨by omega, false, ?_⟩
  have S := h.sameWin d6 j3 (Or.inr ⟨2, by decide, by decide, by decide, by decide⟩)
  have e : wide [1, 5] [] j (org O d j) d = std (j + 4) false (org O d j) d := by interval_cases j <;> first | rfl | simp [std, wide]
  rw [e] at S; exact S

/-- **`T_0, T_1, T_2`** after a left corner of 60 degrees -/
theorem Around.corner60 (h : Around z O d j [2, 5] [] [3, 4]) (d6 : d < 6) (j3 : j < 3) : LooksW (j + 1) z (org O d j, d) := by
  refine ⟨by omega, false, ?_⟩
  have S := h.sameWin d6 j3 (Or.inr ⟨0, by decide, by decide, by decide, by decide⟩)
  have e : wide [2, 5] [] j (org O d j) d = std (j + 1) false (org O d j) d := by interval_cases j <;> first | rfl | simp [std, wide]
  rw [e] at S; exact S

/-- **`T_0, T_1, T_2`**, mirror image: after a right corner, or a left corner of 120 degrees -/
theorem Around.corner120 (h : Around z O d j [4, 1] [] [2, 3]) (d6 : d < 6) (j3 : j < 3) : LooksW (j + 1) z (org O d j, d) := by
  refine ⟨by omega, true, ?_⟩
  have S := h.sameWin d6 j3 (Or.inr ⟨1, by decide, by decide, by decide, by decide⟩)
  have e : wide [4, 1] [] j (org O d j) d = std (j + 1) true (org O d j) d := by interval_cases j <;> first | rfl | simp [std, wide]
  rw [e] at S; exact S

/-- **`S`**: inside a straight piece -/
theorem Around.line (h : Around z O d j [3] [] []) (d6 : d < 6) (j3 : j < 3) : LooksW 0 z (org O d j, d) := by
  refine ⟨by omega, false, ?_⟩
  have e : ∀ p, std 0 false p d = ray p ((d + 3) % 6) 2 := fun p => if_pos rfl
  have inM : ∀ s ∈ ray (0, 0) ((d + 3) % 6) 2, shS (org O d j) s ∈ z.M := fun s hs => by
    rcases (fin_line d d6 j j3).1 s hs with q | q
    · exact h.own _ (by rw [fine_O, ← List.map_take, at_rel]; exact List.mem_map_of_mem q)
    · exact h.inA 3 (by decide) _ (by rw [fine_O, at_rel]; exact List.mem_map_of_mem q)
  have low : ∀ s, s ∈ std 0 false (org O d j) d → s ∈ z.M := fun s hs => by
    rw [e, ray_map] at hs
    obtain ⟨r, r1, rfl⟩ := List.mem_map.1 hs
    exact inM r r1
  refine ⟨low, fun T T' s w s1 ne s2 n m => ?_⟩
  -- the steps of the patch that are cut are those of `wide [3] [] j`
  change InWin _ (org O d j) d T at w
  have near := w.near
  obtain ⟨T₀, t, rfl⟩ := near_rel near
  obtain ⟨T₁, t', rfl⟩ := near_rel (p := org O d j) (d := d) n
  rw [sides_map] at s1 s2
  obtain ⟨s₀, p1, rfl⟩ := List.mem_map.1 s1
  obtain ⟨s₁, p2, p3⟩ := List.mem_map.1 s2
  rw [shS_inj p3] at p2
  have two : upT s₀ ∈ patch d ∧ dnT s₀ ∈ patch d := by
    have ne' : T₁ ≠ T₀ := fun q => ne (by rw [q])
    rcases tri_two p1 with r | r <;> rcases tri_two p2 with r' | r'
    · exact absurd (r'.trans r.symm) ne'
    · exact ⟨r ▸ t, r' ▸ t'⟩
    · exact ⟨r' ▸ t', r ▸ t⟩
    · exact absurd (r'.trans r.symm) ne'
  have key : at0 d j s₀ ∈ (fine (0, 0) d).take j ∨ at0 d j s₀ ∈ fine (0, 0) ((d + 3) % 6) := by
    obtain ⟨X, e', e6, he⟩ := h.coarse _ m
    have back : ∀ Y f, shS (org O d j) s₀ ∈ fine (O.1 + Y.1, O.2 + Y.2) f → at0 d j s₀ ∈ fine Y f := fun Y f q => by
      rw [fine_map, at_rel] at q
      obtain ⟨r, r1, r2⟩ := List.mem_map.1 q
      rw [shS_inj r2] at r1; exact r1
    have on : onC (at0 d j s₀) = true := onC_fine e6 (back (X.1 - O.1, X.2 - O.2) e' (by
      rw [show ((O.1 + ((X.1 - O.1, X.2 - O.2) : ℤ × ℤ).1, O.2 + ((X.1 - O.1, X.2 - O.2) : ℤ × ℤ).2) : ℤ × ℤ) = X from Prod.ext (by simp) (by simp)]; exact he))
    have tk : shS (org O d j) s₀ ∈ (fine O d).take j → at0 d j s₀ ∈ (fine (0, 0) d).take j := fun q => by
      rw [fine_O, ← List.map_take, at_rel] at q
      obtain ⟨r, r1, r2⟩ := List.mem_map.1 q
      rw [shS_inj r2] at r1; exact r1
    rcases fin_ends d d6 j j3 T₀ t s₀ p1 with q | ⟨a, a6, q⟩ | ⟨b, b6, q⟩ | q | q
    · rw [on] at q; exact absurd q (by decide)
    · have q' : shS (org O d j) s₀ ∈ fine O ((d + a) % 6) := by rw [fine_O, at_rel]; exact List.mem_map_of_mem q
      by_cases a0 : a = 0
      · subst a0; rw [add_zero, Nat.mod_eq_of_lt d6] at q'; exact Or.inl (tk (h.rest _ q' m))
      by_cases a1 : a = 3
      · subst a1; exact Or.inr q
      · exact absurd m (h.onlyO a (by omega) a6 (by simpa using a1) List.not_mem_nil _ q')
    · have q' : shS (org O d j) s₀ ∈ fine (O + U d) ((d + b) % 6) := by
        rw [show O + U d = (O.1 + (U d).1, O.2 + (U d).2) from rfl, fine_map, at_rel]; exact List.mem_map_of_mem q
      by_cases b3 : b = 3
      · subst b3
        exact Or.inl (tk (h.rest _ (by rw [fine_O, at_rel]; exact List.mem_map_of_mem (fin_rev d d6 _ q)) m))
      · exact absurd m (h.onlyB b b6 b3 List.not_mem_nil _ q')
    · exact absurd two.1 q
    · exact absurd two.2 q
  rcases (fin_line d d6 j j3).2 T₀ t s₀ p1 key with r | r | r
  · change shS (org O d j) s₀ ∈ std 0 false (org O d j) d
    rw [e, ray_map]; exact List.mem_map_of_mem r
  · exact absurd two.1 r
  · exact absurd two.2 r

end KagomeFront

#print axioms KagomeFront.Around.sameWin
#print axioms KagomeFront.Around.line
