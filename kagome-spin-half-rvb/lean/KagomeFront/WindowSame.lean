/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Window
/-! # The two conventions for the cut steps of the tried edge give the same windows and the same `Allowed`
Until 1 Jan 2027 `Cut` contained the steps ahead of the tried step (`drop t`), the text cuts the steps behind it (`take t`).  The points `1` and `2` inside a coarse edge are nodes of no other coarse edge, so round such a point only steps of this
edge can be cut, and the two triangles at every step of the edge can be reached from the tried step round these points, whatever is cut on the edge.  So the triangles of the window do not depend on the convention (`W.same`), and neither does
`Allowed` (`allowed_old_iff`).  The open sides of the window do depend on it (ConvOpen.lean). -/
namespace KagomeFront.Win
/-- the triangle at `P` between the directions `e` and `e + 1` -/
def tr (P : ℤ × ℤ) : ℕ → Tri
  | 0 => (P, true) | 1 => (P, false) | 2 => ((P.1 - 1, P.2), true) | 3 => ((P.1, P.2 - 1), false) | 4 => ((P.1, P.2 - 1), true) | _ => ((P.1 + 1, P.2 - 1), false)
theorem tr_side (P : ℤ × ℤ) {e : ℕ} (he : e < 6) : stp P e ∈ sides (tr P e) ∧ stp P ((e + 1) % 6) ∈ sides (tr P e) := by
  obtain ⟨x, y⟩ := P
  interval_cases e <;> simp [tr, stp, sides, go, U] <;> omega
theorem tr_only {P : ℤ × ℤ} {e : ℕ} (he : e < 6) {T : Tri} (h : stp P e ∈ sides T) : T = tr P e ∨ T = tr P ((e + 5) % 6) := by
  obtain ⟨x, y⟩ := P
  obtain ⟨⟨a, b⟩, o⟩ := T
  interval_cases e <;> cases o <;> simp [tr, stp, sides, go, U] at h ⊢ <;> omega
theorem tr_patch : ∀ d < 6, ∀ e < 6, ∀ k ∈ ([-1, 0, 1, 2] : List ℤ), tr (go (0, 0) d k) e ∈ patch d := by decide +kernel
theorem tr_sub (P o : ℤ × ℤ) {e : ℕ} (he : e < 6) : (((tr P e).1.1 - o.1, (tr P e).1.2 - o.2), (tr P e).2) = tr (P.1 - o.1, P.2 - o.2) e := by
  interval_cases e <;> simp [tr] <;> omega
theorem org_sub (X : ℤ × ℤ) (d r t : ℕ) : ((org X d r).1 - (org X d t).1, (org X d r).2 - (org X d t).2) = go (0, 0) d ((r : ℤ) - t) := by
  unfold org go
  refine Prod.ext ?_ ?_ <;> dsimp only <;> ring
variable {X : ℤ × ℤ} {d t r e j : ℕ} {C C' : Step → Prop} {T : Tri} {M : List Step}
theorem near_tr (hd : d < 6) (he : e < 6) (h : (r : ℤ) - t ∈ ([-1, 0, 1, 2] : List ℤ)) : InPatch X d t (tr (org X d r) e) := by
  unfold InPatch
  rw [tr_sub _ _ he, org_sub]
  exact tr_patch d hd e he _ h
theorem tr_back (hd : d < 6) : tr (org X d (r + 1)) ((d + 2) % 6) = tr (org X d r) d ∧ tr (org X d (r + 1)) ((d + 3) % 6) = tr (org X d r) ((d + 5) % 6) := by
  interval_cases d <;> simp [org, go, U, tr] <;> omega
/-- the window for any set `C` of cut steps -/
inductive W (C : Step → Prop) (X : ℤ × ℤ) (d t : ℕ) : Tri → Prop
  | seed (T : Tri) : InPatch X d t T → stp (org X d t) d ∈ sides T → W C X d t T
  | pass (T T' : Tri) (s : Step) : W C X d t T → s ∈ sides T → ¬ C s → s ∈ sides T' → InPatch X d t T' → W C X d t T'
theorem win_W : Win M X d t T ↔ W (Cut M X d t) X d t T := by
  constructor
  · intro w
    induction w with
    | seed T a b => exact .seed T a b
    | pass T T' s _ a b c e ih => exact .pass T T' s ih a b c e
  · intro w
    induction w with
    | seed T a b => exact .seed T a b
    | pass T T' s _ a b c e ih => exact .pass T T' s ih a b c e
/-- round the points `1` and `2` of the edge nothing is cut but steps of the edge itself -/
def Loose (C : Step → Prop) (X : ℤ × ℤ) (d : ℕ) : Prop := ∀ r, r = 1 ∨ r = 2 → ∀ e, e < 6 → e ≠ d → e ≠ (d + 3) % 6 → ¬ C (stp (org X d r) e)
theorem W.turn (hd : d < 6) (ht : t < 3) (hr : r = 1 ∨ r = 2) (f : Loose C X d) (he : e < 6) (h1 : e ≠ d) (h2 : e ≠ (d + 3) % 6) :
    W C X d t (tr (org X d r) e) ↔ W C X d t (tr (org X d r) ((e + 5) % 6)) := by
  have he' : (e + 5) % 6 < 6 := Nat.mod_lt _ (by decide)
  have a := (tr_side (org X d r) he).1
  have b := (tr_side (org X d r) he').2
  rw [show ((e + 5) % 6 + 1) % 6 = e by omega] at b
  have k : (r : ℤ) - t ∈ ([-1, 0, 1, 2] : List ℤ) := by
    interval_cases t <;> rcases hr with rfl | rfl <;> decide
  exact ⟨fun w => .pass _ _ _ w a (f r hr e he h1 h2) b (near_tr hd he' k), fun w => .pass _ _ _ w b (f r hr e he h1 h2) a (near_tr hd he k)⟩
/-- both triangles at every step of the edge belong to the window -/
theorem W.both (hd : d < 6) (ht : t < 3) (f : Loose C X d) (hr : r < 3) : W C X d t (tr (org X d r) d) ∧ W C X d t (tr (org X d r) ((d + 5) % 6)) := by
  have go1 : ∀ r, r + 1 = 1 ∨ r + 1 = 2 → ((W C X d t (tr (org X d r) d) ↔ W C X d t (tr (org X d (r + 1)) d)) ∧ (W C X d t (tr (org X d r) ((d + 5) % 6)) ↔ W C X d t (tr (org X d (r + 1)) ((d + 5) % 6)))) := by
    intro r hr
    have a1 := W.turn (t := t) hd ht hr f (e := (d + 1) % 6) (by omega) (by omega) (by omega)
    have a2 := W.turn (t := t) hd ht hr f (e := (d + 2) % 6) (by omega) (by omega) (by omega)
    have a4 := W.turn (t := t) hd ht hr f (e := (d + 4) % 6) (by omega) (by omega) (by omega)
    have a5 := W.turn (t := t) hd ht hr f (e := (d + 5) % 6) (by omega) (by omega) (by omega)
    rw [show ((d + 1) % 6 + 5) % 6 = d by omega] at a1
    rw [show ((d + 2) % 6 + 5) % 6 = (d + 1) % 6 by omega, (tr_back hd).1] at a2
    rw [show ((d + 4) % 6 + 5) % 6 = (d + 3) % 6 by omega, (tr_back hd).2] at a4
    rw [show ((d + 5) % 6 + 5) % 6 = (d + 4) % 6 by omega] at a5
    exact ⟨a2.trans a1, (a5.trans a4).symm⟩
  have z : (t : ℤ) - t ∈ ([-1, 0, 1, 2] : List ℤ) := by rw [sub_self]; decide
  have s1 : W C X d t (tr (org X d t) d) := .seed _ (near_tr hd hd z) (tr_side _ hd).1
  have s2 : W C X d t (tr (org X d t) ((d + 5) % 6)) := .seed _ (near_tr hd (by omega) z) (by
    have := (tr_side (org X d t) (e := (d + 5) % 6) (by omega)).2
    rwa [show ((d + 5) % 6 + 1) % 6 = d by omega] at this)
  have h0 := go1 0 (Or.inl rfl)
  have h1 := go1 1 (Or.inr rfl)
  rw [Nat.zero_add] at h0
  rw [show 1 + 1 = 2 from rfl] at h1
  interval_cases t <;> interval_cases r <;> simp_all
theorem fine_step {s : Step} (h : s ∈ fine X d) : ∃ r, r < 3 ∧ s = stp (org X d r) d := by
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  · exact ⟨0, by omega, h⟩
  · exact ⟨1, by omega, h⟩
  · exact ⟨2, by omega, h⟩
theorem W.on_edge (hd : d < 6) (ht : t < 3) (f : Loose C X d) {s : Step} (h : s ∈ fine X d) (hs : s ∈ sides T) : W C X d t T := by
  obtain ⟨r, hr, rfl⟩ := fine_step h
  rcases tr_only hd hs with h | h
  · rw [h]; exact (W.both hd ht f hr).1
  · rw [h]; exact (W.both hd ht f hr).2
/-- **the triangles of the window do not depend on which steps of the tried edge are cut** -/
theorem W.same (hd : d < 6) (ht : t < 3) (f : Loose C' X d) (h : ∀ s, s ∉ fine X d → ¬ C s → ¬ C' s) (w : W C X d t T) : W C' X d t T := by
  induction w with
  | seed T a b => exact .seed T a b
  | pass T T' s _ a b c e ih =>
    by_cases hs : s ∈ fine X d
    · exact W.on_edge hd ht f hs c
    · exact .pass T T' s ih a (h s hs b) c e
/-- the convention until 1 Jan 2027: the steps ahead are cut -/
def CutOld (M : List Step) (X : ℤ × ℤ) (d t : ℕ) (s : Step) : Prop := (s ∈ M ∨ s ∈ (fine X d).drop t) ∧ s ≠ stp (org X d t) d
theorem off_edge (hd : d < 6) (hr : r = 1 ∨ r = 2) (he : e < 6) (h1 : e ≠ d) (h2 : e ≠ (d + 3) % 6) : stp (org X d r) e ∉ fine X d := by
  intro h
  obtain ⟨k, hk, h⟩ := fine_step h
  rcases hr with rfl | rfl <;> interval_cases d <;> interval_cases e <;> interval_cases k <;> simp [stp, org, go, U] at h h1 h2 <;> omega
/-- no step of `M` begins or ends at an inner point of the edge, but for steps of the edge -/
def Nice (M : List Step) (X : ℤ × ℤ) (d : ℕ) : Prop := Loose (· ∈ M) X d
theorem Nice.loose (n : Nice M X d) (hd : d < 6) (h : ∀ s, C s → s ∈ M ∨ s ∈ fine X d) : Loose C X d := fun r hr e he h1 h2 c =>
  (h _ c).elim (n r hr e he h1 h2) (off_edge hd hr he h1 h2)
theorem cut_in {s : Step} (h : Cut M X d t s) : s ∈ M ∨ s ∈ fine X d := h.1.imp id List.mem_of_mem_take
theorem cutOld_in {s : Step} (h : CutOld M X d t s) : s ∈ M ∨ s ∈ fine X d := h.1.imp id List.mem_of_mem_drop
theorem cut_off {s : Step} (h : s ∉ fine X d) : CutOld M X d t s ↔ Cut M X d t s := by
  unfold CutOld Cut
  have a : s ∉ (fine X d).drop t := fun k => h (List.mem_of_mem_drop k)
  have b : s ∉ (fine X d).take t := fun k => h (List.mem_of_mem_take k)
  simp only [a, b]
/-- `Clash` for any sets of cut steps -/
def ClashW (C C₀ : Step → Prop) (X : ℤ × ℤ) (d t j : ℕ) : Prop :=
  (∃ T, W C X d t T ∧ W C₀ (0, 0) 0 j T) ∨ ∃ T T' s, W C X d t T ∧ W C₀ (0, 0) 0 j T' ∧ s ∈ sides T ∧ s ∈ sides T' ∧ ¬ C s ∧ ¬ C₀ s
theorem clash_W : Clash M X d t j ↔ ClashW (Cut M X d t) (Cut M (0, 0) 0 j) X d t j := by simp only [Clash, ClashW, win_W]
theorem ClashW.same {C₀ C₀' : Step → Prop} (hd : d < 6) (ht : t < 3) (hj : j < 3) (f : Loose C' X d) (f₀ : Loose C₀' (0, 0) 0) (h : ∀ s, s ∉ fine X d → ¬ C s → ¬ C' s) (h₀ : ∀ s, s ∉ fine (0, 0) 0 → ¬ C₀ s → ¬ C₀' s)
    (c : ClashW C C₀ X d t j) : ClashW C' C₀' X d t j := by
  rcases c with ⟨T, a, b⟩ | ⟨T, T', s, a, b, s1, s2, c1, c2⟩
  · exact Or.inl ⟨T, a.same hd ht f h, b.same (by decide) hj f₀ h₀⟩
  · by_cases k : s ∈ fine X d
    · exact Or.inl ⟨T', W.on_edge hd ht f k s2, b.same (by decide) hj f₀ h₀⟩
    · by_cases k₀ : s ∈ fine (0, 0) 0
      · exact Or.inl ⟨T, a.same hd ht f h, W.on_edge (by decide) hj f₀ k₀ s1⟩
      · exact Or.inr ⟨T, T', s, a.same hd ht f h, b.same (by decide) hj f₀ h₀, s1, s2, h s k c1, h₀ s k₀ c2⟩
/-- `Allowed` in the convention until 1 Jan 2027 -/
def AllowedOld (M : List Step) (j : ℕ) (X : ℤ × ℤ) (d : ℕ) : Prop := ∀ t, t < 3 → ¬ ClashW (CutOld M X d t) (CutOld M (0, 0) 0 j) X d t j
/-- **the slip changed no statement `Allowed`** -/
theorem allowed_old_iff (hd : d < 6) (hj : j < 3) (n : Nice M X d) (n₀ : Nice M (0, 0) 0) : AllowedOld M j X d ↔ Allowed M j X d := by
  refine forall_congr' fun t => forall_congr' fun ht => not_congr ?_
  rw [clash_W]
  exact ⟨ClashW.same hd ht hj (n.loose hd fun _ => cut_in) (n₀.loose (by decide) fun _ => cut_in) (fun s h => mt (cut_off h).2) (fun s h => mt (cut_off h).2),
    ClashW.same hd ht hj (n.loose hd fun _ => cutOld_in) (n₀.loose (by decide) fun _ => cutOld_in) (fun s h => mt (cut_off h).1) (fun s h => mt (cut_off h).1)⟩
/-- the lines of the fine lattice that carry coarse edges -/
def OnLine (s : Step) : Prop := (s.2 = 0 → (3 : ℤ) ∣ s.1.2) ∧ (s.2 = 1 → (3 : ℤ) ∣ s.1.1) ∧ (s.2 = 2 → (3 : ℤ) ∣ s.1.1 + s.1.2)
theorem fine_onLine {Y : ℤ × ℤ} {e : ℕ} (he : e < 6) {s : Step} (h : s ∈ fine Y e) : OnLine s := by
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> interval_cases e <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> simp [stp, org, go, U] at h ⊢ <;> omega
/-- if only steps of whole or partly cut coarse edges are cut, nothing but the edge itself is cut at its inner points -/
theorem loose_of_coarse (hd : d < 6) (h : ∀ s, C s → ∃ Y e, e < 6 ∧ s ∈ fine Y e) : Loose C X d := by
  intro r hr e he h1 h2 hm
  obtain ⟨Y, e', he', q⟩ := h _ hm
  have k := fine_onLine he' q
  clear hm q h
  rcases hr with rfl | rfl <;> interval_cases d <;> interval_cases e <;> first | exact absurd rfl h1 | exact absurd rfl h2 | (exfalso; simp [OnLine, stp, org, go, U] at k; done) | (exfalso; simp [OnLine, stp, org, go, U] at k; omega)
theorem nice_of_coarse (hd : d < 6) (h : ∀ s ∈ M, ∃ Y e, e < 6 ∧ s ∈ fine Y e) : Nice M X d := loose_of_coarse hd h
end KagomeFront.Win
#print axioms KagomeFront.Win.allowed_old_iff
#print axioms KagomeFront.Win.nice_of_coarse
