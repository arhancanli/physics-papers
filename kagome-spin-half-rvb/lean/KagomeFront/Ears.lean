/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Certificate
import Mathlib.Data.List.Permutation
/-! # The second hypothesis about the model: windows outside the seven (Lemma 9.2 of the text)
At the start on `K'` and where the walk closes at `K'` the window depends on the cut coarse edges at both ends of the tried edge.  `wide A B j`: the step `j` of an edge with the cut coarse edges `A` at its begin `O` and `B` at its end `O_1`
(directions relative to the edge).  `Ears`: each of these windows has some `f < 1` (31 x 32 x 3 = 2976 choices; programs and the positivity of ears, not proved in Lean).  `ears_uniform`: then ONE number `f₁ < 1` serves for all, and it
may be taken above the seven numbers.  `model_two`: the model with the coins of the table and the coin `f₁`.  `pow_le_prod`, `start_close`: the constants `ps = (1 - f₁)^(3 lam)`, `pc = (1 - f₁)^6` of the circuit are positive. -/
namespace KagomeFront
open Win
/-- the steps that are cut for the step `j` of an edge in the direction `d`; `p`: the begin of the tried step -/
def wide (A B : List ℕ) (j : ℕ) (p : ℤ × ℤ) (d : ℕ) : List Win.Step :=
  ray p ((d + 3) % 6) j ++ (A.flatMap fun a => ray (Win.go p ((d + 3) % 6) j) ((d + a) % 6) 3) ++ B.flatMap fun b => ray (Win.go p d (3 - (j : ℤ))) ((d + b) % 6) 3
/-- something is cut at `O`; the edge itself is in neither list -/
def WideOK (A B : List ℕ) (j : ℕ) : Prop := A ∈ [1, 2, 3, 4, 5].sublists ∧ A ≠ [] ∧ B ∈ [0, 1, 2, 4, 5].sublists ∧ j < 3
/-- `X` is the list of the triangles of this window -/
def IsWide (A B : List ℕ) (j : ℕ) (X : List Tri) : Prop := X.Nodup ∧ ∀ T, T ∈ X ↔ InWin {s | s ∈ wide A B j (0, 0) 0} (0, 0) 0 T
open Classical in
/-- the certificate of one such window with the number `f` -/
def WideCert (A B : List ℕ) (j : ℕ) (X : List Tri) (f : ℝ) : Prop := Cert (form X (wide A B j (0, 0) 0) (wide A B j (0, 0) 0)) (form X (wide A B j (0, 0) 0) (Win.stp (0, 0) 0 :: wide A B j (0, 0) 0)) f
/-- **`Ears`** (Lemma 9.2 of the text; a theorem, `Ear.ears` in EarsDone.lean): every window with something cut at `O` has an `f < 1` -/
def Ears : Prop := ∀ A B j, WideOK A B j → ∀ X, IsWide A B j X → ∃ f, f < 1 ∧ WideCert A B j X f
/-- the same with one number -/
def EarsAt (f₁ : ℝ) : Prop := ∀ A B j, WideOK A B j → ∀ X, IsWide A B j X → WideCert A B j X f₁
theorem Cert.mono {n : Type} [Fintype n] {P W : n → n → ℝ} {f f' : ℝ} (c : Cert P W f) (h : f ≤ f') : Cert P W f' := by
  obtain ⟨lo, hi, a, b, e, g1, g2⟩ := c
  exact ⟨lo, hi, a, b, e.trans h, g1, g2⟩
theorem uniform {ι : Type*} (P : ι → ℝ → Prop) (mono : ∀ i f f', f ≤ f' → P i f → P i f') {m : ℝ} (hm : m < 1) : ∀ L : List ι, (∀ i ∈ L, ∃ f, f < 1 ∧ P i f) → ∃ f, m ≤ f ∧ f < 1 ∧ ∀ i ∈ L, P i f
  | [], _ => ⟨m, le_rfl, hm, by simp⟩
  | i :: L, h => by
    obtain ⟨f, a, b, c⟩ := uniform P mono hm L fun k hk => h k (List.mem_cons_of_mem _ hk)
    obtain ⟨g, g1, g2⟩ := h i List.mem_cons_self
    refine ⟨max f g, a.trans (le_max_left _ _), max_lt b g1, fun k hk => ?_⟩
    rcases List.mem_cons.1 hk with rfl | hk
    · exact mono _ _ _ (le_max_right _ _) g2
    · exact mono _ _ _ (le_max_left _ _) (c k hk)
/-- a list without repetition of elements of `P` is one of finitely many -/
theorem mem_lists {α : Type*} [DecidableEq α] (P X : List α) (h : X.Nodup) (s : ∀ T ∈ X, T ∈ P) : X ∈ P.dedup.sublists.flatMap List.permutations := by
  refine List.mem_flatMap.2 ⟨P.dedup.filter (· ∈ X), List.mem_sublists.2 List.filter_sublist, List.mem_permutations.2 ?_⟩
  refine (List.perm_ext_iff_of_nodup h ((List.nodup_dedup P).filter _)).2 fun T => ?_
  simp only [List.mem_filter, List.mem_dedup, decide_eq_true_eq]
  exact ⟨fun k => ⟨s T k, k⟩, fun k => k.2⟩
theorem InWin.near {M : Set Win.Step} {p : ℤ × ℤ} {d : ℕ} {T : Tri} (w : InWin M p d T) : Near p d T := by
  cases w with
  | seed T a b => exact a
  | pass T T' s _ a b c e => exact e
/-- **one number `f₁ < 1` for all windows**, and it may be taken above any `m < 1`, so above the seven numbers of the table -/
theorem ears_uniform (h : Ears) {m : ℝ} (hm : m < 1) : ∃ f₁, m ≤ f₁ ∧ f₁ < 1 ∧ EarsAt f₁ := by
  classical
  obtain ⟨f, a, b, c⟩ := uniform (ι := List ℕ × List ℕ × ℕ × List Tri) (fun i f => WideOK i.1 i.2.1 i.2.2.1 → IsWide i.1 i.2.1 i.2.2.1 i.2.2.2 → WideCert i.1 i.2.1 i.2.2.1 i.2.2.2 f)
    (fun i f f' e k h1 h2 => Cert.mono (k h1 h2) e) hm
    ([1, 2, 3, 4, 5].sublists.flatMap fun A => [0, 1, 2, 4, 5].sublists.flatMap fun B => (List.range 3).flatMap fun j => ((patch 0).dedup.sublists.flatMap List.permutations).map fun X => (A, B, j, X))
    (fun i _ => by
      by_cases k : WideOK i.1 i.2.1 i.2.2.1 ∧ IsWide i.1 i.2.1 i.2.2.1 i.2.2.2
      · obtain ⟨f, f1, f2⟩ := h _ _ _ k.1 _ k.2
        exact ⟨f, f1, fun _ _ => f2⟩
      · exact ⟨0, one_pos, fun k1 k2 => absurd ⟨k1, k2⟩ k⟩)
  refine ⟨f, a, b, fun A B j ok X hX => c (A, B, j, X) ?_ ok hX⟩
  refine List.mem_flatMap.2 ⟨A, ok.1, List.mem_flatMap.2 ⟨B, ok.2.2.1, List.mem_flatMap.2 ⟨j, List.mem_range.2 ok.2.2.2, List.mem_map.2 ⟨X, mem_lists _ _ hX.1 fun T hT => ?_, rfl⟩⟩⟩⟩
  have k := ((hX.2 T).1 hT).near
  unfold Near at k
  simpa using k
theorem seven_le (k : ℕ) : seven k ≤ 434 / 10000 := by unfold seven; split_ifs <;> norm_num
/-- the state looks like this window near `w`: these steps are cut, and no other step between two triangles of the patch -/
def LooksWide (A B : List ℕ) (j : ℕ) (z : Cell) (w : Try) : Prop := WideOK A B j ∧ (∀ s ∈ wide A B j w.1 w.2, s ∈ z.M) ∧
  ∀ s ∈ z.M, (∃ T T', T ≠ T' ∧ Near w.1 w.2 T ∧ Near w.1 w.2 T' ∧ s ∈ sides T ∧ s ∈ sides T') → s ∈ wide A B j w.1 w.2
open Classical in
/-- Lemma 3.1 for these windows (paper only; no numbers) -/
def LocalWide (e₀ : Win.Step) (R : Cell → Set ℝ) : Prop := ∀ z w A B j, z.Free e₀ w → LooksWide A B j z w →
  ∃ X, IsWide A B j X ∧ Local R z w (form X (wide A B j (0, 0) 0) (wide A B j (0, 0) 0)) (form X (wide A B j (0, 0) 0) (Win.stp (0, 0) 0 :: wide A B j (0, 0) 0))
/-- **Lemma 5.1 from both hypotheses**: the coin of a try is the number of the table, or `f₁` -/
noncomputable def model_two {e₀ : Win.Step} {R : Cell → Set ℝ} (L : LocalModel e₀ R) (C : Certificate) (L' : LocalWide e₀ R) {f₁ : ℝ} (h0 : 0 < f₁) (h1 : f₁ < 1) (E : EarsAt f₁) : Model where
  e₀ := e₀
  R := R
  Num z w f := (∃ k, Looks k z w ∧ f = seven k) ∨ ((∃ A B j, LooksWide A B j z w) ∧ f = f₁)
  num z w f h := by
    rcases h with ⟨k, -, rfl⟩ | ⟨-, rfl⟩
    · exact ⟨(seven_pos k).1.le, (seven_pos k).2.le⟩
    · exact ⟨h0.le, h1.le⟩
  split z w f F h x hx := by
    rcases h with ⟨k, l, rfl⟩ | ⟨⟨A, B, j, l⟩, rfl⟩
    · exact (model_of_certificate L C).split z w _ F ⟨k, l, rfl⟩ x hx
    · classical
      obtain ⟨X, i, loc⟩ := L' z w A B j F l
      obtain ⟨φ, ψ, a, b, e, g1, g2⟩ := loc x hx
      obtain ⟨w0, σ, s1, s2, s3⟩ := step_split (E A B j l.1 X i) h0 h1 φ ψ a b
      exact ⟨_, g1 w0, _, g2 σ s1 s2, e.trans s3⟩
/-- tries with coins at most `f₁` all succeed with a probability of at least `(1 - f₁)^n` -/
theorem pow_le_prod {f₁ : ℝ} (h1 : f₁ ≤ 1) : ∀ fs : List ℝ, (∀ f ∈ fs, f ≤ f₁) → (1 - f₁) ^ fs.length ≤ (fs.map fun f => 1 - f).prod
  | [], _ => by simp
  | f :: fs, h => by
    have a := pow_le_prod h1 fs fun k hk => h k (List.mem_cons_of_mem _ hk)
    have b := h f List.mem_cons_self
    have c : 0 ≤ (1 - f₁) ^ fs.length := pow_nonneg (by linarith) _
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    exact mul_le_mul (by linarith) a c (by linarith)
/-- **how the second hypothesis enters the constants**: `ps = (1 - f₁)^(3 lam)` for the first `lam` coarse edges, `pc = (1 - f₁)^6` for a unit that closes; both are in `(0, 1]`, and `f₁` does not depend on `lam` or on the depth -/
theorem start_close (h : Ears) : ∃ f₁, 0 < f₁ ∧ f₁ < 1 ∧ (∀ k, seven k ≤ f₁) ∧ EarsAt f₁ ∧ (∀ lam : ℕ, 0 < (1 - f₁) ^ (3 * lam) ∧ (1 - f₁) ^ (3 * lam) ≤ 1) ∧ 0 < (1 - f₁) ^ 6 ∧ (1 - f₁) ^ 6 ≤ 1 := by
  obtain ⟨f₁, a, b, c⟩ := ears_uniform h (m := 434 / 10000) (by norm_num)
  have p : 0 < f₁ := lt_of_lt_of_le (by norm_num) a
  exact ⟨f₁, p, b, fun k => (seven_le k).trans a, c, fun lam => ⟨pow_pos (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩, pow_pos (by linarith) _, pow_le_one₀ (by linarith) (by linarith)⟩
end KagomeFront
#print axioms KagomeFront.model_two
#print axioms KagomeFront.start_close
