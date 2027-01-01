/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FailOver
import KagomeFront.FarFront

/-! # `Goes.begin_`: the first `lam` coarse edges of a try (Section 9 (a) of the text)

`rowSteps`: the `3 lam` steps of the row.  For a start board `B` (`Bare`), whose row lies in the region: `clear_row`, `opn_row`: the premises of Lemma 5.1 for every step; **`run_row`**: so they are a `Run` of the model (what stays: `num`, a number below 1 for each window, and `away`);
**`fits_row`**: after them the state fits the board `B.go lam`; **`lose_row`**: after a loss it fits every start that is at least 5 rows higher and as wide as the region. -/

namespace KagomeFront

open Win

def Board.rowStep (B : Board) (i : ℕ) : Try := (org (B.Γ.p (B.o + i / 3)) 0 (i % 3), 0)
def Board.rowSteps (B : Board) (i : ℕ) : List Try := (List.range i).map B.rowStep

variable {B : Board} {z : Cell} {Ω : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {lam : ℕ}

theorem not_right_node {j : ℕ} (hj : j ≤ B.n) : ¬ B.Right (B.Γ.p j) := fun ⟨_, _, _, M, _, F⟩ => F.off M F.lt le_rfl j hj F.ends.symm

theorem row_pt (D0 : ∀ k, B.Γ.D k = 0) {i : ℕ} (hi : B.o + i / 3 ≤ B.n) : (B.rowStep i).1 = (3 * ((B.Γ.p 0).1 + B.o) + i, 3 * (B.Γ.p 0).2) := by
  have o1 : (B.rowStep i).1.1 = 3 * (B.Γ.p (B.o + i / 3)).1 + ((i % 3 : ℕ) : ℤ) * 1 := rfl
  have o2 : (B.rowStep i).1.2 = 3 * (B.Γ.p (B.o + i / 3)).2 + ((i % 3 : ℕ) : ℤ) * 0 := rfl
  rw [bare_node D0 _ hi] at o1 o2
  simp only at o1 o2
  refine Prod.ext ?_ ?_
  · rw [o1]; push_cast; (try simp only); omega
  · rw [o2]; simp only; omega

theorem stp0 (p : ℤ × ℤ) : Win.stp p 0 = (p, 0) := by simp [Win.stp]

theorem mem_row {k : ℕ} (k1 : B.o ≤ k) (k2 : k < B.o + lam) {s : Win.Step} (h : s ∈ fine (B.Γ.p k) 0) : ∃ v ∈ B.rowSteps (3 * lam), s = Win.stp v.1 v.2 := by
  have key : ∀ r, r < 3 → s = Win.stp (org (B.Γ.p k) 0 r) 0 → ∃ v ∈ B.rowSteps (3 * lam), s = Win.stp v.1 v.2 := fun r hr e => by
    refine ⟨B.rowStep (3 * (k - B.o) + r), List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    rw [e]; unfold Board.rowStep
    rw [show (3 * (k - B.o) + r) / 3 = k - B.o by omega, show (3 * (k - B.o) + r) % 3 = r by omega, show B.o + (k - B.o) = k by omega]
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h
  exacts [key 0 (by omega) h, key 1 (by omega) h, key 2 (by omega) h]

theorem row_mem {i : ℕ} {v : Try} (h : v ∈ B.rowSteps i) : ∃ j, j < i ∧ v = B.rowStep j ∧ Win.stp v.1 v.2 ∈ fine (B.Γ.p (B.o + j / 3)) 0 := by
  obtain ⟨j, j1, rfl⟩ := List.mem_map.1 h
  refine ⟨j, List.mem_range.1 j1, rfl, ?_⟩
  have t3 : j % 3 < 3 := Nat.mod_lt _ (by decide)
  unfold Board.rowStep
  generalize j % 3 = r at t3
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false]
  interval_cases r <;> simp

/-- a step of a row belongs to one coarse edge, in its two directions -/
theorem fine_row {X X' : ℤ × ℤ} {r d : ℕ} (hr : r < 3) (hd : d < 6) (h : Win.stp (org X 0 r) 0 ∈ fine X' d) : X' = X ∧ d = 0 ∨ X' = X + U 0 ∧ d = 3 := by
  obtain ⟨a, b⟩ := X
  obtain ⟨a', b'⟩ := X'
  interval_cases r <;> interval_cases d <;> simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with h | h | h <;> simp [Win.stp, org, go, U, Prod.ext_iff] at h <;>
    first
    | exact Or.inl ⟨Prod.ext (by simp only; omega) (by simp only; omega), rfl⟩
    | exact Or.inr ⟨Prod.ext (by simp [U]; omega) (by simp [U]; omega), rfl⟩

section start

variable (D0 : ∀ k, B.Γ.D k = 0) (F : FitsIn Ω K₀ B z) (hn : B.o + lam < B.n) (hΩ : ∀ k, B.o ≤ k → k ≤ B.o + lam → B.Γ.p k ∈ Ω)
include D0 F hn hΩ

theorem clear_row {i : ℕ} (hi : i < 3 * lam) : (z.cuts (B.rowSteps i)).Clear (B.rowStep i) := by
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have nx : B.Γ.p (B.o + i / 3) + U 0 = B.Γ.p (B.o + i / 3 + 1) := by rw [B.Γ.step _ (by omega), D0]; rfl
  refine (F.clear (B.Γ.p (B.o + i / 3)) 0 ⟨B.o + i / 3, by omega, by omega, by rw [D0]; rfl, Or.inl rfl⟩ (hΩ _ (by omega) (by omega)) (by rw [nx]; exact hΩ _ (by omega) (by omega)) (i % 3) t3).mono (Cell.cuts_U _ _) fun s hs => (Cell.mem_cuts _ _).2 ?_
  rcases hs with hs | hs
  · exact Or.inl hs
  · obtain ⟨r, r1, r2⟩ := fine_take t3 hs
    refine Or.inr ⟨B.rowStep (3 * (i / 3) + r), List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩, ?_⟩
    rw [r2]; unfold Board.rowStep
    rw [show (3 * (i / 3) + r) / 3 = i / 3 by omega, show (3 * (i / 3) + r) % 3 = r by omega]

theorem opn_row (ao : B.a = B.o) (hK : ∀ e ∈ K₀, e.2 ≠ 0) {i : ℕ} (hi : i < 3 * lam) : Win.stp (B.rowStep i).1 (B.rowStep i).2 ∉ (z.cuts (B.rowSteps i)).M := fun h => by
  have t3 : i % 3 < 3 := Nat.mod_lt _ (by decide)
  have nx : B.Γ.p (B.o + i / 3) + U 0 = B.Γ.p (B.o + i / 3 + 1) := by rw [B.Γ.step _ (by omega), D0]; rfl
  rcases (Cell.mem_cuts _ _).1 h with h | ⟨v, v1, v2⟩
  · have mem : Win.stp (B.rowStep i).1 (B.rowStep i).2 ∈ fine (B.Γ.p (B.o + i / 3)) 0 := by
      obtain ⟨j, j1, j2, j3⟩ := row_mem (B := B) (i := i + 1) (v := B.rowStep i) (List.mem_map.2 ⟨i, List.mem_range.2 (by omega), rfl⟩)
      have := congrArg (fun w => w.1.1) j2
      try simp only at this
      rw [row_pt D0 (by omega), row_pt D0 (by omega)] at this
      obtain rfl : j = i := by simp only at this; omega
      exact j3
    rcases F.only _ 0 (by norm_num) (hΩ _ (by omega) (by omega)) (by rw [nx]; exact hΩ _ (by omega) (by omega)) _ mem h with ⟨k, k1, k2, -⟩ | k | ⟨X, d, d6, e, -, b⟩
    · omega
    · exact hK _ k (by change (Win.stp _ 0).2 = 0; rw [stp0])
    · rcases fine_row t3 d6 e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [nx] at b; exact not_right_node (by omega) b
      · rw [add_assoc, show U 0 + U 3 = 0 from rfl, add_zero] at b; exact not_right_node (by omega) b
  · obtain ⟨j, j1, rfl, -⟩ := row_mem v1
    have v2 : Win.stp (B.rowStep i).1 0 = Win.stp (B.rowStep j).1 0 := v2
    rw [stp0, stp0, row_pt D0 (by omega), row_pt D0 (by omega)] at v2
    have := congrArg (fun w => w.1.1) v2
    simp only at this; omega

/-- **the first `lam` edges are a `Run` of the model** -/
theorem run_row {m : Model} (ao : B.a = B.o) (hK : ∀ e ∈ K₀, e.2 ≠ 0) {fs : List ℝ} (hf : fs.length = 3 * lam) (away : ∀ i, i < 3 * lam → ∀ T ∈ (z.cuts (B.rowSteps i)).win (B.rowStep i), m.e₀ ∉ sides T)
    (num : ∀ i (h : i < fs.length), m.Num (z.cuts (B.rowSteps i)) (B.rowStep i) fs[i]) : m.ens.Run z (B.rowSteps (3 * lam)) fs (z.losts (B.rowSteps (3 * lam))) (z.cuts (B.rowSteps (3 * lam))) := by
  refine Model.run m _ _ z (by simp [Board.rowSteps, hf]) fun i h1 h2 => ?_
  have hi : i < 3 * lam := by rwa [hf] at h2
  have tk : (B.rowSteps (3 * lam)).take i = B.rowSteps i := by unfold Board.rowSteps; rw [← List.map_take, List.take_range, min_eq_left hi.le]
  have gt : (B.rowSteps (3 * lam))[i] = B.rowStep i := by simp [Board.rowSteps]
  rw [tk, gt]
  exact ⟨⟨clear_row D0 F hn hΩ hi, opn_row D0 F hn hΩ ao hK hi, away i hi⟩, num i h2⟩

/-- **after them the state fits the board that is `lam` edges on** -/
theorem fits_row (l1 : 1 ≤ lam) : FitsIn Ω K₀ (B.go lam hn) (z.cuts (B.rowSteps (3 * lam))) := by
  refine ⟨fun s k => (Cell.mem_cuts _ _).2 ?_, fun X d d6 o1 o2 s hf hs => ?_, fun _ _ e => ?_, fun X d p o1 o2 => (F.clear X d (plans_go p) o1 o2).cuts _, fun X d d6 o1 o2 q => ?_⟩
  · obtain ⟨k, k1, k2, e⟩ := k
    have k2 : k < B.o + lam := k2
    have e : s ∈ fine (B.Γ.p k) (dir6 (B.Γ.D k)) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ s ∈ fine (B.Γ.p (k + 1)) (dir6 (B.Γ.D k)) := e
    rcases Nat.lt_or_ge k B.o with c | c
    · exact Or.inl (F.chain s ⟨k, k1, c, e⟩)
    · rcases e with e | ⟨e, -⟩
      · rw [D0] at e; exact Or.inr (mem_row c k2 e)
      · exact absurd ((D0 _).trans (D0 _).symm) e
  · rcases (Cell.mem_cuts _ _).1 hs with q | ⟨v, v1, rfl⟩
    · rcases F.only X d d6 o1 o2 s hf q with q | q | q
      exacts [Or.inl (chain_go q), Or.inr (Or.inl q), Or.inr (Or.inr (given_go l1 q))]
    · obtain ⟨j, j1, -, e⟩ := row_mem v1
      exact Or.inl ⟨B.o + j / 3, by have := B.a_le; change B.a ≤ _; omega, by change _ < B.o + lam; omega, Or.inl (by change _ ∈ fine (B.Γ.p (B.o + j / 3)) (dir6 (B.Γ.D (B.o + j / 3))); rw [D0]; exact e)⟩
  · have e : B.Γ.D _ = B.Γ.D _ + 2 := e
    rw [D0, D0] at e; norm_num at e
  · have q' : ¬ z.Open X d := fun k => q (k.cuts _)
    rcases F.right X d d6 o1 o2 q' with k | k | k
    exacts [Or.inl (right_go k), Or.inr (Or.inl (right_go k)), Or.inr (Or.inr (edge_go k))]

end start

theorem win_rows {y : Cell} {p : ℤ × ℤ} {d : ℕ} (hd : d < 6) {T : Tri} (h : T ∈ y.win (p, d)) : p.2 - 6 ≤ T.1.2 ∧ T.1.2 ≤ p.2 + 6 := by
  have h : InWin y.M p d T := h
  have n : Near p d T := by cases h <;> assumption
  obtain ⟨-, -, q3, -, -, q6⟩ := patch_small d hd _ n
  simp only at q3 q6
  omega

/-- windows that are five rows higher do not touch a cell lost in the row -/
theorem apart_rows (D0 : ∀ k, B.Γ.D k = 0) {y : Cell} {i : ℕ} (hi : B.o + i / 3 ≤ B.n) {X : ℤ × ℤ} {d : ℕ} (hd : d < 6) (h1 : (B.Γ.p 0).2 + 5 ≤ X.2) (h2 : (B.Γ.p 0).2 + 5 ≤ (X + U d).2) {j : ℕ} (hj : j < 3) : y.Apart (B.rowStep i) (own X d j) (org X d j, d) := by
  have a : ∀ T ∈ (y.add (own X d j)).win (org X d j, d), 3 * (B.Γ.p 0).2 + 9 ≤ T.1.2 := fun T hT => by
    have h := (win_rows hd hT).1
    have o2 : (org X d j).2 = 3 * X.2 + (j : ℤ) * (U d).2 := rfl
    have h2 : (B.Γ.p 0).2 + 5 ≤ X.2 + (U d).2 := h2
    rw [o2] at h
    interval_cases j <;> push_cast at h <;> omega
  have b : ∀ T ∈ y.win (B.rowStep i), T.1.2 ≤ 3 * (B.Γ.p 0).2 + 6 := fun T hT => by
    have h := (win_rows (p := (B.rowStep i).1) (d := 0) (by norm_num) hT).2
    rw [row_pt D0 hi] at h; exact h
  refine ⟨fun T h1 h2 => ?_, fun T h1 T' h2 s s1 s2 => ?_⟩
  · have := a T h1; have := b T h2; omega
  · have := a T h1; have := b T' h2
    have e : T.1.2 ≤ T'.1.2 + 1 := by
      rcases sides_at s1 with b1 | b1 | b1 <;> rcases sides_at s2 with b2 | b2 | b2 <;> rw [b1] at b2 <;> have e2 := congrArg Prod.snd b2 <;> (try simp only at e2) <;> omega
    omega

/-- **after a loss in the row the state fits every start that lies at least five rows higher**, if its board is as wide as the region -/
theorem lose_row (b : Bare B) (F : FitsIn Ω K₀ B z) (hn : B.o + lam < B.n) (hΩ : ∀ k, B.o ≤ k → k ≤ B.o + lam → B.Γ.p k ∈ Ω) {t : Board} (bt : Bare t) (H : UnderRow B t) (up : (B.Γ.p 0).2 + 5 ≤ (t.Γ.p t.a).2)
    (wide : ∀ v ∈ Ω, (t.Γ.p 0).1 ≤ v.1 ∧ v.1 ≤ (t.Γ.p t.n).1) {i : ℕ} (hi : i < 3 * lam) : FitsIn Ω K₀ t ((z.cuts (B.rowSteps i)).lose (B.rowStep i)) := by
  have D0 := b.2.2
  have G := over_fail (Ω := Ω) bt H
  have on := t.o_lt
  have old : ∀ s ∈ z.M, s ∈ (z.cuts (B.rowSteps i)).M := fun s hs => (Cell.mem_cuts _ _).2 (Or.inl hs)
  have rt : ∀ v ∈ Ω, v.2 < (t.Γ.p t.a).2 → t.Right v := fun v hv h => right_bare bt.2.2 h (wide v hv).1 (wide v hv).2
  have rn : ∀ k, B.o ≤ k → k ≤ B.o + lam → t.Right (B.Γ.p k) := fun k k1 k2 => rt _ (hΩ k k1 k2) (by rw [bare_node D0 k (by omega)]; (try simp only); omega)
  refine ⟨fun s k => ?_, fun X d d6 o1 o2 s hf hs => ?_, fun _ _ e => ?_, fun X d p o1 o2 => ?_, fun X d d6 o1 o2 q => ?_⟩
  · obtain ⟨k, k1, k2, -⟩ := k; have := bt.2.1; omega
  · rcases (Cell.mem_cuts _ _).1 hs.1 with q | ⟨v, v1, rfl⟩
    · rcases F.only X d d6 o1 o2 s hf q with q | q | q
      · exact (G.only X d d6 o1 o2 s hf (Or.inl q)).imp id Or.inr
      · exact Or.inr (Or.inl q)
      · exact (G.only X d d6 o1 o2 s hf (Or.inr q)).imp id Or.inr
    · obtain ⟨j, j1, -, e⟩ := row_mem v1
      have nx : B.Γ.p (B.o + j / 3) + U 0 = B.Γ.p (B.o + j / 3 + 1) := by rw [B.Γ.step _ (by omega), D0]; rfl
      exact Or.inr (Or.inr ⟨_, 0, by norm_num, e, Or.inl (rn _ (by omega) (by omega)), by rw [nx]; exact rn _ (by omega) (by omega)⟩)
  · rw [bt.2.2, bt.2.2] at e; norm_num at e
  · have d6 : d < 6 := by obtain ⟨k, -, -, e, -⟩ := p; rw [e]; exact dir6_lt _
    obtain ⟨n1, n2, n3⟩ := G.new X d p o1 o2
    have op : z.Open X d := by
      by_contra q
      rcases F.right X d d6 o1 o2 q with k | k | k
      exacts [n1 k, n2 k, n3 k]
    obtain ⟨k, k1, k2, rfl, e⟩ := p
    obtain rfl : X = t.Γ.p k := by
      rcases e with e | ⟨-, e, -⟩
      · exact e
      · exact absurd ((bt.2.2 _).trans (bt.2.2 _).symm) e
    have r0 : (t.Γ.p k).2 = (t.Γ.p t.a).2 := by rw [bare_node bt.2.2 k k2.le, bare_node bt.2.2 t.a (by have := t.a_le; omega)]
    have r1 : (t.Γ.p k + U (dir6 (t.Γ.D k))).2 = (t.Γ.p k).2 := by rw [bt.2.2, ← u_dir6]; exact add_zero _
    exact op.lose (Cell.cuts_U _ _) old fun j hj => apart_rows D0 (by omega) d6 (by omega) (by omega) hj
  · by_contra c
    push_neg at c
    obtain ⟨c1, c2, c3⟩ := c
    have h1 : (t.Γ.p t.a).2 ≤ X.2 := by by_contra h; exact c1 (rt _ o1 (by omega))
    have h2 : (t.Γ.p t.a).2 ≤ (X + U d).2 := by by_contra h; exact c2 (rt _ o2 (by omega))
    have op : z.Open X d := by
      by_contra q
      rcases G.other X d d6 o1 o2 (F.right X d d6 o1 o2 q) with k | k | k
      exacts [c1 k, c2 k, c3 k]
    exact q (op.lose (Cell.cuts_U _ _) old fun j hj => apart_rows D0 (by omega) d6 (by omega) (by omega) hj)

end KagomeFront

#print axioms KagomeFront.run_row
#print axioms KagomeFront.fits_row
#print axioms KagomeFront.lose_row
