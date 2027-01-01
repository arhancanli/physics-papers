/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Cells

/-! # Windows under a motion of the lattice

`WinMove`: a motion of the fine lattice on points, steps and triangles; `WinMove.turn` (by 60 degrees), `WinMove.shift`, `WinMove.comp`.  **`WinMove.apart`**: `Apart` in the moved picture gives `Apart` in the old one.
So `apart_of_allowed`, which is in the frame of the lost edge, holds for every board. -/

namespace KagomeFront

open Win

/-- a motion of the fine lattice: `f` points, `c` nodes, `s` steps, `t` triangles; directions grow by `κ` -/
structure WinMove where
  f : ℤ × ℤ → ℤ × ℤ
  c : ℤ × ℤ → ℤ × ℤ
  s : Win.Step → Win.Step
  t : Tri → Tri
  κ : ℕ
  side : ∀ x T, x ∈ sides T → s x ∈ sides (t T)
  near : ∀ p d T, d < 6 → Near p d T → Near (f p) ((d + κ) % 6) (t T)
  step : ∀ p d, d < 6 → s (Win.stp p d) = Win.stp (f p) ((d + κ) % 6)
  org : ∀ X d r, d < 6 → f (Win.org X d r) = Win.org (c X) ((d + κ) % 6) r
  node : ∀ X d, d < 6 → c (X + U d) = c X + U ((d + κ) % 6)
  inj : ∀ x x', x.2 < 3 → x'.2 < 3 → s x = s x' → x = x'

namespace WinMove

variable (μ : WinMove)

def try_ (w : Try) : Try := (μ.f w.1, (w.2 + μ.κ) % 6)

theorem side_lt {x : Win.Step} {T : Tri} (h : x ∈ sides T) : x.2 < 3 := by
  obtain ⟨p, b⟩ := T
  cases b <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> norm_num

theorem stp_lt {p : ℤ × ℤ} {d : ℕ} (h : d < 6) : (Win.stp p d).2 < 3 := by
  unfold Win.stp; split_ifs <;> dsimp only <;> omega

theorem inWin {M M' : Set Win.Step} (hM : ∀ x, x.2 < 3 → μ.s x ∈ M' → x ∈ M) {p : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {T : Tri} (w : InWin M p d T) : InWin M' (μ.f p) ((d + μ.κ) % 6) (μ.t T) := by
  induction w with
  | seed T a b => exact .seed _ (μ.near _ _ _ d6 a) (by rw [← μ.step _ _ d6]; exact μ.side _ _ b)
  | pass T T' s _ a b c e ih => exact .pass _ _ (μ.s s) ih (μ.side _ _ a) (fun h => b (hM s (side_lt a) h)) (μ.side _ _ c) (μ.near _ _ _ d6 e)

/-- **`Apart` under a motion** -/
theorem apart {z z' : Cell} {w w' : Try} {E E' : Set Win.Step} (d6 : w.2 < 6) (d6' : w'.2 < 6) (hM : ∀ x, x.2 < 3 → μ.s x ∈ z'.M → x ∈ z.M) (hE : ∀ x, x.2 < 3 → μ.s x ∈ E' → x ∈ E)
    (A : z'.Apart (μ.try_ w) E' (μ.try_ w')) : z.Apart w E w' := by
  have a : ∀ T, T ∈ z.win w → μ.t T ∈ z'.win (μ.try_ w) := fun T h => μ.inWin hM d6 h
  have b : ∀ T, T ∈ (z.add E).win w' → μ.t T ∈ (z'.add E').win (μ.try_ w') := fun T h => μ.inWin (fun x x3 h => h.imp (hM x x3) (hE x x3)) d6' h
  exact ⟨fun T h1 h2 => A.1 _ (b T h1) (a T h2), fun T h1 T' h2 x x1 x2 =>
    (A.2 _ (b T h1) _ (a T' h2) (μ.s x) (μ.side _ _ x1) (μ.side _ _ x2)).imp (hM x (side_lt x1)) (hE x (side_lt x1))⟩

/-- **`Kept` under a motion** -/
theorem kept {z z' : Cell} {w : Try} {x : Win.Step} (d6 : w.2 < 6) (hM : ∀ x, x.2 < 3 → μ.s x ∈ z'.M → x ∈ z.M) (h : ∃ T, x ∈ sides T ∧ μ.t T ∉ z'.win (μ.try_ w)) : ∃ T, x ∈ sides T ∧ T ∉ z.win w := by
  obtain ⟨T, a, b⟩ := h
  exact ⟨T, a, fun c => b (μ.inWin hM d6 c)⟩

theorem fine_lt {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {x : Win.Step} (h : x ∈ fine X d) : x.2 < 3 := by
  simp only [fine, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact stp_lt d6

/-- the steps of an edge go to the steps of the moved edge -/
theorem fine_eq {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) : fine (μ.c X) ((d + μ.κ) % 6) = (fine X d).map μ.s := by
  change [_, _, _] = [_, _, _]
  rw [μ.step _ _ d6, μ.step _ _ d6, μ.step _ _ d6, μ.org _ _ _ d6, μ.org _ _ _ d6, μ.org _ _ _ d6]

theorem own_back {X : ℤ × ℤ} {d r : ℕ} (d6 : d < 6) : ∀ x, x.2 < 3 → μ.s x ∈ own (μ.c X) ((d + μ.κ) % 6) r → x ∈ own X d r := by
  intro x x3 h
  have h : μ.s x ∈ (fine (μ.c X) ((d + μ.κ) % 6)).take r := h
  rw [μ.fine_eq d6, ← List.map_take] at h
  obtain ⟨x', h1, h2⟩ := List.mem_map.1 h
  rw [← μ.inj x' x (fine_lt d6 (List.mem_of_mem_take h1)) x3 h2]
  exact h1

/-- the cell with the moved cut steps -/
def cell (z : Cell) : Cell := ⟨∅, {y | ∃ x ∈ z.M, x.2 < 3 ∧ μ.s x = y}⟩

theorem cell_back {z : Cell} : ∀ x, x.2 < 3 → μ.s x ∈ (μ.cell z).M → x ∈ z.M := by
  rintro x x3 ⟨x', h, x3', e⟩
  rw [← μ.inj x' x x3' x3 e]; exact h

/-- **`Allowed` in the frame of the lost edge gives `Apart` on the board**: `(Y, e)` is the lost edge, moved to `((0,0), 0)`, `j` the lost step, `(X, d)` the other edge, `M` steps that are cut in the moved picture -/
theorem apart_of_allowed {M : List Win.Step} {X Y : ℤ × ℤ} {d e j r : ℕ} (d6 : d < 6) (e6 : e < 6) (hY : μ.c Y = (0, 0)) (he : (e + μ.κ) % 6 = 0) (A : Allowed M j (μ.c X) ((d + μ.κ) % 6)) (hr : r < 3) {z : Cell}
    (hM : ∀ x ∈ M, x ∈ (μ.cell z).M) (hj : ∀ x ∈ (fine Y e).take j, x ∈ z.M) : z.Apart (Win.org Y e j, e) (own X d r) (Win.org X d r, d) := by
  refine μ.apart (w := (Win.org Y e j, e)) (w' := (Win.org X d r, d)) e6 d6 (z' := μ.cell z) (E' := own (μ.c X) ((d + μ.κ) % 6) r) μ.cell_back (μ.own_back d6) ?_
  have a := KagomeFront.apart_of_allowed (t := r) A hr (z := μ.cell z) hM (fun x hx => by
    rw [← hY, ← he, μ.fine_eq e6, ← List.map_take] at hx
    obtain ⟨x', h1, h2⟩ := List.mem_map.1 hx
    exact ⟨x', hj x' h1, fine_lt e6 (List.mem_of_mem_take h1), h2⟩)
  unfold try_
  dsimp only
  rw [μ.org _ _ _ e6, μ.org _ _ _ d6, hY, he]
  exact a

/-! ## The motions -/

def rot (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1 + p.2)
def rotS (x : Win.Step) : Win.Step := if x.2 = 0 then (rot x.1, 1) else if x.2 = 1 then (rot x.1, 2) else (((rot x.1).1 - 1, (rot x.1).2), 0)
def rotT (T : Tri) : Tri := if T.2 then (rot T.1, false) else (((rot T.1).1 - 1, (rot T.1).2), true)

theorem rot_go (p : ℤ × ℤ) (k : ℤ) : ∀ d < 6, rot (go p d k) = go (rot p) ((d + 1) % 6) k := by
  obtain ⟨x, y⟩ := p
  intro d d6
  interval_cases d <;> refine Prod.ext ?_ ?_ <;> simp [rot, go, U] <;> ring

theorem rot_star {p : ℤ × ℤ} {T : Tri} (h : T ∈ Win.star p) : rotT T ∈ Win.star (rot p) := by
  obtain ⟨x, y⟩ := p
  unfold Win.star at h ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [rotT, rot, Prod.mk.injEq] <;> norm_num <;> omega

theorem rot_patch : ∀ d < 6, ∀ T ∈ patch d, rotT T ∈ patch ((d + 1) % 6) := by
  intro d d6 T h
  obtain ⟨q, q1, q2⟩ := List.mem_flatMap.1 h
  have k := rot_star q2
  rw [rot_go _ _ _ (Nat.mod_lt _ (by norm_num)), rot_go _ _ _ d6, show rot (0, 0) = (0, 0) from rfl] at k
  exact List.mem_flatMap.2 ⟨q, q1, k⟩
theorem rot_U : ∀ d < 6, rot (U d) = U ((d + 1) % 6) := by decide

/-- by 60 degrees to the left -/
def turn : WinMove where
  f := rot
  c := rot
  s := rotS
  t := rotT
  κ := 1
  side := by
    rintro x ⟨⟨p, q⟩, o⟩ h
    cases o <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;>
      simp only [rotS, rotT, rot, sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] <;> norm_num <;> omega
  near := by
    rintro ⟨x, y⟩ d ⟨⟨p, q⟩, o⟩ d6 h
    have k := rot_patch d d6 _ h
    unfold Near
    convert k using 1
    cases o <;> simp [rotT, rot] <;> omega
  step := by
    rintro ⟨x, y⟩ d d6
    interval_cases d <;> simp [rotS, rot, Win.stp, go, U] <;> omega
  org := by
    rintro ⟨x, y⟩ d r d6
    interval_cases d <;> simp [rot, Win.org, go, U] <;> omega
  node := by
    intro X d d6
    rw [← rot_U d d6]
    refine Prod.ext ?_ ?_ <;> simp [rot] <;> ring
  inj := by
    rintro ⟨⟨x, y⟩, b⟩ ⟨⟨x', y'⟩, b'⟩ h h' e
    dsimp only at h h'
    interval_cases b <;> interval_cases b' <;> simp [rotS, rot] at e ⊢ <;> omega

/-- by the vector `v` of the coarse lattice -/
def shift (v : ℤ × ℤ) : WinMove where
  f p := (p.1 + 3 * v.1, p.2 + 3 * v.2)
  c X := X + v
  s x := ((x.1.1 + 3 * v.1, x.1.2 + 3 * v.2), x.2)
  t T := ((T.1.1 + 3 * v.1, T.1.2 + 3 * v.2), T.2)
  κ := 0
  side := by
    rintro ⟨⟨x, y⟩, b⟩ ⟨⟨p, q⟩, o⟩ h
    cases o <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h ⊢ <;> omega
  near := by
    rintro ⟨x, y⟩ d ⟨⟨p, q⟩, o⟩ d6 h
    unfold Near at h ⊢
    rw [Nat.add_zero, Nat.mod_eq_of_lt d6]
    convert h using 3 <;> dsimp only <;> ring
  step := by
    rintro ⟨x, y⟩ d d6
    rw [Nat.add_zero, Nat.mod_eq_of_lt d6]
    unfold Win.stp go
    split_ifs <;> simp <;> constructor <;> ring
  org := by
    rintro ⟨x, y⟩ d r d6
    rw [Nat.add_zero, Nat.mod_eq_of_lt d6]
    refine Prod.ext ?_ ?_ <;> simp [Win.org, go] <;> ring
  node := by
    intro X d d6
    rw [Nat.add_zero, Nat.mod_eq_of_lt d6]
    exact add_right_comm _ _ _
  inj := by
    rintro ⟨⟨x, y⟩, b⟩ ⟨⟨x', y'⟩, b'⟩ h h' e
    simp only [Prod.mk.injEq] at e ⊢
    omega

/-- first `μ`, then `ν` -/
def comp (μ ν : WinMove) (lt : ∀ x : Win.Step, x.2 < 3 → (μ.s x).2 < 3) : WinMove where
  f := ν.f ∘ μ.f
  c := ν.c ∘ μ.c
  s := ν.s ∘ μ.s
  t := ν.t ∘ μ.t
  κ := μ.κ + ν.κ
  side x T h := ν.side _ _ (μ.side _ _ h)
  near p d T d6 h := by
    have := ν.near _ _ _ (Nat.mod_lt _ (by norm_num)) (μ.near _ _ _ d6 h)
    rwa [Nat.mod_add_mod, Nat.add_assoc] at this
  step p d d6 := by
    change ν.s (μ.s _) = _
    rw [μ.step _ _ d6, ν.step _ _ (Nat.mod_lt _ (by norm_num)), Nat.mod_add_mod, Nat.add_assoc]; rfl
  org X d r d6 := by
    change ν.f (μ.f _) = _
    rw [μ.org _ _ _ d6, ν.org _ _ _ (Nat.mod_lt _ (by norm_num)), Nat.mod_add_mod, Nat.add_assoc]; rfl
  node X d d6 := by
    change ν.c (μ.c _) = ν.c (μ.c _) + _
    rw [μ.node _ _ d6, ν.node _ _ (Nat.mod_lt _ (by norm_num)), Nat.mod_add_mod, Nat.add_assoc]
  inj x x' h h' e := μ.inj _ _ h h' (ν.inj _ _ (lt x h) (lt x' h') e)

end WinMove

end KagomeFront

#print axioms KagomeFront.WinMove.apart_of_allowed
#print axioms KagomeFront.WinMove.turn
#print axioms KagomeFront.WinMove.shift
