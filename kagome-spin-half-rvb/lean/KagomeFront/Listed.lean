/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Fast

/-! # The list of the plans of the programs

One plan is one number; its decimal digits in pairs, read from the right:
last (1: ends on the target line), long (0: no long ray; `a + 1`: the ray number `a = 0, 1, ...` of `F` is long), `x + 50`, `y + 50` of the start, first direction `+ 50`,
number of rays of `F`, their lengths, then the lengths of the rays of `N`.
`passes` is the finite test.  For a plan with a long ray it contains the conditions of `stretch`; then the plan stands for all plans with both rays longer by `q`. -/

namespace KagomeFront

structure Item where
  last : Bool
  long : ℕ
  P : ℤ × ℤ
  d : ℤ
  F : List ℕ
  N : List ℕ

def pairs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, c => if c = 0 then [] else c % 100 :: pairs k (c / 100)

def decode (c : ℕ) : Item :=
  match pairs 40 c with
  | l :: a :: x :: y :: d :: n :: r => ⟨l == 1, a, ((x : ℤ) - 50, (y : ℤ) - 50), (d : ℤ) - 50, r.take n, r.drop n⟩
  | _ => ⟨false, 0, (0, 0), 0, [], []⟩

/-- the ray number `a` of `F` and the ray of `N` with the same direction are long -/
def longB (P : ℤ × ℤ) (d : ℤ) (F N : List ℕ) (a : ℕ) : Bool :=
  let j := (d + a).toNat
  let e : ℤ := -a
  let S := advance (e + 1) (rayStart (0, 0) 0 (F.take (a + 1)) (a + 1))
  decide (0 ≤ d + a) && decide (a < F.length) && decide (j < N.length) && decide (F.length ≤ a + 2) && decide (N.length ≤ j + 2) &&
  decide (1 ≤ F.getD a 0) && decide (1 ≤ N.getD j 0) && (List.range (j + 1)).all (fun k => decide (advance (e + 1) (rayStart P d (N.take j) k) < S)) &&
  decide (S ≤ advance (e + 1) (rayStart P d (N.take (j + 1)) (j + 1)))

/-- The plan starts at most three steps before the target line (and this stays so when the long ray becomes longer, because this ray is parallel to the target line).
Such a picture is void: all nodes of the chain are at least eight steps before the target line.  The programs treat some of them. -/
def Item.void (i : Item) : Bool :=
  let g : ℤ := 1 - i.F.length
  i.last && i.F.all (fun l => Nat.ble 1 l) && (i.long == 0 || i.long + 1 == i.F.length) && decide (1 ≤ i.F.length) &&
    decide (advance g (lastNode (0, 0) (dirs 0 i.F)) ≤ advance g i.P + 3)

def Item.passes (i : Item) : Bool :=
  fastFits i.last i.F i.P i.d i.N && (i.long == 0 || longB i.P i.d i.F i.N (i.long - 1))

/-- the ray number `k` longer by `q` -/
def raise (k q : ℕ) (l : List ℕ) : List ℕ := l.take k ++ (l.getD k 0 + q) :: l.drop (k + 1)

theorem raise_zero {k : ℕ} {l : List ℕ} (h : k < l.length) : raise k 0 l = l := by
  unfold raise
  rw [List.getD_eq_getElem _ _ h, add_zero, ← List.drop_eq_getElem_cons h, List.take_append_drop]

theorem dirs_append : ∀ (a b : List ℕ) (d : ℤ), dirs d (a ++ b) = dirs d a ++ dirs (d - a.length) b
  | [], b, d => by simp [dirs]
  | l :: a, b, d => by
    simp only [List.cons_append, dirs, dirs_append a b (d - 1), List.append_assoc, List.length_cons]
    congr 3
    push_cast; ring

theorem dirs_gt : ∀ (a : List ℕ) (d : ℤ) (t : ℕ), t < (dirs d a).length → d - a.length < (dirs d a).getD t 0
  | [], _, _, h => by simp [dirs] at h
  | l :: a, d, t, h => by
    simp only [dirs, List.length_cons] at h ⊢
    rcases Nat.lt_or_ge t l with h' | h'
    · rw [getD_left _ _ (by simpa using h'), getD_replicate' d h']; push_cast; omega
    · obtain ⟨s, rfl⟩ : ∃ s, t = l + s := ⟨t - l, by omega⟩
      have e := getD_right (List.replicate l d) (dirs (d - 1) a) s
      rw [List.length_replicate] at e
      rw [e]
      have := dirs_gt a (d - 1) s (by simp at h; omega)
      push_cast; omega

theorem dirs_short {l : List ℕ} (h : l.length ≤ 1) (e : ℤ) (j : ℕ) (hj : j < (dirs e l).length) : (dirs e l).getD j 0 = e := by
  match l, h with
  | [], _ => simp [dirs] at hj
  | [m], _ =>
    simp only [dirs, List.append_nil, List.length_replicate] at hj ⊢
    exact getD_replicate' e hj

theorem split_at {k : ℕ} {l : List ℕ} (h : k < l.length) (d : ℤ) (q : ℕ) :
    dirs d (raise k q l) = (dirs d (l.take k) ++ List.replicate (l.getD k 0) (d - k)) ++ (List.replicate q (d - k) ++ dirs (d - k - 1) (l.drop (k + 1))) := by
  have e : (l.take k).length = k := by simp; omega
  unfold raise
  rw [dirs_append, e, dirs, ← List.replicate_append_replicate]
  simp only [List.append_assoc]

/-- a plan with a long ray that passes stands for all longer ones -/
theorem long_sound {last : Bool} {P : ℤ × ℤ} {d : ℤ} {F N : List ℕ} {a : ℕ} (h : Fits last (dirs 0 F) P (dirs d N)) (hl : longB P d F N a = true) (q : ℕ) :
    Fits last (dirs 0 (raise a q F)) P (dirs d (raise (d + a).toNat q N)) := by
  unfold longB at hl
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩, b9⟩ := hl
  have ej : d - ((d + a).toNat : ℤ) = -a := by omega
  generalize (d + a).toNat = j at *
  have l1 : (F.take (a + 1)).length = a + 1 := by rw [List.length_take]; omega
  have l2 : (N.take (j + 1)).length = j + 1 := by rw [List.length_take]; omega
  have l3 : (N.take j).length = j := by rw [List.length_take]; omega
  have b8 := below (N := N.take j) (by rw [l3]; exact b8)
  have q1 := node_end (F.take (a + 1)) (0, 0) 0
  have q2 := node_end (N.take (j + 1)) P d
  rw [l1] at q1
  rw [l2] at q2
  rw [← q1] at b8 b9
  rw [← q2] at b9
  have sF := split_at b2 0 q
  have sN := split_at b3 d q
  have sF0 := split_at b2 0 0
  have sN0 := split_at b3 d 0
  rw [raise_zero b2] at sF0
  rw [raise_zero b3] at sN0
  simp only [List.replicate_zero, List.nil_append] at sF0 sN0
  rw [show (0 : ℤ) - a = -a by omega] at sF sF0
  rw [ej] at sN sN0
  have t1 : dirs 0 (F.take (a + 1)) = dirs 0 (F.take a) ++ List.replicate (F.getD a 0) (-(a : ℤ)) := by
    have : F.take (a + 1) = F.take a ++ [F.getD a 0] := by rw [List.take_succ_eq_append_getElem b2, List.getD_eq_getElem _ _ b2]
    rw [this, dirs_append]
    simp only [dirs, List.append_nil, List.length_take]
    congr 2; omega
  have t2 : dirs d (N.take (j + 1)) = dirs d (N.take j) ++ List.replicate (N.getD j 0) (-(a : ℤ)) := by
    have : N.take (j + 1) = N.take j ++ [N.getD j 0] := by rw [List.take_succ_eq_append_getElem b3, List.getD_eq_getElem _ _ b3]
    rw [this, dirs_append]
    simp only [dirs, List.append_nil, List.length_take]
    congr 2; omega
  rw [t1] at b8 b9
  rw [t2] at b9
  rw [sF, sN]
  rw [sF0, sN0] at h
  have g1 : ∀ t, t < (dirs d (N.take j)).length → -(a : ℤ) < (dirs d (N.take j)).getD t 0 := by
    intro t ht
    have := dirs_gt _ _ _ ht
    rw [List.length_take] at this; omega
  have g2 : ∀ t, t < (dirs 0 (F.take a)).length → -(a : ℤ) < (dirs 0 (F.take a)).getD t 0 := by
    intro t ht
    have := dirs_gt _ _ _ ht
    rw [List.length_take] at this; omega
  have g3 : ∀ i, i < (dirs (-(a : ℤ) - 1) (N.drop (j + 1))).length → (dirs (-(a : ℤ) - 1) (N.drop (j + 1))).getD i 0 = -(a : ℤ) - 1 :=
    fun i hi => dirs_short (by rw [List.length_drop]; omega) _ i hi
  have g4 : ∀ i, i < (dirs (-(a : ℤ) - 1) (F.drop (a + 1))).length → (dirs (-(a : ℤ) - 1) (F.drop (a + 1))).getD i 0 = -(a : ℤ) - 1 :=
    fun i hi => dirs_short (by rw [List.length_drop]; omega) _ i hi
  generalize dirs d (N.take j) = X₁ at *
  generalize dirs 0 (F.take a) = Z₁ at *
  generalize dirs (-(a : ℤ) - 1) (N.drop (j + 1)) = Y at *
  generalize dirs (-(a : ℤ) - 1) (F.drop (a + 1)) = YF at *
  generalize N.getD j 0 = m at *
  generalize F.getD a 0 = l at *
  have lx : (X₁ ++ List.replicate m (-(a : ℤ))).length = X₁.length + m := by simp
  have lz : (Z₁ ++ List.replicate l (-(a : ℤ))).length = Z₁.length + l := by simp
  refine stretch q h X₁.length (by rw [lx]; omega) ?_ ?_ ?_ (by rw [lz]; omega) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [getD_left _ _ (by rw [lx]; omega), getD_left _ _ ht]; exact g1 t ht
  · intro t h1 h2
    rw [getD_left _ _ h2]
    rw [lx] at h2
    obtain ⟨s, rfl⟩ : ∃ s, t = X₁.length + s := ⟨t - X₁.length, by omega⟩
    rw [getD_right, getD_replicate' _ (by omega)]
  · intro i hi
    rw [getD_right]; exact g3 i hi
  · intro t ht
    rw [getD_left _ _ ht]
    rw [lz] at ht
    rcases Nat.lt_or_ge t Z₁.length with h' | h'
    · rw [getD_left _ _ h']; exact (g2 t h').le
    · obtain ⟨s, rfl⟩ : ∃ s, t = Z₁.length + s := ⟨t - Z₁.length, by omega⟩
      rw [getD_right, getD_replicate' _ (by omega)]
  · rw [getD_left _ _ (by rw [lz]; omega), lz, show Z₁.length + l - 1 = Z₁.length + (l - 1) by omega, getD_right, getD_replicate' _ (by omega)]
  · intro i hi
    rw [getD_right]; exact g4 i hi
  · intro t ht
    rw [node_append_left _ YF _ _ le_rfl, node_append_left _ _ _ _ (by rw [lx]; omega), node_append_left _ _ _ _ ht]
    exact b8 t ht
  · rw [node_append_left _ YF _ _ le_rfl, node_append_left _ _ _ _ le_rfl]
    exact b9

/-- **What a plan of the list stands for.** -/
theorem Item.sound {i : Item} (h : i.passes = true) : 1 ≤ i.N.headD 0 ∧ Fits i.last (dirs 0 i.F) i.P (dirs i.d i.N) ∧
    ∀ a, i.long = a + 1 → ∀ q, Fits i.last (dirs 0 (raise a q i.F)) i.P (dirs i.d (raise (i.d + a).toNat q i.N)) := by
  unfold Item.passes at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  replace h := And.intro (fastFits_sound h.1) h.2
  refine ⟨h.1.2, h.1.1, fun a ha q => ?_⟩
  rcases h.2 with h2 | h2
  · omega
  · rw [ha, Nat.add_sub_cancel] at h2
    exact long_sound h.1.1 h2 q

/-- the end of `F` stays level when a ray parallel to the target line becomes longer -/
theorem level {F : List ℕ} {a : ℕ} (h : a + 2 = F.length) (q : ℕ) :
    advance (-(a : ℤ) - 1) (lastNode (0, 0) (dirs 0 (raise a q F))) = advance (-(a : ℤ) - 1) (lastNode (0, 0) (dirs 0 F)) := by
  have sF := split_at (l := F) (k := a) (by omega) 0 q
  have sF0 := split_at (l := F) (k := a) (by omega) 0 0
  rw [raise_zero (by omega)] at sF0
  simp only [List.replicate_zero, List.nil_append] at sF0
  rw [show (0 : ℤ) - a = -a by omega] at sF sF0
  rw [sF, sF0, lastNode_eq, lastNode_eq]
  generalize dirs 0 (F.take a) ++ List.replicate (F.getD a 0) (-(a : ℤ)) = X
  generalize dirs (-(a : ℤ) - 1) (F.drop (a + 1)) = Y
  have L := longer X Y (-(a : ℤ)) q (0, 0)
  have e1 : (X ++ (List.replicate q (-(a : ℤ)) ++ Y)).length = X.length + q + Y.length := by simp; omega
  have e2 : (X ++ Y).length = X.length + Y.length := by simp
  rw [e1, e2, L.p3, advance_ku, (adv_values (-(a : ℤ))).2.2.2.2]
  omega

theorem Item.void_sound {i : Item} (h : i.void = true) : i.last = true ∧ 1 ≤ i.F.length ∧
    advance (1 - i.F.length) (lastNode (0, 0) (dirs 0 i.F)) ≤ advance (1 - i.F.length) i.P + 3 ∧
    (∀ a, i.long = a + 1 → ∀ q, advance (1 - i.F.length) (lastNode (0, 0) (dirs 0 (raise a q i.F))) ≤ advance (1 - i.F.length) i.P + 3) ∧
    (∀ l ∈ i.F, 1 ≤ l) ∧ (i.long = 0 ∨ i.long + 1 = i.F.length) := by
  unfold Item.void at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨h1, h5⟩, h2⟩, h3⟩, h4⟩ := h
  refine ⟨h1, h3, h4, fun a ha q => ?_, h5, h2⟩
  have e : a + 2 = i.F.length := by omega
  have := level e q
  rw [show (1 : ℤ) - i.F.length = -(a : ℤ) - 1 by omega] at h4 ⊢
  omega

end KagomeFront
