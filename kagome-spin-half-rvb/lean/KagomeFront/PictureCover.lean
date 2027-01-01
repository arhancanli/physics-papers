/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.PictureSound

/-! # Every plan has a beginning in the list

`Lengths l`: lengths of the rays of a plan: the first has at least 1 edge, the others at least 2, the last one at least 7 (8 if it is the first).  `cov` goes through all plans, ray by ray, up to the first
long ray. -/

namespace KagomeFront.Pic

open Lean Elab Tactic Meta in
/-- closes `a = b` by `rfl`; the test is left to the kernel (it is made once, when the theorem is added) -/
elab "kernel_rfl" : tactic => do
  let g ← getMainGoal
  let t ← g.getType
  let some (α, _, b) := t.eq? | throwError "not an equation"
  g.assign (mkApp2 (mkConst ``Eq.refl [← getLevel α]) α b)
  replaceMainGoal []

/-- the three tests of the data of one beginning -/
def Checked (D : Data) : Prop := checkPlans D = true ∧ checkSides D = true ∧ checkTree D = true ∧ decide (D.b.near (0, 0)) = true

/-- what follows from the tests for every chain -/
def Decided (b : Beg) : Prop := ∀ A : ℕ → ℤ, (∀ j, j < 34 → (∀ i, i ≤ j → b.near (nd A i)) → Legal b A j) → ∀ r T N, Class A r T N →
  ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → b.near (nd A i)) ∧ Solved b A m T N

theorem Checked.decided {D : Data} (h : Checked D) : Decided D.b := fun A L _ _ _ C => tree_sound h.1 h.2.1 h.2.2.1 (of_decide_eq_true h.2.2.2) A L C

/-- behind the first ray -/
def Rest : List ℕ → Prop
  | [] => False
  | [L] => 7 ≤ L
  | L :: L' :: q => 2 ≤ L ∧ Rest (L' :: q)

def Lengths : List ℕ → Prop
  | [] => False
  | [L] => 8 ≤ L
  | L :: L' :: q => 1 ≤ L ∧ Rest (L' :: q)

/-- the first rays `p` and two edges of the next one do not meet themselves or their tips -/
def simpleB (p : List ℕ) : Bool := decide (nodes (0, 0) (Beg.path ⟨false, p, 0⟩)).Nodup && (tips (0, 0) (Beg.path ⟨false, p, 0⟩)).all fun q => !(nodes (0, 0) (Beg.path ⟨false, p, 0⟩)).contains q

/-- the elements of `S` whose first ray has `L` edges, without this ray -/
def sub (S : List Beg) (L : ℕ) : List Beg := S.filterMap fun b =>
  match b.l with
  | [] => none
  | x :: q => cond (Nat.beq x L) (some ⟨b.last, q, b.lg⟩) none

/-- `S` contains these rays -/
def hit (S : List Beg) (last : Bool) (q : List ℕ) (lg : ℕ) : Bool := S.any fun b => (b.last == last) && (b.l == q) && (b.lg == lg)

/-- the next ray, number `k` from `1`, is long: `11`, `12` edges stand for all longer ones, `9`, `10` if it is the last one; if necessary with the ray behind it -/
def longB (S : List Beg) (k : ℕ) : Bool :=
  [11, 12].all (fun L => hit S false [L] k || ([2, 3, 4, 5, 6, 7].all (fun M => hit S false [L, M] k) && hit S true [L, 7] k && hit S true [L, 8] k)) && hit S true [9] k && hit S true [10] k

/-- every continuation of the rays `p` has a beginning in the list; `S`: what the beginnings that start with `p` have behind `p` -/
def cov : ℕ → List Beg → List ℕ → Bool
  | 0, _, _ => false
  | f + 1, S, p => hit S false [] 0 || !(simpleB p) ||
      ((List.range 11).all (fun L => Nat.ble L 1 || cov f (sub S L) (p ++ [L])) && hit S true [7] 0 && hit S true [8] 0 && longB S (p.length + 1))

/-- `b` stands for the plan with the rays `q` behind the first `k - 1` rays: it is the plan, or a beginning of it, or the first long ray (and the ray behind it) has another length of the same parity -/
def Stands (k : ℕ) (b : Beg) (q : List ℕ) : Prop :=
  (b.last = true ∧ b.lg = 0 ∧ b.l = q) ∨ (b.last = false ∧ b.lg = 0 ∧ b.l <+: q ∧ b.l ≠ q) ∨
    ∃ r L L' q', b.lg = k + r.length ∧ q = r ++ L :: q' ∧ L' ≤ L ∧ L % 2 = L' % 2 ∧ 9 ≤ L' ∧
      ((b.l = r ++ [L'] ∧ (b.last = true ↔ q' = [])) ∨
        ∃ M M' q'', q' = M :: q'' ∧ b.l = r ++ [L', M'] ∧ (M = M' ∨ (M' ≤ M ∧ M % 2 = M' % 2 ∧ 6 ≤ M')) ∧ (b.last = true ↔ q'' = []))

/-- a beginning in the list that stands for the plan with the first rays `p` and the rest `q` -/
def Fit (S : List Beg) (p q : List ℕ) : Prop := (∃ b ∈ S, Stands (p.length + 1) b q) ∨ ∃ r, r <+: q ∧ r ≠ q ∧ simpleB (p ++ r) = false

theorem mem_sub {S : List Beg} {L : ℕ} {b : Beg} (h : b ∈ sub S L) : (⟨b.last, L :: b.l, b.lg⟩ : Beg) ∈ S := by
  unfold sub at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨la, l, lg⟩, h1, h2⟩ := h
  cases l with
  | nil => simp at h2
  | cons x q' =>
    simp only at h2
    by_cases e : Nat.beq x L = true
    · rw [e, cond_true, Option.some.injEq] at h2
      subst h2
      rw [← Nat.eq_of_beq_eq_true e]; exact h1
    · rw [Bool.not_eq_true] at e
      rw [e] at h2; simp at h2

theorem hit_mem {S : List Beg} {last : Bool} {q : List ℕ} {lg : ℕ} (h : hit S last q lg = true) : (⟨last, q, lg⟩ : Beg) ∈ S := by
  unfold hit at h
  rw [List.any_eq_true] at h
  obtain ⟨⟨la, l, lg'⟩, h1, h2⟩ := h
  rw [Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, beq_iff_eq] at h2
  obtain ⟨⟨h2, h3⟩, h4⟩ := h2
  simp only at h2 h3 h4
  subst h2 h3 h4
  exact h1

theorem Fit.up {S : List Beg} {p q : List ℕ} {L : ℕ} (h : Fit (sub S L) (p ++ [L]) q) : Fit S p (L :: q) := by
  rcases h with ⟨b, h1, h2⟩ | ⟨r, h1, h2, h3⟩
  · refine Or.inl ⟨_, mem_sub h1, ?_⟩
    rcases h2 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3, a4⟩ | ⟨r, K, K', q', a1, a2, a3, a4, a0, a5⟩
    · exact Or.inl ⟨a1, a2, by rw [a3]⟩
    · exact Or.inr (Or.inl ⟨a1, a2, (List.prefix_cons_inj L).mpr a3, fun e => a4 (List.cons.inj e).2⟩)
    · refine Or.inr (Or.inr ⟨L :: r, K, K', q', ?_, by rw [a2]; rfl, a3, a4, a0, ?_⟩)
      · change b.lg = _
        rw [a1, List.length_append, List.length_cons, List.length_cons, List.length_nil]; omega
      · rcases a5 with ⟨c1, c2⟩ | ⟨M, M', q'', c1, c2, c3, c4⟩
        · exact Or.inl ⟨by change L :: b.l = _; rw [c1]; rfl, c2⟩
        · exact Or.inr ⟨M, M', q'', c1, by change L :: b.l = _; rw [c2]; rfl, c3, c4⟩
  · refine Or.inr ⟨L :: r, (List.prefix_cons_inj L).mpr h1, fun e => h2 (List.cons.inj e).2, ?_⟩
    rw [List.append_assoc] at h3; exact h3

theorem longB_sound {S : List Beg} {p : List ℕ} (h : longB S (p.length + 1) = true) {L : ℕ} {q : List ℕ} (hq : (q = [] ∧ 9 ≤ L) ∨ (11 ≤ L ∧ Rest q)) : Fit S p (L :: q) := by
  unfold longB at h
  simp only [Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true] at h
  obtain ⟨⟨⟨h11, h12⟩, h9⟩, h10⟩ := h
  have one : ∀ (b : Beg) (L' : ℕ), b ∈ S → b.lg = p.length + 1 → L' ≤ L → L % 2 = L' % 2 → 9 ≤ L' →
      ((b.l = [L'] ∧ (b.last = true ↔ q = [])) ∨ ∃ M M' q'', q = M :: q'' ∧ b.l = [L', M'] ∧ (M = M' ∨ (M' ≤ M ∧ M % 2 = M' % 2 ∧ 6 ≤ M')) ∧ (b.last = true ↔ q'' = [])) → Fit S p (L :: q) :=
    fun b L' h1 h2 h3 h4 h0 h5 => Or.inl ⟨b, h1, Or.inr (Or.inr ⟨[], L, L', q, by rw [h2]; rfl, rfl, h3, h4, h0, h5⟩)⟩
  rcases hq with ⟨rfl, hL⟩ | ⟨hL, hR⟩
  · rcases Nat.mod_two_eq_zero_or_one L with e | e
    · exact one _ 10 (hit_mem h10) rfl (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by simp⟩)
    · exact one _ 9 (hit_mem h9) rfl (by omega) (by omega) (by omega) (Or.inl ⟨rfl, by simp⟩)
  · have ne : q ≠ [] := by rintro rfl; exact hR
    have two : ∀ L', L' ≤ L → L % 2 = L' % 2 → 9 ≤ L' → (hit S false [L'] (p.length + 1) = true ∨ (((((((hit S false [L', 2] (p.length + 1) = true ∧ hit S false [L', 3] (p.length + 1) = true ∧
        hit S false [L', 4] (p.length + 1) = true ∧ hit S false [L', 5] (p.length + 1) = true ∧ hit S false [L', 6] (p.length + 1) = true ∧ hit S false [L', 7] (p.length + 1) = true) ∧
        hit S true [L', 7] (p.length + 1) = true) ∧ hit S true [L', 8] (p.length + 1) = true)))))) → Fit S p (L :: q) := by
      intro L' h1 h2 h0 h
      rcases h with h | ⟨⟨⟨m2, m3, m4, m5, m6, m7⟩, k7⟩, k8⟩
      · exact one _ L' (hit_mem h) rfl h1 h2 h0 (Or.inl ⟨rfl, by simp [ne]⟩)
      · match q, hR with
        | [M], hR =>
          have hR : 7 ≤ M := hR
          rcases Nat.mod_two_eq_zero_or_one M with e | e
          · exact one _ L' (hit_mem k8) rfl h1 h2 h0 (Or.inr ⟨M, 8, [], rfl, rfl, Or.inr ⟨by omega, by omega, by omega⟩, by simp⟩)
          · exact one _ L' (hit_mem k7) rfl h1 h2 h0 (Or.inr ⟨M, 7, [], rfl, rfl, Or.inr ⟨by omega, by omega, by omega⟩, by simp⟩)
        | M :: M₂ :: q, hR =>
          obtain ⟨r1, -⟩ := hR
          have go : ∀ M', hit S false [L', M'] (p.length + 1) = true → (M = M' ∨ (M' ≤ M ∧ M % 2 = M' % 2 ∧ 6 ≤ M')) → Fit S p (L :: M :: M₂ :: q) :=
            fun M' hh hm => one _ L' (hit_mem hh) rfl h1 h2 h0 (Or.inr ⟨M, M', M₂ :: q, rfl, rfl, hm, by simp⟩)
          rcases Nat.lt_or_ge M 8 with hM | hM
          · rcases (show M = 2 ∨ M = 3 ∨ M = 4 ∨ M = 5 ∨ M = 6 ∨ M = 7 by omega) with e | e | e | e | e | e
            · exact go 2 m2 (Or.inl e)
            · exact go 3 m3 (Or.inl e)
            · exact go 4 m4 (Or.inl e)
            · exact go 5 m5 (Or.inl e)
            · exact go 6 m6 (Or.inl e)
            · exact go 7 m7 (Or.inl e)
          · rcases Nat.mod_two_eq_zero_or_one M with e | e
            · exact go 6 m6 (Or.inr ⟨by omega, by omega, by omega⟩)
            · exact go 7 m7 (Or.inr ⟨by omega, by omega, by omega⟩)
    rcases Nat.mod_two_eq_zero_or_one L with e | e
    · exact two 12 (by omega) (by omega) (by omega) (h12.imp id id)
    · exact two 11 (by omega) (by omega) (by omega) (h11.imp id id)

theorem cov_sound : ∀ (f : ℕ) (S : List Beg) (p q : List ℕ), cov f S p = true → Rest q → Fit S p q
  | 0, _, _, _, h, _ => absurd h (by simp [cov])
  | f + 1, S, p, q, h, hq => by
    have ne : [] ≠ q := by rintro rfl; exact hq
    simp only [cov, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range, Nat.ble_eq] at h
    rcases h with (h | h) | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    · exact Or.inl ⟨_, hit_mem h, Or.inr (Or.inl ⟨rfl, rfl, List.nil_prefix, ne⟩)⟩
    · exact Or.inr ⟨[], List.nil_prefix, ne, by rw [List.append_nil]; exact h⟩
    · match q, hq with
      | [L], hq =>
        have hq : 7 ≤ L := hq
        rcases (show L = 7 ∨ L = 8 ∨ 9 ≤ L by omega) with rfl | rfl | h9
        · exact Or.inl ⟨_, hit_mem h2, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact Or.inl ⟨_, hit_mem h3, Or.inl ⟨rfl, rfl, rfl⟩⟩
        · exact longB_sound h4 (Or.inl ⟨rfl, h9⟩)
      | L :: L' :: q, hq =>
        obtain ⟨a1, a3⟩ := hq
        rcases Nat.lt_or_ge L 11 with h9 | h9
        · exact (cov_sound f (sub S L) (p ++ [L]) (L' :: q) ((h1 L h9).resolve_left (by omega)) a3).up
        · exact longB_sound h4 (Or.inr ⟨h9, a3⟩)

/-- the whole list -/
def covAll (S : List Beg) : Bool := (List.range 11).all (fun L => Nat.ble L 0 || cov 7 (sub S L) [L]) && hit S true [8] 0 && longB S 1

theorem covAll_sound {S : List Beg} (h : covAll S = true) {l : List ℕ} (hl : Lengths l) : Fit S [] l := by
  simp only [covAll, Bool.or_eq_true, Bool.and_eq_true, List.all_eq_true, List.mem_range, Nat.ble_eq] at h
  obtain ⟨⟨h1, h2⟩, h4⟩ := h
  match l, hl with
  | [L], hl =>
    have hl : 8 ≤ L := hl
    rcases (show L = 8 ∨ 9 ≤ L by omega) with rfl | h9
    · exact Or.inl ⟨_, hit_mem h2, Or.inl ⟨rfl, rfl, rfl⟩⟩
    · exact longB_sound (p := []) h4 (Or.inl ⟨rfl, h9⟩)
  | L :: L' :: q, hl =>
    obtain ⟨a1, a3⟩ := hl
    rcases Nat.lt_or_ge L 11 with h9 | h9
    · have c : cov 7 (sub S L) [L] = true := (h1 L h9).resolve_left (by omega)
      have f := cov_sound 7 (sub S L) [L] (L' :: q) c a3
      exact Fit.up (p := []) f
    · exact longB_sound (p := []) h4 (Or.inr ⟨h9, a3⟩)

end KagomeFront.Pic
