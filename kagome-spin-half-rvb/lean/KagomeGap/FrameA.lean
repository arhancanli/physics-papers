import KagomeGap.Shapes

/-! **Where the constant of Lemma 3.3 (iii) comes from, the geometry**: coordinates, and the steps `u₁` of `K'` -/

namespace KagomeGap.Kagome
open Finset

theorem c1t (x y : ℤ) : col (nb ⟨x, y, 1⟩ true) = (2 * x + y + 2) / 3 := rfl
theorem c1f (x y : ℤ) : col (nb ⟨x, y, 1⟩ false) = (2 * x + y + 1) / 3 := rfl
theorem c2t (x y : ℤ) : col (nb ⟨x, y, 2⟩ true) = (2 * (x - 1) + y + 2) / 3 := rfl
theorem c2f (x y : ℤ) : col (nb ⟨x, y, 2⟩ false) = (2 * x + y + 1) / 3 := rfl
theorem r1t (x y : ℤ) : row (nb ⟨x, y, 1⟩ true) = (y - x + 1) / 3 := rfl
theorem r1f (x y : ℤ) : row (nb ⟨x, y, 1⟩ false) = (y - x + 2) / 3 := rfl
theorem r2t (x y : ℤ) : row (nb ⟨x, y, 2⟩ true) = (y - (x - 1) + 1) / 3 := rfl
theorem r2f (x y : ℤ) : row (nb ⟨x, y, 2⟩ false) = (y - x + 2) / 3 := rfl

/-- the triangle on the side `β` of `S` lies in the columns and rows of `B` -/
def InB (i a j b : ℕ) (S : Site) (β : Bool) : Prop := ((i : ℤ) ≤ col (nb S β) ∧ col (nb S β) < i + a) ∧ (j : ℤ) ≤ row (nb S β) ∧ row (nb S β) < j + b
def TT (c n : ℕ) (Q : List (ℕ × ℕ)) (S : Site) (β : Bool) : Prop := ∃ q ∈ Q, col (nb S β) = (c : ℤ) + (q.1 : ℤ) ∧ row (nb S β) = (n : ℤ) + (q.2 : ℤ)

theorem on_split {l c j : ℕ} (hl : 1 ≤ l) {E : Site} (h : OnLine l c j E) : ∃ ρ W : ℤ, E.y - E.x - 3 * j = ρ + 9 * W ∧ 0 ≤ ρ ∧ ρ < 9 * l ∧ (∃ k, W = l * k) ∧ (0 ≤ W ∨ W ≤ -l) ∧
    ((E.d = 1 ∧ ρ < 3 * l ∧ 2 * E.x + E.y - 3 * c = ρ) ∨ (E.d = 2 ∧ 3 * l ≤ ρ ∧ 2 * (2 * E.x + E.y - 3 * c) = 9 * l - ρ)) := by
  have p : (0 : ℤ) < 9 * l := by omega
  refine ⟨(ht E - 3 * j) % (9 * l), l * ((ht E - 3 * j) / (9 * l)), ?_, Int.emod_nonneg _ p.ne', Int.emod_lt_of_pos _ p, ⟨_, rfl⟩, ?_, h⟩
  · have := Int.emod_add_mul_ediv (ht E - 3 * j) (9 * l)
    unfold ht at *; linarith
  · rcases le_or_gt 0 ((ht E - 3 * j) / (9 * l)) with k | k
    · exact Or.inl (mul_nonneg (by omega) k)
    · right; nlinarith
theorem on_mk {l c j : ℕ} {S : Site} (ρ W : ℤ) (h : S.y - S.x - 3 * j = ρ + 9 * W) (h0 : 0 ≤ ρ) (h1 : ρ < 9 * l) (hW : ∃ k, W = l * k)
    (q : (S.d = 1 ∧ ρ < 3 * l ∧ 2 * S.x + S.y - 3 * c = ρ) ∨ (S.d = 2 ∧ 3 * l ≤ ρ ∧ 2 * (2 * S.x + S.y - 3 * c) = 9 * l - ρ)) : OnLine l c j S := by
  obtain ⟨k, rfl⟩ := hW
  have e : (ht S - 3 * j) % (9 * l) = ρ := by
    unfold ht
    rw [h, show ρ + 9 * ((l : ℤ) * k) = ρ + 9 * l * k by ring, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h0 h1]
  unfold OnLine; rw [e]; exact q

macro "geo" : tactic => `(tactic| ((try simp only [InB, ht, c1t, c1f, c2t, c2f, r1t, r1f, r2t, r2f]); (try dsimp only); omega))

theorem inTT {c n : ℕ} {Q : List (ℕ × ℕ)} {S : Site} {β : Bool} (p q : ℕ) (h1 : col (nb S β) = (c : ℤ) + (p : ℤ)) (h2 : row (nb S β) = (n : ℤ) + (q : ℤ)) (h : (p, q) ∈ Q) : TT c n Q S β :=
  ⟨(p, q), h, h1, h2⟩
theorem notTT {c n : ℕ} {Q : List (ℕ × ℕ)} {S : Site} {β : Bool} (p q : ℕ) (h1 : col (nb S β) = (c : ℤ) + (p : ℤ)) (h2 : row (nb S β) = (n : ℤ) + (q : ℤ)) (h : (p, q) ∉ Q) : ¬TT c n Q S β := by
  rintro ⟨⟨p', q'⟩, h', g1, g2⟩
  dsimp only at g1 g2
  have e1 : p = p' := by omega
  have e2 : q = q' := by omega
  exact h (by rw [e1, e2]; exact h')

/-- the conclusion of `frame` -/
def Fr (l c i a j b : ℕ) (E : Site) : Prop :=
  ∃ c' n : ℕ, ∃ Q ∈ shapes, (∀ q ∈ Q, i ≤ c' + q.1 ∧ c' + q.1 < i + a ∧ j ≤ n + q.2 ∧ n + q.2 < j + b) ∧ (∀ β, TT c' n Q E β) ∧
    ((∃ S, (∀ β, InB i a j b S β) ∧ OnLine l c j S ∧ ht S < ht E ∧ ∃ β, TT c' n Q S β ∧ ¬TT c' n Q S (!β)) ∨
      ∀ S, (∀ β, InB i a j b S β) → OnLine l c j S → ht S < ht E → ∀ β, TT c' n Q S β)
theorem mkL {l c i a j b : ℕ} {E : Site} (c' n : ℕ) {Q : List (ℕ × ℕ)} (hQ : Q ∈ shapes) (hB : ∀ q ∈ Q, i ≤ c' + q.1 ∧ c' + q.1 < i + a ∧ j ≤ n + q.2 ∧ n + q.2 < j + b)
    (e1 : TT c' n Q E true) (e0 : TT c' n Q E false) (S : Site) (o : OnLine l c j S) (s1 : InB i a j b S true) (s0 : InB i a j b S false) (lt : ht S < ht E)
    (g1 : TT c' n Q S true) (g0 : ¬TT c' n Q S false) : Fr l c i a j b E :=
  ⟨c', n, Q, hQ, hB, fun β => by cases β; exacts [e0, e1], Or.inl ⟨S, fun β => by cases β; exacts [s0, s1], o, lt, true, g1, g0⟩⟩

theorem low_one {l c i a j b : ℕ} (hl : 1 ≤ l) (hc : i + 2 ≤ c) (hc' : c + l + 2 ≤ i + a) {E : Site} (bE : ∀ β, InB i a j b E β) (oE : OnLine l c j E) (dE : E.d = 1) (z : ht E - 3 * j ≤ 1) (z0 : (j : ℤ) * 3 ≤ ht E) {c' : ℕ} (e : (c' : ℤ) = c - 1)
    {S : Site} (bS : ∀ β, InB i a j b S β) (oS : OnLine l c j S) (lt : ht S < ht E) (β : Bool) : TT c' j [(1, 0)] S β := by
  have s1 := bS true
  have s2 := bS false
  obtain ⟨ρ', W', g1, g2, g3, -, gk, g⟩ := on_split hl oS
  clear bS oS bE oE
  obtain ⟨x', y', d'⟩ := S
  rcases g with ⟨gd, g4, g5⟩ | ⟨gd, g4, g5⟩ <;> dsimp only at gd g1 g5 <;> subst gd
  · simp only [InB, c1t, c1f, r1t, r1f, ht] at s1 s2 lt z z0
    have v : y' - x' - 3 * j = 0 := by omega
    have u : 2 * x' + y' = 3 * c := by omega
    cases β <;> exact inTT 1 0 (by geo) (by geo) (by decide)
  · simp only [InB, c2t, c2f, r2t, r2f, ht] at s1 s2 lt z z0
    have v : y' - x' - 3 * j = -2 := by omega
    have u : 2 * x' + y' = 3 * c + 1 := by omega
    cases β <;> exact inTT 1 0 (by geo) (by geo) (by decide)

end KagomeGap.Kagome
