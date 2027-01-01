/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Invariant

/-! # The half-line straight up, and a potential for closed curves

`cu y v w`: a fine step crosses the half-line from `y` straight up (direction `u 1`, just right of its column); leftwards counted `1`.  `pot_cu`: if the crossings of every coarse edge of a graph are the differences of a function on the coarse nodes, and `y` lies on no edge, then no closed curve of the graph goes round `y`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

def cu (y v w : ℤ × ℤ) : ℤ := (if w.1 = y.1 ∧ v.1 = y.1 + 1 ∧ y.2 < w.2 then 1 else 0) - (if v.1 = y.1 ∧ w.1 = y.1 + 1 ∧ y.2 < v.2 then 1 else 0)

theorem cu_neg (y v w : ℤ × ℤ) : cu y w v = -cu y v w := by unfold cu; ring

theorem cu_zero {y v w : ℤ × ℤ} (a : w.1 = y.1 → w.2 ≤ y.2) (b : v.1 = y.1 → v.2 ≤ y.2) : cu y v w = 0 := by
  unfold cu; rw [if_neg (fun h => by have := a h.1; omega), if_neg (fun h => by have := b h.1; omega)]; rfl

/-- right half-row and half-line up -/
theorem cross_cu {y v w : ℤ × ℤ} (h : Nb v w) (a : v ≠ y) (b : w ≠ y) :
    cross y v w = cu y v w + ((if y.2 + 1 ≤ w.2 ∧ y.1 + 1 ≤ w.1 then 1 else 0) - (if y.2 + 1 ≤ v.2 ∧ y.1 + 1 ≤ v.1 then 1 else 0)) := by
  have a := ne_pair a
  have b := ne_pair b
  have q := nb_cases h
  unfold cross cu
  rcases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> clear h <;> split_ifs <;> omega

/-- left half-row and half-line up -/
theorem cl_cu {y v w : ℤ × ℤ} (h : Nb v w) (a : v ≠ y) (b : w ≠ y) :
    cl y v w = cu y v w - ((if y.2 + 1 ≤ w.2 ∧ w.1 ≤ y.1 then 1 else 0) - (if y.2 + 1 ≤ v.2 ∧ v.1 ≤ y.1 then 1 else 0)) := by
  have a := ne_pair a
  have b := ne_pair b
  have q := nb_cases h
  unfold cl cu
  rcases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> clear h <;> split_ifs <;> omega

/-- the crossings up to the point number `r` of an edge -/
def pu (y a b : ℤ × ℤ) (r : ℕ) : ℤ := ∑ s ∈ range r, cu y (third a b (s : ℤ)) (third a b ((s : ℤ) + 1))
/-- the crossings of an edge -/
def eu (y a b : ℤ × ℤ) : ℤ := pu y a b 3

theorem pu_zero (y a b : ℤ × ℤ) : pu y a b 0 = 0 := by simp [pu]
theorem pu_succ (y a b : ℤ × ℤ) (r : ℕ) : pu y a b (r + 1) = pu y a b r + cu y (third a b (r : ℤ)) (third a b ((r : ℤ) + 1)) := by unfold pu; rw [sum_range_succ]
theorem pu_one (y a b : ℤ × ℤ) : pu y a b 1 = cu y (third a b 0) (third a b 1) := by rw [pu_succ, pu_zero]; norm_num
theorem pu_two (y a b : ℤ × ℤ) : pu y a b 2 = cu y (third a b 0) (third a b 1) + cu y (third a b 1) (third a b 2) := by rw [show (2 : ℕ) = 1 + 1 by rfl, pu_succ, pu_one]; norm_num
theorem eu_three (y a b : ℤ × ℤ) : eu y a b = cu y (third a b 0) (third a b 1) + cu y (third a b 1) (third a b 2) + cu y (third a b 2) (third a b 3) := by unfold eu; rw [show (3 : ℕ) = 2 + 1 by rfl, pu_succ, pu_two]; norm_num

theorem eu_zero {y a b : ℤ × ℤ} (h : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → (third a b r).1 = y.1 → (third a b r).2 ≤ y.2) : eu y a b = 0 := by
  rw [eu_three, cu_zero (h 1 (by norm_num) (by norm_num)) (h 0 (by norm_num) (by norm_num)), cu_zero (h 2 (by norm_num) (by norm_num)) (h 1 (by norm_num) (by norm_num)), cu_zero (h 3 (by norm_num) (by norm_num)) (h 2 (by norm_num) (by norm_num))]; rfl

theorem pu_rev (y a b : ℤ × ℤ) {r : ℕ} (r1 : r = 1 ∨ r = 2) : eu y a b + pu y b a r = pu y a b (3 - r) := by
  have h : ∀ s t : ℤ, s + t = 3 → third b a s = third a b t := fun s t e => by obtain rfl : t = 3 - s := by omega
                                                                               exact third_swap a b s
  have n1 := cu_neg y (third a b 2) (third a b 3)
  have n2 := cu_neg y (third a b 1) (third a b 2)
  rcases r1 with rfl | rfl
  · rw [eu_three, pu_one, h 0 3 (by norm_num), h 1 2 (by norm_num), show 3 - 1 = 2 by rfl, pu_two]; linarith
  · rw [eu_three, pu_two, h 0 3 (by norm_num), h 1 2 (by norm_num), h 2 1 (by norm_num), show 3 - 2 = 1 by rfl, pu_one]; linarith

section
variable {cut : ℤ × ℤ → ℤ × ℤ → Prop} {y : ℤ × ℤ} {Φ : ℤ × ℤ → ℤ}

theorem pot_node (ed : ∀ a b, cut a b → Nb a b ∧ Φ b = Φ a + eu y a b) {a b v : ℤ × ℤ} (c : cut a b) {r : ℕ} (r3 : r ≤ 3) (e : third a b r = tr v) : Φ v = Φ a + pu y a b r := by
  obtain ⟨⟨d, rfl⟩, f⟩ := ed a b c
  have q := u_cmp d
  have e1 := congrArg Prod.fst e
  have e2 := congrArg Prod.snd e
  unfold third tr at e1 e2
  simp only [Prod.fst_add, Prod.snd_add] at e1 e2
  rcases (by omega : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3) with rfl | rfl | rfl | rfl
  · push_cast at e1 e2
    obtain rfl : a = v := Prod.ext (by omega) (by omega)
    rw [pu_zero, add_zero]
  · push_cast at e1 e2; exfalso; omega
  · push_cast at e1 e2; exfalso; omega
  · push_cast at e1 e2
    obtain rfl : a + u d = v := Prod.ext (by rw [Prod.fst_add]; omega) (by rw [Prod.snd_add]; omega)
    exact f

theorem pot_same (ed : ∀ a b, cut a b → Nb a b ∧ Φ b = Φ a + eu y a b) {a b a' b' : ℤ × ℤ} (c : cut a b) (c' : cut a' b') {r r' : ℕ} (r3 : r ≤ 3) (r3' : r' ≤ 3) (e : third a b r = third a' b' r') :
    Φ a + pu y a b r = Φ a' + pu y a' b' r' := by
  have t0 : ∀ p q : ℤ × ℤ, third p q ((0 : ℕ) : ℤ) = tr p := fun p q => by unfold third tr; ext <;> simp
  have t3 : ∀ p q : ℤ × ℤ, third p q ((3 : ℕ) : ℤ) = tr q := fun p q => by unfold third tr; ext <;> push_cast <;> ring
  have f := (ed a b c).2
  have f' := (ed a' b' c').2
  rcases (by omega : r = 0 ∨ r = 3 ∨ r = 1 ∨ r = 2) with h | h | h
  · subst h; rw [t0] at e; rw [pu_zero, add_zero]; exact pot_node ed c' r3' e.symm
  · subst h; rw [t3] at e; rw [← pot_node ed c' r3' e.symm]; exact f.symm
  rcases (by omega : r' = 0 ∨ r' = 3 ∨ r' = 1 ∨ r' = 2) with h' | h' | h'
  · subst h'; rw [t0] at e; rw [pu_zero, add_zero]; exact (pot_node ed c r3 e).symm
  · subst h'; rw [t3] at e; rw [← pot_node ed c r3 e]; exact f'
  obtain ⟨d, rfl⟩ := (ed a b c).1
  obtain ⟨d', rfl⟩ := (ed a' b' c').1
  have q := u_cmp d
  have q' := u_cmp d'
  rcases (share (by omega) (by omega) (by omega) (by omega) e).2.2 (by omega) with ⟨rfl, k⟩ | ⟨k1, k2⟩
  · obtain rfl : r = r' := by omega
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    unfold third at e1 e2
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2
    have : a + u d = a + u d' := by
      rcases h with rfl | rfl <;> push_cast at e1 e2 <;> exact Prod.ext (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
    rw [this]
  · have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have g1 := congrArg Prod.fst k1
    have g2 := congrArg Prod.snd k1
    have g3 := congrArg Prod.fst k2
    have g4 := congrArg Prod.snd k2
    unfold third at e1 e2
    simp only [Prod.fst_add, Prod.snd_add] at e1 e2 g1 g2 g3 g4
    have rr : r' = 3 - r := by rcases h with rfl | rfl <;> rcases h' with rfl | rfl <;> push_cast at e1 e2 <;> first | rfl | (exfalso; omega)
    have z := pu_rev y a' (a' + u d') (r := r) h
    rw [k2, k1, f', rr, ← z]; ring

/-- **a potential for the crossings**: no closed curve of cut edges goes round `y` or through it -/
theorem pot_cu (ed : ∀ a b, cut a b → Nb a b ∧ Φ b = Φ a + eu y a b) (off : ∀ a b, cut a b → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y) {M : ℕ} {q : ℕ → ℤ × ℤ} (M1 : 1 ≤ M) (cl : q M = q 0)
    (E : ∀ i, i < M → Nb (q i) (q (i + 1)) ∧ (fineCut cut (q i) (q (i + 1)) ∨ fineCut cut (q (i + 1)) (q i))) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  let On : ℤ × ℤ → ℤ → Prop := fun z k => ∃ (a b : ℤ × ℤ) (r : ℕ), cut a b ∧ r ≤ 3 ∧ z = third a b r ∧ k = Φ a + pu y a b r
  have uniq : ∀ z k k', On z k → On z k' → k = k' := by
    rintro z k k' ⟨a, b, r, c, r3, h, rfl⟩ ⟨a', b', r', c', r3', h', rfl⟩
    exact pot_same ed c c' r3 r3' (h.symm.trans h')
  have key : ∀ i, i < M → ∃ k, On (q i) k ∧ On (q (i + 1)) (k + cu y (q i) (q (i + 1))) := fun i hi => by
    rcases (E i hi).2 with ⟨a, b, ρ, c, r0, r2, e, e'⟩ | ⟨a, b, ρ, c, r0, r2, e, e'⟩ <;> obtain ⟨t, rfl⟩ : ∃ t : ℕ, ρ = t := ⟨ρ.toNat, by omega⟩
    · exact ⟨_, ⟨a, b, t, c, by omega, e, rfl⟩, ⟨a, b, t + 1, c, by omega, by rw [e']; push_cast; rfl, by rw [pu_succ, e, e']; ring⟩⟩
    · exact ⟨_, ⟨a, b, t + 1, c, by omega, by rw [e']; push_cast; rfl, rfl⟩, ⟨a, b, t, c, by omega, e, by rw [pu_succ, e, e', cu_neg y (third a b (t : ℤ)) (third a b ((t : ℤ) + 1))]; ring⟩⟩
  have offq : ∀ i, i ≤ M → q i ≠ y := fun i hi => by
    have one : ∀ j, j < M → q j ≠ y := fun j hj => by
      obtain ⟨-, ⟨a, b, r, c, r3, e, -⟩, -⟩ := key j hj
      rw [e]; exact off a b c r (by omega) (by omega)
    rcases Nat.lt_or_ge i M with h | h
    · exact one i h
    · obtain rfl : i = M := by omega
      rw [cl]; exact one 0 (by omega)
  refine ⟨?_, offq⟩
  obtain ⟨k0, h0, -⟩ := key 0 (by omega)
  have go : ∀ i, i ≤ M → On (q i) (k0 + ∑ j ∈ range i, cu y (q j) (q (j + 1))) := fun i => by
    induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      obtain ⟨k, h1, h2⟩ := key i (by omega)
      rw [sum_range_succ, ← add_assoc, uniq _ _ _ (ih (by omega)) h1]; exact h2
  have z := uniq _ _ _ (go M le_rfl) (by rw [cl]; exact h0)
  have z : ∑ j ∈ range M, cu y (q j) (q (j + 1)) = 0 := by linarith
  let I : ℕ → ℤ := fun i => if y.2 + 1 ≤ (q i).2 ∧ y.1 + 1 ≤ (q i).1 then 1 else 0
  have s : wind y q M = ∑ j ∈ range M, (cu y (q j) (q (j + 1)) + (I (j + 1) - I j)) := sum_congr rfl fun j hj => by
    have hj := mem_range.1 hj
    exact cross_cu (E j hj).1 (offq j hj.le) (offq (j + 1) hj)
  have ie : I M = I 0 := by change (if y.2 + 1 ≤ (q M).2 ∧ y.1 + 1 ≤ (q M).1 then (1 : ℤ) else 0) = _; rw [cl]
  rw [s, sum_add_distrib, z, sum_range_sub, ie]; ring
end

end KagomeFront

#print axioms KagomeFront.pot_cu
#print axioms KagomeFront.cl_cu
