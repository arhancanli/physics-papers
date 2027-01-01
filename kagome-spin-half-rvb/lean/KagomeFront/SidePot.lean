/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SideEdge

/-! # Every closed curve made of an arm and of edges that do not cross the half-row on the left of `y` goes round `y` zero times

**`pot_zero`**: `c 0, ..., c (L + 1)` is a path without double nodes whose crossings on the left of `y` add up to 0; every other cut edge has no crossing there and meets the path only at its first node or at its last one.  Then the crossings are the differences of a function of the points, so they cancel on every closed curve. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset

/-- the crossings of one edge -/
def eg (y a b : ℤ × ℤ) : ℤ := cl y (third a b 0) (third a b 1) + cl y (third a b 1) (third a b 2) + cl y (third a b 2) (third a b 3)

theorem cnt_fine (y : ℤ × ℤ) (c : ℕ → ℤ × ℤ) : ∀ m : ℕ, cnt y (fineP c) (3 * m) = ∑ i ∈ range m, eg y (c i) (c (i + 1))
  | 0 => by simp [cnt]
  | m + 1 => by
    have h : ∀ r : ℕ, r ≤ 3 → fineP c (3 * m + r) = third (c m) (c (m + 1)) r := fun r hr => fineP_at _ _ _ hr
    have h0 : fineP c (3 * m) = third (c m) (c (m + 1)) 0 := h 0 (by norm_num)
    have h1 : fineP c (3 * m + 1) = third (c m) (c (m + 1)) 1 := h 1 (by norm_num)
    have h2 : fineP c (3 * m + 1 + 1) = third (c m) (c (m + 1)) 2 := h 2 (by norm_num)
    have h3 : fineP c (3 * m + 1 + 1 + 1) = third (c m) (c (m + 1)) 3 := h 3 (by norm_num)
    rw [sum_range_succ, ← cnt_fine y c m, show 3 * (m + 1) = 3 * m + 1 + 1 + 1 by ring]
    unfold cnt eg
    rw [sum_range_succ, sum_range_succ, sum_range_succ, h0, h1, h2, h3]; ring

theorem cross_cl {y v w : ℤ × ℤ} (h : Nb v w) (a : v ≠ y) (b : w ≠ y) : cross y v w = cl y v w + ((if y.2 + 1 ≤ w.2 then 1 else 0) - (if y.2 + 1 ≤ v.2 then 1 else 0)) := by
  have a := ne_pair a
  have b := ne_pair b
  have q := nb_cases h
  unfold cross cl
  rcases q with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> split_ifs <;> omega

theorem pot_zero {cut : ℤ × ℤ → ℤ × ℤ → Prop} {y : ℤ × ℤ} {c : ℕ → ℤ × ℤ} {δ : ℕ → ℤ} {L : ℕ} (cs : ∀ i, i ≤ L → c (i + 1) = c i + u (δ i)) (inj : ∀ i j, i < j → j ≤ L + 1 → c i ≠ c j)
    (sum : ∑ i ∈ range (L + 1), eg y (c i) (c (i + 1)) = 0)
    (ed : ∀ a b, cut a b → (∃ i, i ≤ L ∧ a = c i ∧ b = c (i + 1)) ∨ (∃ d, b = a + u d) ∧ (∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third a b r) (third a b (r + 1)) = 0) ∧ ∀ i, i ≤ L → (c i ≠ a ∧ c i ≠ b) ∨ (i = 0 ∧ c 1 ≠ a ∧ c 1 ≠ b))
    (off : ∀ a b, cut a b → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y) {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} (S : Surrounds (fineCut cut) ∅ n M q) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  classical
  have at_ : ∀ i r : ℕ, r ≤ 3 → fineP c (3 * i + r) = third (c i) (c (i + 1)) r := fun i r hr => fineP_at _ _ _ hr
  have split : ∀ m, m < 3 * (L + 1) → ∃ i r : ℕ, i ≤ L ∧ r ≤ 2 ∧ m = 3 * i + r := fun m hm => ⟨m / 3, m % 3, by omega, by omega, by omega⟩
  have ne : ∀ i j, i ≤ L + 1 → j ≤ L + 1 → c i = c j → i = j := fun i j hi hj h => by
    rcases lt_trichotomy i j with q | q | q
    · exact absurd h (inj i j q hj)
    · exact q
    · exact absurd h.symm (inj j i q hi)
  have same : ∀ m m', m < 3 * (L + 1) → m' < 3 * (L + 1) → fineP c m = fineP c m' → m = m' := fun m m' h h' e => by
    obtain ⟨i, r, i1, r2, rfl⟩ := split m h
    obtain ⟨i', r', i1', r2', rfl⟩ := split m' h'
    rw [at_ i r (by omega), at_ i' r' (by omega), cs i i1, cs i' i1'] at e
    rcases (share (by omega) (by omega) (by omega) (by omega) e).2.2 (by omega) with ⟨z, z'⟩ | ⟨z, z'⟩
    · have := ne i i' (by omega) (by omega) z; omega
    · rw [← cs i' i1'] at z
      rw [← cs i i1] at z'
      have := ne i (i' + 1) (by omega) (by omega) z
      have := ne (i + 1) i' (by omega) (by omega) z'
      omega
  let Φ : ℤ × ℤ → ℤ := fun z => if h : ∃ m, m < 3 * (L + 1) ∧ fineP c m = z then cnt y (fineP c) h.choose else 0
  have on : ∀ m, m < 3 * (L + 1) → Φ (fineP c m) = cnt y (fineP c) m := fun m hm => by
    have h : ∃ m', m' < 3 * (L + 1) ∧ fineP c m' = fineP c m := ⟨m, hm, rfl⟩
    have e := same _ _ h.choose_spec.1 hm h.choose_spec.2
    change (if h : ∃ m', m' < 3 * (L + 1) ∧ fineP c m' = fineP c m then cnt y (fineP c) h.choose else 0) = _
    rw [dif_pos h, e]
  have out : ∀ z, (∀ m, m < 3 * (L + 1) → fineP c m = z → m = 0) → Φ z = 0 := fun z hz => by
    change (if h : ∃ m', m' < 3 * (L + 1) ∧ fineP c m' = z then cnt y (fineP c) h.choose else 0) = _
    by_cases h : ∃ m', m' < 3 * (L + 1) ∧ fineP c m' = z
    · rw [dif_pos h, hz _ h.choose_spec.1 h.choose_spec.2]; simp [cnt]
    · rw [dif_neg h]
  have total : cnt y (fineP c) (3 * (L + 1)) = 0 := (cnt_fine y c _).trans sum
  have key : ∀ v w, fineCut cut v w → cl y v w = Φ w - Φ v := by
    rintro v w ⟨a, b, r, hc, r0, r2, rfl, rfl⟩
    rcases ed a b hc with ⟨i, iL, rfl, rfl⟩ | ⟨⟨d, rfl⟩, z, far⟩
    · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t := ⟨r.toNat, by omega⟩
      have t2 : t ≤ 2 := by omega
      have e1 := at_ i t (by omega)
      have e2 := at_ i (t + 1) (by omega)
      push_cast at e2
      rw [← e1, ← e2, on (3 * i + t) (by omega)]
      have step : cnt y (fineP c) (3 * i + (t + 1)) = cnt y (fineP c) (3 * i + t) + cl y (fineP c (3 * i + t)) (fineP c (3 * i + (t + 1))) := by unfold cnt; rw [show 3 * i + (t + 1) = 3 * i + t + 1 by ring, sum_range_succ]
      rcases Nat.lt_or_ge (3 * i + (t + 1)) (3 * (L + 1)) with q | q
      · rw [on _ q, step]; ring
      · have e3 : 3 * i + (t + 1) = 3 * (L + 1) := by omega
        have z : Φ (fineP c (3 * i + (t + 1))) = 0 := out _ fun m hm e => by
          exfalso
          obtain ⟨j, s, j1, s2, rfl⟩ := split m hm
          obtain rfl : i = L := by omega
          obtain rfl : t = 2 := by omega
          rw [at_ j s (by omega), at_ i 3 le_rfl, cs j j1, cs i le_rfl] at e
          have sh := share (by omega) (by omega) (by norm_num) (by norm_num) e
          have a1 := u_cmp (δ i)
          have a2 := u_cmp (δ j)
          rcases sh.1 with g | g
          · obtain rfl := ne j i (by omega) (by omega) g
            unfold third at e
            have e5 := congrArg Prod.fst e
            have e6 := congrArg Prod.snd e
            simp only [Prod.fst_add, Prod.snd_add] at e5 e6
            have s2' : s = 0 ∨ s = 1 ∨ s = 2 := by omega
            rcases s2' with rfl | rfl | rfl <;> push_cast at e5 e6 <;> omega
          · rw [← cs i le_rfl] at g
            have := ne j (i + 1) (by omega) le_rfl g; omega
        rw [z]
        rw [e3, total] at step
        rw [e3]; linarith
    · have zero : ∀ s : ℤ, 0 ≤ s → s ≤ 3 → Φ (third a (a + u d) s) = 0 := fun s s0 s3 => out _ fun m hm e => by
        obtain ⟨j, t, j1, t2, rfl⟩ := split m hm
        rw [at_ j t (by omega), cs j j1] at e
        have sh := share (by omega) (by omega) s0 s3 e
        rcases far j j1 with ⟨f1, f2⟩ | ⟨rfl, f1, f2⟩
        · rcases sh.1 with g | g
          · exact absurd g f1
          · exact absurd g f2
        · by_contra t0
          rw [← cs 0 j1] at sh
          rcases sh.2.1 (by omega) with g | g
          · exact f1 g
          · exact f2 g
      rw [z r r0 r2, zero r r0 (by omega), zero (r + 1) (by omega) (by omega)]; rfl
  have offq : ∀ v w, fineCut cut v w → v ≠ y ∧ w ≠ y := by
    rintro v w ⟨a, b, r, hc, r0, r2, rfl, rfl⟩
    exact ⟨off a b hc r r0 (by omega), off a b hc (r + 1) (by omega) (by omega)⟩
  have M0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with rfl | h
    · have := S.round; simp [wind] at this
    · exact h
  have offi : ∀ i, i ≤ M → q i ≠ y := fun i hi => by
    rcases Nat.lt_or_ge i M with h | h
    · rcases (S.edge i h).2 with g | g
      · exact (offq _ _ g).1
      · exact (offq _ _ g).2
    · obtain rfl : i = M := by omega
      rw [S.closed]
      rcases (S.edge 0 M0).2 with g | g
      · exact (offq _ _ g).1
      · exact (offq _ _ g).2
  refine ⟨?_, offi⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℤ, ∀ j, f j = Φ (q j) + if y.2 + 1 ≤ (q j).2 then 1 else 0 := ⟨_, fun _ => rfl⟩
  have st : ∀ i ∈ range M, cross y (q i) (q (i + 1)) = f (i + 1) - f i := fun i hi => by
    have hi := mem_range.1 hi
    obtain ⟨n1, g⟩ := S.edge i hi
    have e : cl y (q i) (q (i + 1)) = Φ (q (i + 1)) - Φ (q i) := by
      rcases g with g | g
      · exact key _ _ g
      · rw [cl_rev, key _ _ g]; ring
    rw [cross_cl n1 (offi i hi.le) (offi (i + 1) hi), e, hf, hf]; ring
  unfold wind
  rw [sum_congr rfl st, sum_range_sub, hf, hf, S.closed, sub_self]

end KagomeFront

#print axioms KagomeFront.pot_zero
