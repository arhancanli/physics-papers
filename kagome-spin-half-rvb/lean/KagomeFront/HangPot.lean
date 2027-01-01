/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SidePart
import KagomeFront.Invariant

/-! # Arms of memory, chain and one more edge

`pot_fun`: along a simple path whose crossings with the half-row on the left of `y` add up to 0 there is a function of the points, 0 off the path and at its two ends, whose differences are the crossings; `pot_fun_hang`: the same without the sum, 0 at the first node only.  The proofs are those of `pot_zero` (SidePot), copied by a script.
**`arm_two`**: the sum of the two functions for the memory and for the chain: so the memory may cross the half-row, if only its crossings add up to 0.  The arm ends on `K'` (crossings of the chain add up to 0), or it hangs at `p a` and nothing is asked. `A = B` is allowed.
`RowOff`: what is used of the point; `rowOff`: from the clause. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Win

variable {x : ℕ → ℤ} {w : ℤ}

theorem third_zer (a b : ℤ × ℤ) : third a b 0 = tr a := by unfold third tr; ext <;> simp

theorem third_end {a : ℤ × ℤ} {e r : ℤ} (r2 : r ≤ 2) (h : third a (a + u e) r = tr (a + u e)) : False := by
  have p := u_cmp e
  generalize u e = P at *
  obtain ⟨a1, a2⟩ := a
  obtain ⟨p1, p2⟩ := P
  simp only [third, tr, Prod.mk_add_mk, Prod.mk.injEq] at h p
  obtain ⟨h1, h2⟩ := h
  have h1 : (3 - r) * p1 = 0 := by linarith
  have h2 : (3 - r) * p2 = 0 := by linarith
  rcases mul_eq_zero.1 h1 with q | q
  · omega
  rcases mul_eq_zero.1 h2 with q' | q'
  · omega
  omega

theorem pot_fun {y : ℤ × ℤ} {c : ℕ → ℤ × ℤ} {δ : ℕ → ℤ} {L : ℕ} (cs : ∀ i, i ≤ L → c (i + 1) = c i + u (δ i)) (inj : ∀ i j, i < j → j ≤ L + 1 → c i ≠ c j)
    (sum : ∑ i ∈ range (L + 1), eg y (c i) (c (i + 1)) = 0) : ∃ Φ : ℤ × ℤ → ℤ, (∀ i, i ≤ L → ∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (c i) (c (i + 1)) r) (third (c i) (c (i + 1)) (r + 1)) = Φ (third (c i) (c (i + 1)) (r + 1)) - Φ (third (c i) (c (i + 1)) r)) ∧
      ∀ (a : ℤ × ℤ) (d s : ℤ), 0 ≤ s → s ≤ 3 → (∀ i, i ≤ L → (c i ≠ a ∧ c i ≠ a + u d) ∨ (i = 0 ∧ c 1 ≠ a ∧ c 1 ≠ a + u d)) → Φ (third a (a + u d) s) = 0 := by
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
  refine ⟨Φ, fun i iL r r0 r2 => ?_, fun a d s s0 s3 far => ?_⟩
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
  · exact out _ fun m hm e => by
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

theorem pot_fun_hang {y : ℤ × ℤ} {c : ℕ → ℤ × ℤ} {δ : ℕ → ℤ} {L : ℕ} (cs : ∀ i, i ≤ L → c (i + 1) = c i + u (δ i)) (inj : ∀ i j, i < j → j ≤ L + 1 → c i ≠ c j) : ∃ Φ : ℤ × ℤ → ℤ, (∀ i, i ≤ L → ∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (c i) (c (i + 1)) r) (third (c i) (c (i + 1)) (r + 1)) = Φ (third (c i) (c (i + 1)) (r + 1)) - Φ (third (c i) (c (i + 1)) r)) ∧
      ∀ (a : ℤ × ℤ) (d s : ℤ), 0 ≤ s → s ≤ 3 → (∀ i, i ≤ L + 1 → (c i ≠ a ∧ c i ≠ a + u d) ∨ (i = 0 ∧ c 1 ≠ a ∧ c 1 ≠ a + u d)) → Φ (third a (a + u d) s) = 0 := by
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
  have top : fineP c (3 * (L + 1)) = tr (c (L + 1)) := by
    have h := at_ L 3 le_rfl
    rw [show 3 * L + 3 = 3 * (L + 1) by ring] at h
    rw [h, cs L le_rfl]; exact third_three _ _
  have tne : ∀ m, m < 3 * (L + 1) → fineP c m ≠ tr (c (L + 1)) := fun m hm e => by
    obtain ⟨i, r, i1, r2, rfl⟩ := split m hm
    rw [at_ i r (by omega), cs i i1] at e
    have e' : third (c (L + 1)) (c (L + 1) + u 0) 0 = third (c i) (c i + u (δ i)) r := by rw [third_zer, e]
    rcases (share le_rfl (by norm_num) (by omega) (by omega) e').2.2 (by omega) with ⟨z, -⟩ | ⟨z, -⟩
    · have := ne (L + 1) i le_rfl (by omega) z; omega
    · rw [z] at e; exact third_end (by omega) e
  have same' : ∀ m m', m ≤ 3 * (L + 1) → m' ≤ 3 * (L + 1) → fineP c m = fineP c m' → m = m' := fun m m' h h' e => by
    rcases h.lt_or_eq with h | rfl <;> rcases h'.lt_or_eq with h' | rfl
    · exact same m m' h h' e
    · rw [top] at e; exact absurd e (tne m h)
    · rw [top] at e; exact absurd e.symm (tne m' h')
    · rfl
  let Φ : ℤ × ℤ → ℤ := fun z => if h : ∃ m, m ≤ 3 * (L + 1) ∧ fineP c m = z then cnt y (fineP c) h.choose else 0
  have on : ∀ m, m ≤ 3 * (L + 1) → Φ (fineP c m) = cnt y (fineP c) m := fun m hm => by
    have h : ∃ m', m' ≤ 3 * (L + 1) ∧ fineP c m' = fineP c m := ⟨m, hm, rfl⟩
    have e := same' _ _ h.choose_spec.1 hm h.choose_spec.2
    change (if h : ∃ m', m' ≤ 3 * (L + 1) ∧ fineP c m' = fineP c m then cnt y (fineP c) h.choose else 0) = _
    rw [dif_pos h, e]
  have out : ∀ z, (∀ m, m ≤ 3 * (L + 1) → fineP c m = z → m = 0) → Φ z = 0 := fun z hz => by
    change (if h : ∃ m', m' ≤ 3 * (L + 1) ∧ fineP c m' = z then cnt y (fineP c) h.choose else 0) = _
    by_cases h : ∃ m', m' ≤ 3 * (L + 1) ∧ fineP c m' = z
    · rw [dif_pos h, hz _ h.choose_spec.1 h.choose_spec.2]; simp [cnt]
    · rw [dif_neg h]
  refine ⟨Φ, fun i iL r r0 r2 => ?_, fun a d s s0 s3 far => ?_⟩
  · obtain ⟨t, rfl⟩ : ∃ t : ℕ, r = t := ⟨r.toNat, by omega⟩
    have t2 : t ≤ 2 := by omega
    have e1 := at_ i t (by omega)
    have e2 := at_ i (t + 1) (by omega)
    push_cast at e2
    rw [← e1, ← e2, on (3 * i + t) (by omega), on (3 * i + (t + 1)) (by omega)]
    have step : cnt y (fineP c) (3 * i + (t + 1)) = cnt y (fineP c) (3 * i + t) + cl y (fineP c (3 * i + t)) (fineP c (3 * i + (t + 1))) := by unfold cnt; rw [show 3 * i + (t + 1) = 3 * i + t + 1 by ring, sum_range_succ]
    rw [step]; ring
  · exact out _ fun m hm e => by
        rcases hm.lt_or_eq with hm | rfl
        · obtain ⟨j, t, j1, t2, rfl⟩ := split m hm
          rw [at_ j t (by omega), cs j j1] at e
          have sh := share (by omega) (by omega) s0 s3 e
          rcases far j (by omega) with ⟨f1, f2⟩ | ⟨rfl, f1, f2⟩
          · rcases sh.1 with g | g
            · exact absurd g f1
            · exact absurd g f2
          · by_contra t0
            rw [← cs 0 j1] at sh
            rcases sh.2.1 (by omega) with g | g
            · exact f1 g
            · exact f2 g
        · exfalso
          rw [top] at e
          have e' : third (c (L + 1)) (c (L + 1) + u 0) 0 = third a (a + u d) s := by rw [third_zer, e]
          have sh := (share le_rfl (by norm_num) s0 s3 e').1
          rcases far (L + 1) le_rfl with ⟨f1, f2⟩ | ⟨h, -⟩
          · rcases sh with g | g
            · exact f1 g
            · exact f2 g
          · omega

theorem pot_end {cut : ℤ × ℤ → ℤ × ℤ → Prop} {y : ℤ × ℤ} {Φ : ℤ × ℤ → ℤ} (key : ∀ v w, fineCut cut v w → cl y v w = Φ w - Φ v) (off : ∀ a b, cut a b → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y)
    {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} (S : Surrounds (fineCut cut) ∅ n M q) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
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

/-- the half-row on the left of `y` meets neither `K'` nor the memory, and `y` lies on neither -/
structure MemOff (x : ℕ → ℤ) (A : Past) (y : ℤ × ℤ) : Prop where
  line : ∀ j, (∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (kn x (j + 1)) (kn x j) r) (third (kn x (j + 1)) (kn x j) (r + 1)) = 0) ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (kn x (j + 1)) (kn x j) r ≠ y
  mem : ∀ i, i < A.e → (∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (A.p i) (A.p (i + 1)) r) (third (A.p i) (A.p (i + 1)) (r + 1)) = 0) ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (A.p i) (A.p (i + 1)) r ≠ y

theorem clr71 {y a b : ℤ × ℤ} (h : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → (third a b r).2 = y.2 → y.1 < (third a b r).1) :
    (∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third a b r) (third a b (r + 1)) = 0) ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third a b r ≠ y :=
  ⟨fun r r0 r2 => cl_zero (fun e => (h (r + 1) (by omega) (by omega) e).le) fun e => (h r r0 (by omega) e).le, fun r r0 r3 e => by
    have q := h r r0 r3 (by rw [e]); rw [e] at q; exact lt_irrefl _ q⟩

/-- **a point on the left (`PtLeft`) is `MemOff`** -/
theorem clean_pt (k : KLine x w) {A : Past} {y : ℤ × ℤ} (l : PtLeft x y) (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (mo : MemOut x A)
    (mz : ∀ i, i ≤ A.e → (0 ≤ (A.p i).2 → 0 ≤ (A.p i).1 + (A.p i).2) ∧ ((A.p i).2 < 0 → 0 ≤ (A.p i).1)) : MemOff x A y := by
  rcases l with ly | ⟨l1, l2⟩
  · exact ⟨line_out ly, fun i hi => mem_out k ly mo hi (nb i hi)⟩
  · refine ⟨fun j => clr71 fun r r0 r3 _ => ?_, fun i hi => clr71 fun r r0 r3 h => ?_⟩
    · have a := k.pos j; have b := k.pos (j + 1)
      unfold third kn; dsimp only; interval_cases r <;> omega
    · obtain ⟨a1, a2⟩ := mz i hi.le
      obtain ⟨b1, b2⟩ := mz (i + 1) hi
      unfold third at h ⊢; dsimp only at h ⊢
      rcases nb_cases (nb i hi) with q | q | q | q | q | q <;> obtain ⟨q1, q2⟩ := q <;> interval_cases r <;> omega


/-- what is used for the chain and the plan -/
def PtL (x : ℕ → ℤ) (y : ℤ × ℤ) : Prop := LeftY x y ∨ -3 < y.2 ∧ y.1 ≤ -1

theorem PtLeftM.toL {A : Past} {y : ℤ × ℤ} (h : PtLeftM A x y) : PtL x y := by
  rcases h with (h | ⟨h1, h2⟩) | ⟨h1, h2, -⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, by omega⟩
  · exact Or.inr ⟨by omega, h2⟩

structure RowOff (x : ℕ → ℤ) (A : Past) (y : ℤ × ℤ) : Prop where
  line : ∀ j, (∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (kn x (j + 1)) (kn x j) r) (third (kn x (j + 1)) (kn x j) (r + 1)) = 0) ∧ ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (kn x (j + 1)) (kn x j) r ≠ y
  moff : ∀ i, i < A.e → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (A.p i) (A.p (i + 1)) r ≠ y
  msum : ∑ i ∈ range A.e, eg y (A.p i) (A.p (i + 1)) = 0

theorem rowOff (k : KLine x w) {A : Past} {y : ℤ × ℤ} (l : PtLeftM A x y) (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (mo : MemOut x A)
    (mz : ∀ i, i ≤ A.e → (0 ≤ (A.p i).2 → 0 ≤ (A.p i).1 + (A.p i).2) ∧ ((A.p i).2 < 0 → 0 ≤ (A.p i).1)) : RowOff x A y := by
  rcases l with l | ⟨l1, l2, l3, l4⟩
  · have C := clean_pt k l nb mo mz
    refine ⟨C.line, fun i hi => (C.mem i hi).2, sum_eq_zero fun i hi => ?_⟩
    have c := (C.mem i (mem_range.1 hi)).1
    have c0 := c 0 le_rfl (by norm_num)
    have c1 := c 1 (by norm_num) (by norm_num)
    have c2 := c 2 (by norm_num) le_rfl
    rw [show (0 : ℤ) + 1 = 1 by norm_num] at c0
    rw [show (1 : ℤ) + 1 = 2 by norm_num] at c1
    rw [show (2 : ℤ) + 1 = 3 by norm_num] at c2
    unfold eg; rw [c0, c1, c2]; rfl
  · refine ⟨fun j => clr71 fun r r0 r3 _ => ?_, l3, l4⟩
    have a := k.pos j; have b := k.pos (j + 1)
    unfold third kn; dsimp only; interval_cases r <;> omega

theorem mem_fun {A : Past} {y : ℤ × ℤ} (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (memS : ∀ i j, i < j → j ≤ A.e → A.p i ≠ A.p j) (e1 : 1 ≤ A.e) (s : ∑ i ∈ range A.e, eg y (A.p i) (A.p (i + 1)) = 0) :
    ∃ Φ : ℤ × ℤ → ℤ, (∀ i, i < A.e → ∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (A.p i) (A.p (i + 1)) r) (third (A.p i) (A.p (i + 1)) (r + 1)) = Φ (third (A.p i) (A.p (i + 1)) (r + 1)) - Φ (third (A.p i) (A.p (i + 1)) r)) ∧
      ∀ (a b : ℤ × ℤ) (s : ℤ), Nb a b → 0 ≤ s → s ≤ 3 → (∀ i, i < A.e → (A.p i ≠ a ∧ A.p i ≠ b) ∨ (i = 0 ∧ A.p 1 ≠ a ∧ A.p 1 ≠ b)) → Φ (third a b s) = 0 := by
  obtain ⟨L, hL⟩ : ∃ L, A.e = L + 1 := ⟨A.e - 1, by omega⟩
  have h : ∀ i, ∃ d : ℤ, i ≤ L → A.p (i + 1) = A.p i + u d := fun i => by
    by_cases c : i ≤ L
    · obtain ⟨d, hd⟩ := nb i (by omega); exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun q => absurd q c⟩
  choose δ hδ using h
  obtain ⟨Φ, f1, f2⟩ := pot_fun (c := A.p) (δ := δ) (L := L) hδ (fun i j ij jL => memS i j ij (by omega)) (by rw [← hL]; exact s)
  refine ⟨Φ, fun i hi => f1 i (by omega), ?_⟩
  rintro a _ s ⟨d, rfl⟩ s0 s3 far
  exact f2 a d s s0 s3 fun i hi => far i (by omega)

/-- **the arm: memory, chain up to `p m` (`m = B'.o`), one more edge to `v`** -/
theorem arm_two (k : KLine x w) {A : Past} {B B' : Board} {y v : ℤ × ℤ} {n : ℝ} (C : RowOff x A y) (last : A.p A.e = B.Γ.p B.a) (nb : ∀ i, i < A.e → Nb (A.p i) (A.p (i + 1))) (memN : ∀ i, 1 ≤ i → i ≤ A.e → ∀ j, A.p i ≠ kn x j) (memS : ∀ i j, i < j → j ≤ A.e → A.p i ≠ A.p j) (e1 : 1 ≤ A.e)
    (ea : B'.a = B.a) (ep : ∀ i, B.a ≤ i → i ≤ B'.o → B'.Γ.p i = B.Γ.p i) (on : B'.o ≤ B.n) (apart : ∀ i, i ≤ A.e → ∀ j, B.a < j → j ≤ B'.o → A.p i ≠ B.Γ.p j) (av : ∀ i, 1 ≤ i → i ≤ A.e → A.p i ≠ v) (left : ∀ j, B.a ≤ j → j ≤ B'.o → ∀ b, B.Γ.p j ≠ kn x b)
    {δ : ℤ} (ev : v = B.Γ.p B'.o + u δ) (vs : ∀ j, B.a ≤ j → j ≤ B'.o → B.Γ.p j ≠ v)
    (fin : (B.a < B'.o ∧ ∑ i ∈ range (B'.o - B.a), eg y (B.Γ.p (B.a + i)) (B.Γ.p (B.a + i + 1)) + eg y (B.Γ.p B'.o) v = 0) ∨ ((∀ b, v ≠ kn x b) ∧ A.p 0 ≠ v))
    (off : ∀ i, B.a ≤ i → i < B'.o → ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (B.Γ.p i) (B.Γ.p (i + 1)) r ≠ y) (off' : ∀ r : ℤ, 0 ≤ r → r ≤ 3 → third (B.Γ.p B'.o) v r ≠ y)
    {M : ℕ} {q : ℕ → ℤ × ℤ} (S : Surrounds (fineCut (cutBy x (A.arm B' v) (A.len B'))) ∅ n M q) : wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y := by
  have a' := B'.a_le
  obtain ⟨Φm, m1, m2⟩ := mem_fun nb memS e1 C.msum
  obtain ⟨L, hL⟩ : ∃ L, B'.o = B.a + L := ⟨B'.o - B.a, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ → ℤ × ℤ, ∀ i, c i = if i ≤ L then B.Γ.p (B.a + i) else v := ⟨_, fun _ => rfl⟩
  have c0 : ∀ i, i ≤ L → c i = B.Γ.p (B.a + i) := fun i hi => by rw [hc, if_pos hi]
  have c1 : c (L + 1) = v := by rw [hc, if_neg (by omega)]
  have cs : ∀ i, i ≤ L → c (i + 1) = c i + u (if i < L then B.Γ.D (B.a + i) else δ) := fun i hi => by
    rw [c0 i hi]
    rcases Nat.lt_or_ge i L with h | h
    · rw [c0 (i + 1) h, if_pos h, ← add_assoc]; exact B.Γ.step _ (by omega)
    · rw [show i = L by omega, c1, if_neg (lt_irrefl _), ← hL]; exact ev
  have inj : ∀ i j, i < j → j ≤ L + 1 → c i ≠ c j := fun i j ij jL => by
    rw [c0 i (by omega)]
    rcases Nat.lt_or_ge j (L + 1) with h | h
    · rw [c0 j (by omega)]; exact B.Γ.simple _ _ (by omega) (by omega)
    · rw [show j = L + 1 by omega, c1]; exact vs _ (by omega) (by omega)
  have ch : ∃ Φ : ℤ × ℤ → ℤ, (∀ i, i ≤ L → ∀ r : ℤ, 0 ≤ r → r ≤ 2 → cl y (third (c i) (c (i + 1)) r) (third (c i) (c (i + 1)) (r + 1)) = Φ (third (c i) (c (i + 1)) (r + 1)) - Φ (third (c i) (c (i + 1)) r)) ∧
      ∀ (a b : ℤ × ℤ) (s : ℤ), Nb a b → 0 ≤ s → s ≤ 3 → (∀ i, i ≤ L → (c i ≠ a ∧ c i ≠ b) ∨ (i = 0 ∧ c 1 ≠ a ∧ c 1 ≠ b)) → ((∀ b, v ≠ kn x b) ∧ A.p 0 ≠ v → v ≠ a ∧ v ≠ b) → Φ (third a b s) = 0 := by
    rcases fin with ⟨am, sum⟩ | h
    · obtain ⟨Φ, f1, f2⟩ := pot_fun cs inj (by
        rw [sum_range_succ, c0 L le_rfl, c1, ← hL, ← sum, show B'.o - B.a = L by omega]
        congr 1
        exact sum_congr rfl fun i hi => by have hi := mem_range.1 hi; rw [c0 i (by omega), c0 (i + 1) (by omega), add_assoc])
      refine ⟨Φ, f1, ?_⟩
      rintro a _ s ⟨d, rfl⟩ s0 s3 far -
      exact f2 a d s s0 s3 far
    · obtain ⟨Φ, f1, f2⟩ := pot_fun_hang cs inj
      refine ⟨Φ, f1, ?_⟩
      rintro a _ s ⟨d, rfl⟩ s0 s3 far g
      refine f2 a d s s0 s3 fun i hi => ?_
      rcases Nat.lt_or_ge i (L + 1) with q | q
      · exact far i (by omega)
      · rw [show i = L + 1 by omega, c1]; exact Or.inl (g h)
  obtain ⟨Φc, f1, f2⟩ := ch
  have ma : ∀ i, i < A.e → ∀ j, B.a ≤ j → j ≤ B'.o → A.p i ≠ B.Γ.p j := fun i hi j j1 j2 => by
    rcases Nat.eq_or_lt_of_le j1 with h | h
    · rw [← h, ← last]; exact memS i _ hi le_rfl
    · exact apart i hi.le j h j2
  refine pot_end (Φ := fun z => Φm z + Φc z) ?_ (fun a b hc' => ?_) S
  · rintro z z' ⟨a, b, r, hc', r0, r2, rfl, rfl⟩
    change _ = (Φm _ + Φc _) - (Φm _ + Φc _)
    rcases arm_split last ea ep hc' with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, i1, i2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have nbk : Nb (kn x (j + 1)) (kn x j) := by
        rcases k.step j with s | s
        · exact ⟨1, by unfold kn; rw [s]; ext <;> simp [u, ux, uy]⟩
        · exact ⟨2, by unfold kn; rw [s]; ext <;> simp [u, ux, uy]⟩
      have g := fun s s0 s3 => m2 _ _ s nbk s0 s3 fun i hi => by
        rcases Nat.eq_zero_or_pos i with h | h
        · exact Or.inr ⟨h, memN 1 le_rfl e1 _, memN 1 le_rfl e1 _⟩
        · exact Or.inl ⟨memN i h hi.le _, memN i h hi.le _⟩
      have g' := fun s s0 s3 => f2 _ _ s nbk s0 s3 (fun i hi => Or.inl (by rw [c0 i hi]; exact ⟨left _ (by omega) (by omega) _, left _ (by omega) (by omega) _⟩)) fun h => ⟨h.1 _, h.1 _⟩
      rw [(C.line j).1 r r0 r2, g r r0 (by omega), g (r + 1) (by omega) (by omega), g' r r0 (by omega), g' (r + 1) (by omega) (by omega)]; rfl
    · have g' := fun s s0 s3 => f2 _ _ s (nb i hi) s0 s3 (fun j hj => by
        rcases Nat.eq_zero_or_pos j with h | h
        · refine Or.inr ⟨h, ?_⟩
          rcases fin with ⟨am, -⟩ | g
          · rw [c0 1 (by omega)]; exact ⟨(apart i hi.le _ (by omega) (by omega)).symm, (apart (i + 1) hi _ (by omega) (by omega)).symm⟩
          · rcases Nat.eq_zero_or_pos L with l0 | l0
            · have e : c 1 = v := by rw [← c1, l0]
              rw [e]
              refine ⟨?_, (av (i + 1) (by omega) hi).symm⟩
              rcases Nat.eq_zero_or_pos i with i0 | i0
              · rw [i0]; exact g.2.symm
              · exact (av i i0 hi.le).symm
            · rw [c0 1 l0]; exact ⟨(apart i hi.le _ (by omega) (by omega)).symm, (apart (i + 1) hi _ (by omega) (by omega)).symm⟩
        · rw [c0 j hj]; exact Or.inl ⟨(apart i hi.le _ (by omega) (by omega)).symm, (apart (i + 1) hi _ (by omega) (by omega)).symm⟩) fun g => by
          refine ⟨?_, (av (i + 1) (by omega) hi).symm⟩
          rcases Nat.eq_zero_or_pos i with i0 | i0
          · rw [i0]; exact g.2.symm
          · exact (av i i0 hi.le).symm
      rw [m1 i hi r r0 r2, g' r r0 (by omega), g' (r + 1) (by omega) (by omega)]; ring
    · have g := fun s s0 s3 => m2 _ _ s ⟨_, B.Γ.step i (by omega)⟩ s0 s3 fun j hj => Or.inl ⟨ma j hj i i1 i2.le, ma j hj (i + 1) (by omega) (by omega)⟩
      have h := f1 (i - B.a) (by omega) r r0 r2
      rw [c0 _ (by omega), c0 _ (by omega), show B.a + (i - B.a + 1) = i + 1 by omega, show B.a + (i - B.a) = i by omega] at h
      rw [h, g r r0 (by omega), g (r + 1) (by omega) (by omega)]; ring
    · have g := fun s s0 s3 => m2 (B.Γ.p B'.o) b s ⟨_, ev⟩ s0 s3 fun j hj => by
        rcases Nat.eq_zero_or_pos j with h | h
        · rcases fin with ⟨am, -⟩ | g
          · exact Or.inr ⟨h, apart 1 e1 _ am le_rfl, av 1 le_rfl e1⟩
          · rw [h]; exact Or.inl ⟨ma 0 (by omega) _ (by omega) le_rfl, g.2⟩
        · exact Or.inl ⟨ma j hj _ (by omega) le_rfl, av j h hj.le⟩
      have h := f1 L le_rfl r r0 r2
      rw [c0 L le_rfl, c1, ← hL] at h
      rw [h, g r r0 (by omega), g (r + 1) (by omega) (by omega)]; ring
  · rcases arm_split last ea ep hc' with ⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, i1, i2, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (C.line j).2
    · exact C.moff i hi
    · exact off i i1 i2
    · exact off'

end KagomeFront

#print axioms KagomeFront.pot_fun_hang
#print axioms KagomeFront.rowOff
#print axioms KagomeFront.arm_two
