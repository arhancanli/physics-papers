/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT3Moves

/-!
# A fast form of the check for `q = 7`

`P8` evaluates 14 tables per colour, each through `Fin 8`, `flp` and `List.getD`; that is what took the time and the memory of the kernel. `P8F` has the seven
reflections of the seven corners written out, uses recursors and `Nat.beq` only, and evaluates the denominator once (it is the seventh power of one table entry).
`chk_fast`: the fast check implies the check of `window`.
-/

open Finset Function

namespace Potts

/-- Evaluate `v`, then go on. -/
def frcN (v : ℕ) (f : ℕ → ℕ) : ℕ := @Nat.rec (fun _ => ℕ) (f Nat.zero) (fun k _ => f (Nat.succ k)) v
def frcB (v : ℕ) (f : ℕ → Bool) : Bool := @Nat.rec (fun _ => Bool) (f Nat.zero) (fun k _ => f (Nat.succ k)) v
theorem frcN_eq (v : ℕ) (f : ℕ → ℕ) : frcN v f = f v := by cases v <;> rfl
theorem frcB_eq (v : ℕ) (f : ℕ → Bool) : frcB v f = f v := by cases v <;> rfl

theorem nbeq (a b : ℕ) : Nat.beq a b = decide (a = b) := Bool.eq_iff_iff.2 (by rw [Nat.beq_eq, decide_eq_true_eq])

def ixF (a : ℕ) (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun b _ ih => cond (Nat.beq a b) 0 (Nat.succ ih)) l

theorem ixF_eq (a : ℕ) (l : List ℕ) : ixF a l = ix a l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have h : ixF a (b :: l) = cond (Nat.beq a b) 0 (Nat.succ (ixF a l)) := rfl
    rw [h, ih, ix]
    by_cases hab : a = b
    · rw [nbeq, decide_eq_true hab, if_pos hab]; rfl
    · rw [nbeq, decide_eq_false hab, if_neg hab]; rfl

theorem ix_le (a : ℕ) (l : List ℕ) : ix a l ≤ l.length := by
  induction l with
  | nil => simp [ix]
  | cons b l ih => rw [ix]; split_ifs <;> simp [ih]

/-- `cd` with recursors; `k` is the length of `seen`. -/
def cdF (as : List ℕ) : List ℕ → ℕ → ℕ → ℕ → ℕ :=
  @List.rec ℕ (fun _ => List ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ n => n)
    (fun a _ ih seen k r n => frcN (ixF a seen) fun j =>
      cond (Nat.beq j k) (ih (seen ++ [a]) (Nat.succ k) (Nat.succ r) (Nat.add (Nat.mul r n) j)) (ih seen k (Nat.succ r) (Nat.add (Nat.mul r n) j))) as

theorem cdF_eq (as : List ℕ) : ∀ (seen : List ℕ) (r n : ℕ), cdF as seen seen.length r n = cd seen as r n := by
  induction as with
  | nil => intro _ _ _; rfl
  | cons a as ih =>
    intro seen r n
    have h : cdF (a :: as) seen seen.length r n = frcN (ixF a seen) fun j =>
      cond (Nat.beq j seen.length) (cdF as (seen ++ [a]) (seen.length + 1) (r + 1) (r * n + j)) (cdF as seen seen.length (r + 1) (r * n + j)) := rfl
    rw [h, frcN_eq, ixF_eq, cd]
    have hle := ix_le a seen
    by_cases hlt : ix a seen < seen.length
    · have h2 : Nat.beq (ix a seen) seen.length = false := by rw [nbeq, decide_eq_false hlt.ne]
      rw [h2, if_pos hlt]; exact ih _ _ _
    · have h2 : Nat.beq (ix a seen) seen.length = true := by rw [nbeq, decide_eq_true (le_antisymm hle (not_lt.1 hlt))]
      rw [h2, if_neg hlt]
      have h3 := ih (seen ++ [a]) (r + 1) (r * n + ix a seen)
      rw [List.length_append, List.length_singleton] at h3
      exact h3

noncomputable def lookF (t : Tr) : ℕ → ℕ :=
  @Tr.rec (fun _ => ℕ → ℕ) (fun n _ => n) (fun _ _ il ir i => frcN (Nat.div i 2) fun j => cond (Nat.beq (Nat.mod i 2) 0) (il j) (ir j)) t

theorem lookF_eq (t : Tr) : ∀ i, lookF t i = t.look i := by
  induction t with
  | lf n => intro _; rfl
  | nd l r hl hr =>
    intro i
    have h : lookF (.nd l r) i = frcN (Nat.div i 2) fun j => cond (Nat.beq (Nat.mod i 2) 0) (lookF l j) (lookF r j) := rfl
    rw [h, frcN_eq, hl, hr]; rfl

/-- The table entry number `k`: blocks of 56 numbers of 40 bits. -/
def tbl (T : Tr) (k : ℕ) : ℕ := (T.look (k / 56) >>> (40 * (k % 56))) % 1099511627776

/-- The table entry of a pattern. -/
noncomputable def tF (T : Tr) (l : List ℕ) : ℕ :=
  frcN (cdF l [0] 1 2 0) fun k => Nat.mod (Nat.shiftRight (lookF T (Nat.div k 56)) (Nat.mul 40 (Nat.mod k 56))) 1099511627776

theorem tF_eq (T : Tr) (l : List ℕ) : tF T l = tbl T (cd [0] l 2 0) := by
  have h : cdF l [0] 1 2 0 = cd [0] l 2 0 := cdF_eq l [0] 2 0
  rw [tF, frcN_eq, lookF_eq, h]; rfl

/-- One table on the patterns of the seven corners other than `x`, and the seven reflections products that move `x` to another corner. -/
def ms8 (T : Tr) : List Move :=
  [⟨tbl T, [0, 3, 5, 2, 4, 7, 6], flp 0⟩, ⟨tbl T, [3, 0, 6, 1, 7, 4, 5], flp 1⟩, ⟨tbl T, [2, 1, 7, 0, 6, 5, 4], flp 0 ∘ flp 1⟩,
    ⟨tbl T, [5, 6, 0, 7, 1, 2, 3], flp 2⟩, ⟨tbl T, [4, 7, 1, 6, 0, 3, 2], flp 0 ∘ flp 2⟩, ⟨tbl T, [7, 4, 2, 5, 3, 0, 1], flp 1 ∘ flp 2⟩,
    ⟨tbl T, [6, 5, 3, 4, 2, 1, 0], flp 0 ∘ (flp 1 ∘ flp 2)⟩]

theorem ms8_sym (T : Tr) : ∀ k ∈ ms8 T, CSym k.σ := by
  intro k hk
  simp only [ms8, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact csym_flp 0
  · exact csym_flp 1
  · exact (csym_flp 0).comp (csym_flp 1)
  · exact csym_flp 2
  · exact (csym_flp 0).comp (csym_flp 2)
  · exact (csym_flp 1).comp (csym_flp 2)
  · exact (csym_flp 0).comp ((csym_flp 1).comp (csym_flp 2))

/-- The numerator, written out. -/
noncomputable def nF (T : Tr) (i c1 c2 c3 c4 c5 c6 c7 : ℕ) : ℕ :=
  Nat.mul (tF T [i, c3, c5, c2, c4, c7, c6]) (Nat.mul (tF T [c3, i, c6, c1, c7, c4, c5]) (Nat.mul (tF T [c2, c1, c7, i, c6, c5, c4])
    (Nat.mul (tF T [c5, c6, i, c7, c1, c2, c3]) (Nat.mul (tF T [c4, c7, c1, c6, i, c3, c2]) (Nat.mul (tF T [c7, c4, c2, c5, c3, i, c1])
      (tF T [c6, c5, c3, c4, c2, c1, i]))))))

theorem nF_eq (T : Tr) (i c1 c2 c3 c4 c5 c6 c7 : ℕ) : nL (ms8 T) 0 (uL [i, c1, c2, c3, c4, c5, c6, c7]) = nF T i c1 c2 c3 c4 c5 c6 c7 := by
  simp only [nF, tF_eq]
  have h : nL (ms8 T) 0 (uL [i, c1, c2, c3, c4, c5, c6, c7]) = tbl T (cd [0] [i, c3, c5, c2, c4, c7, c6] 2 0) * (tbl T (cd [0] [c3, i, c6, c1, c7, c4, c5] 2 0)
    * (tbl T (cd [0] [c2, c1, c7, i, c6, c5, c4] 2 0) * (tbl T (cd [0] [c5, c6, i, c7, c1, c2, c3] 2 0) * (tbl T (cd [0] [c4, c7, c1, c6, i, c3, c2] 2 0)
    * (tbl T (cd [0] [c7, c4, c2, c5, c3, i, c1] 2 0) * (tbl T (cd [0] [c6, c5, c3, c4, c2, c1, i] 2 0) * 1)))))) := by
    simp only [nL, ms8, mA, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rfl
  rw [h, mul_one]; rfl

theorem dF_eq (T : Tr) (i c1 c2 c3 c4 c5 c6 c7 : ℕ) :
    dL (ms8 T) 0 (uL [i, c1, c2, c3, c4, c5, c6, c7]) = tF T [c1, c2, c4, c3, c5, c6, c7] ^ 7 := by
  rw [tF_eq]
  have h : dL (ms8 T) 0 (uL [i, c1, c2, c3, c4, c5, c6, c7]) = tbl T (cd [0] [c1, c2, c4, c3, c5, c6, c7] 2 0) * (tbl T (cd [0] [c1, c2, c4, c3, c5, c6, c7] 2 0)
    * (tbl T (cd [0] [c1, c2, c4, c3, c5, c6, c7] 2 0) * (tbl T (cd [0] [c1, c2, c4, c3, c5, c6, c7] 2 0) * (tbl T (cd [0] [c1, c2, c4, c3, c5, c6, c7] 2 0)
    * (tbl T (cd [0] [c1, c2, c4, c3, c5, c6, c7] 2 0) * (tbl T (cd [0] [c1, c2, c4, c3, c5, c6, c7] 2 0) * 1)))))) := by
    simp only [dL, ms8, mB, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    rfl
  rw [h]; ring

/-- Weight of a bond to the favoured colour `0`. -/
def bF (c : Cert) (x y : ℕ) : ℕ :=
  cond (Nat.beq x y) (cond (Nat.beq x 0) c.A11 c.Aoo) (cond (Nat.beq x 0) c.A1o (cond (Nat.beq y 0) c.A1o c.Aod))

theorem bF_eq (c : Cert) (x y : ℕ) : bF c x y = bf c 0 x y := by
  simp only [bF, bf, nbeq, Bool.cond_decide]
  split_ifs <;> simp_all

/-- Sum over the colours of `x`; every numerator must be positive. -/
noncomputable def goF (c : Cert) (T : Tr) (D c1 c2 c3 c4 c5 c6 c7 : ℕ) (is : List ℕ) : ℕ → Bool :=
  @List.rec ℕ (fun _ => ℕ → Bool) (fun acc => Nat.ble acc c.B)
    (fun i _ ih acc => frcB (nF T i c1 c2 c3 c4 c5 c6 c7) fun N => cond (Nat.beq N 0) false
      (frcB (Nat.add acc (Nat.succ (Nat.div (Nat.mul (Nat.mul (Nat.mul (Nat.mul (bF c i c1) (bF c i c2)) (bF c i c4)) (cond (Nat.beq i 0) c.X 1000000)) N) D))) ih)) is

/-- The fast check of one pattern. -/
noncomputable def P8F (c : Cert) (T : Tr) : List ℕ → Bool
  | [c7, c6, c5, c3, c4, c2, c1] => frcB (tF T [c1, c2, c4, c3, c5, c6, c7]) fun d => cond (Nat.beq d 0) false
      (frcB (Nat.pow d 7) fun D => goF c T D c1 c2 c3 c4 c5 c6 c7 [0, 1, 2, 3, 4, 5, 6] 0)
  | _ => false

theorem goF_sound (c : Cert) (T : Tr) (D c1 c2 c3 c4 c5 c6 c7 : ℕ) (is : List ℕ) : ∀ acc, goF c T D c1 c2 c3 c4 c5 c6 c7 is acc = true →
    (∀ i ∈ is, 0 < nF T i c1 c2 c3 c4 c5 c6 c7) ∧ acc + (is.map fun i =>
      bf c 0 i c1 * bf c 0 i c2 * bf c 0 i c4 * (if i = 0 then c.X else 1000000) * nF T i c1 c2 c3 c4 c5 c6 c7 / D + 1).sum ≤ c.B := by
  induction is with
  | nil => intro acc h; exact ⟨by simp, by simpa using Nat.le_of_ble_eq_true h⟩
  | cons i is ih =>
    intro acc h
    have e : goF c T D c1 c2 c3 c4 c5 c6 c7 (i :: is) acc = frcB (nF T i c1 c2 c3 c4 c5 c6 c7) fun N => cond (Nat.beq N 0) false
      (frcB (acc + (bF c i c1 * bF c i c2 * bF c i c4 * (cond (Nat.beq i 0) c.X 1000000) * N / D + 1)) (goF c T D c1 c2 c3 c4 c5 c6 c7 is)) := rfl
    rw [e, frcB_eq] at h
    have hX : (cond (Nat.beq i 0) c.X 1000000) = if i = 0 then c.X else 1000000 := by cases i <;> rfl
    rcases Nat.eq_zero_or_pos (nF T i c1 c2 c3 c4 c5 c6 c7) with h0 | h0
    · rw [h0] at h; exact absurd (show false = true from h) Bool.false_ne_true
    · have h1 : Nat.beq (nF T i c1 c2 c3 c4 c5 c6 c7) 0 = false := by rw [nbeq, decide_eq_false h0.ne']
      rw [h1, Bool.cond_false, frcB_eq, bF_eq, bF_eq, bF_eq, hX] at h
      obtain ⟨h2, h3⟩ := ih _ h
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases List.mem_cons.1 hj with rfl | hj
        · exact h0
        · exact h2 j hj
      · rw [List.map_cons, List.sum_cons, ← add_assoc]; exact h3

theorem P8F_sound (c : Cert) (T : Tr) (d : List ℕ) (h : P8F c T d = true) : P8 c (ms8 T) 6 d = true := by
  unfold P8F at h
  split at h
  · next c7 c6 c5 c3 c4 c2 c1 =>
    rw [frcB_eq] at h
    rcases Nat.eq_zero_or_pos (tF T [c1, c2, c4, c3, c5, c6, c7]) with h0 | h0
    · rw [h0] at h; exact absurd (show false = true from h) Bool.false_ne_true
    · have h1 : Nat.beq (tF T [c1, c2, c4, c3, c5, c6, c7]) 0 = false := by rw [nbeq, decide_eq_false h0.ne']
      rw [h1, Bool.cond_false, frcB_eq] at h
      obtain ⟨h2, h3⟩ := goF_sound c T _ c1 c2 c3 c4 c5 c6 c7 _ _ h
      have hr : List.range (6 + 1) = [0, 1, 2, 3, 4, 5, 6] := rfl
      simp only [P8, num8, nF_eq, dF_eq, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, hr]
      refine ⟨fun i hi => ⟨h2 i hi, pow_pos h0 7⟩, ?_⟩
      rw [zero_add] at h3
      exact h3
  · exact absurd h Bool.false_ne_true

theorem chk_mono {P Q : List ℕ → Bool} (h : ∀ d, P d = true → Q d = true) (m : ℕ) : ∀ (k M : ℕ) (d : List ℕ), chk P m k M d = true → chk Q m k M d = true := by
  intro k
  induction k with
  | zero => intro M d; exact h d
  | succ k ih =>
    intro M d hc
    simp only [chk, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq] at hc ⊢
    exact ⟨fun c hcM => ih _ _ (hc.1 c hcM), hc.2.imp id fun h2 => ih _ _ h2⟩

theorem chk_fast {c : Cert} {T : Tr} (h : chk (P8F c T) 6 7 0 [] = true) : chk (P8 c (ms8 T) 6) 6 7 0 [] = true := chk_mono (P8F_sound c T) 6 _ _ _ h

end Potts
