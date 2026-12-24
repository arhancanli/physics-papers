/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTNumber
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Choose.Sum

/-!
# Closed walks on the cubic lattice

`c1 k = 2 cos(2π k / L)`. The mean of `(c1 p₀ + c1 p₁ + c1 p₂)^(2n)` over the torus of side `L > 2n` is the number of closed walks of `2n` steps,
`Wk n = C(2n, n) ∑_a C(n, a)² C(2a, a)` (`mom3`). `Wk_sum`: `∑_{n < 400} Wk n / 36^n ≤ 1.49304972`, evaluated by the kernel in integers (`wgo_le`); every
binomial comes from the one before it by one multiplication and one exact division.
-/

namespace Potts.LS
open Finset

section one
variable {L : ℕ} [NeZero L]

/-- `2 cos(2π k/L)`. -/
noncomputable def c1 (k : ZMod L) : ℝ := 2 * Real.cos (2 * Real.pi * k.val / L)

theorem ep1_c1 (k : ZMod L) : ep1 k = 2 - c1 k := rfl

theorem c1_chr (k : ZMod L) : ((c1 k : ℝ) : ℂ) = ZMod.stdAddChar k + ZMod.stdAddChar (-k) := by
  have h1 : ZMod.stdAddChar k = Complex.exp (((2 * Real.pi * k.val / L : ℝ) : ℂ) * Complex.I) := by
    have h : k = ((k.val : ℤ) : ZMod L) := by push_cast; exact (ZMod.natCast_zmod_val _).symm
    conv_lhs => rw [h, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  have h2 : ZMod.stdAddChar (-k) = Complex.exp (-((2 * Real.pi * k.val / L : ℝ) : ℂ) * Complex.I) := by
    have h : -k = ((-(k.val : ℤ) : ℤ) : ZMod L) := by push_cast; rw [ZMod.natCast_zmod_val]
    conv_lhs => rw [h, ZMod.stdAddChar_coe]
    congr 1; push_cast; ring
  rw [h1, h2, c1, Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos]; push_cast; ring

/-- The number of closed walks of `j` steps on `ℤ`. -/
def wm (j : ℕ) : ℕ := if Even j then j.choose (j / 2) else 0
theorem wm_two (a : ℕ) : wm (2 * a) = a.centralBinom := by rw [wm, if_pos (even_two_mul a), Nat.mul_div_cancel_left a two_pos, Nat.centralBinom]
theorem wm_odd {j : ℕ} (h : ¬ Even j) : wm j = 0 := if_neg h

theorem mom1 {j : ℕ} (hj : j < L) : ∑ k : ZMod L, c1 k ^ j = L * wm j := by
  apply Complex.ofReal_injective
  push_cast
  have h1 : ∀ k : ZMod L, ((c1 k : ℝ) : ℂ) ^ j
      = ∑ i ∈ range (j + 1), (j.choose i : ℂ) * ZMod.stdAddChar (k * ((i : ZMod L) - ((j - i : ℕ) : ZMod L))) := fun k => by
    rw [c1_chr, add_pow]
    refine sum_congr rfl fun i _ => ?_
    rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_nsmul_eq_pow, ← AddChar.map_add_eq_mul, mul_comm]
    congr 2
    simp only [nsmul_eq_mul]; ring
  have h2 : ∀ i ∈ range (j + 1), ∑ k : ZMod L, (j.choose i : ℂ) * ZMod.stdAddChar (k * ((i : ZMod L) - ((j - i : ℕ) : ZMod L)))
      = if 2 * i = j then (j.choose i : ℂ) * L else 0 := fun i hi => by
    have hi' := mem_range.1 hi
    rw [← mul_sum, AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar L), ZMod.card]
    have h3 : ((i : ZMod L) - ((j - i : ℕ) : ZMod L) = 0) ↔ 2 * i = j := by
      rw [sub_eq_zero, ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    by_cases h : 2 * i = j
    · rw [if_pos (h3.2 h), if_pos h]
    · rw [if_neg fun h' => h (h3.1 h'), if_neg h]; simp
  rw [sum_congr rfl fun k _ => h1 k, sum_comm, sum_congr rfl h2]
  by_cases he : Even j
  · obtain ⟨a, rfl⟩ := he
    rw [sum_eq_single a (fun b _ hb => if_neg (by omega)) fun h => absurd (mem_range.2 (by omega)) h, if_pos (two_mul a), wm, if_pos ⟨a, rfl⟩,
      show (a + a) / 2 = a by omega]
    ring
  · rw [wm_odd he, sum_eq_zero fun i _ => if_neg fun h => he ⟨i, by omega⟩]; simp
end one

theorem sum_even {f : ℕ → ℕ} (hf : ∀ i, ¬ Even i → f i = 0) (a : ℕ) : ∑ i ∈ range (2 * a + 1), f i = ∑ b ∈ range (a + 1), f (2 * b) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [show 2 * (a + 1) + 1 = 2 * a + 1 + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih, sum_range_succ _ (a + 1),
      hf (2 * a + 1) (by rw [Nat.not_even_iff_odd]; exact ⟨a, rfl⟩), add_zero, show 2 * a + 1 + 1 = 2 * (a + 1) by ring]

theorem choose_id (a b : ℕ) : (2 * (a + b)).choose (2 * a) * a.centralBinom * b.centralBinom = (a + b).centralBinom * (a + b).choose a ^ 2 := by
  have h : ((2 * a + 2 * b).choose (2 * a) * (a + a).choose a * (b + b).choose b : ℚ) = ((a + b) + (a + b)).choose (a + b) * (a + b).choose a ^ 2 := by
    rw [Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose, Nat.cast_add_choose,
      show a + b + (a + b) = 2 * a + 2 * b by ring, ← two_mul, ← two_mul]
    have h1 := Nat.factorial_ne_zero
    have e1 : ((2 * a).factorial : ℚ) ≠ 0 := by exact_mod_cast h1 _
    have e2 : ((2 * b).factorial : ℚ) ≠ 0 := by exact_mod_cast h1 _
    have e3 : (a.factorial : ℚ) ≠ 0 := by exact_mod_cast h1 _
    have e4 : (b.factorial : ℚ) ≠ 0 := by exact_mod_cast h1 _
    have e5 : ((a + b).factorial : ℚ) ≠ 0 := by exact_mod_cast h1 _
    field_simp
  simp only [Nat.centralBinom, two_mul, mul_add] at h ⊢
  rw [show a + b + (a + b) = a + a + (b + b) by ring] at h
  exact_mod_cast h

theorem conv_two (j : ℕ) : ∑ i ∈ range (j + 1), wm i * wm (j - i) * j.choose i = wm j ^ 2 := by
  by_cases hj : Even j
  · obtain ⟨a, rfl⟩ := hj
    have hs : a.centralBinom ^ 2 = ∑ b ∈ range (a + 1), a.centralBinom * a.choose b ^ 2 := by
      rw [← mul_sum, Nat.sum_range_choose_sq, sq]; rfl
    rw [← two_mul, sum_even (fun i hi => by rw [wm_odd hi, zero_mul, zero_mul]), wm_two, hs]
    refine sum_congr rfl fun b hb => ?_
    obtain ⟨c, rfl⟩ : ∃ c, a = b + c := ⟨a - b, by have := mem_range.1 hb; omega⟩
    rw [wm_two, show 2 * (b + c) - 2 * b = 2 * c by omega, wm_two, ← choose_id]; ring
  · rw [wm_odd hj, sum_eq_zero fun i hi => ?_, zero_pow two_ne_zero]
    have hi' := mem_range.1 hi
    by_cases h : Even i
    · have : ¬ Even (j - i) := fun h' => hj (by have := h.add h'; rwa [Nat.add_sub_cancel' (by omega)] at this)
      rw [wm_odd this, mul_zero, zero_mul]
    · rw [wm_odd h, zero_mul, zero_mul]

/-- One term of the sum. -/
def Tk (n a : ℕ) : ℕ := n.choose a ^ 2 * a.centralBinom
/-- The number of closed walks of `2 n` steps on the cubic lattice. -/
def Wk (n : ℕ) : ℕ := n.centralBinom * ∑ a ∈ range (n + 1), Tk n a

theorem conv_three (n : ℕ) : ∑ i ∈ range (2 * n + 1), wm i ^ 2 * wm (2 * n - i) * (2 * n).choose i = Wk n := by
  rw [sum_even (fun i hi => by rw [wm_odd hi]; simp), Wk, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  obtain ⟨c, rfl⟩ : ∃ c, n = b + c := ⟨n - b, by have := mem_range.1 hb; omega⟩
  rw [wm_two, show 2 * (b + c) - 2 * b = 2 * c by omega, wm_two, Tk, ← mul_assoc, ← choose_id]; ring

section three
variable {L : ℕ} [NeZero L]

theorem mom2 {j : ℕ} (hj : j < L) : ∑ k : ZMod L, ∑ l : ZMod L, (c1 k + c1 l) ^ j = (L : ℝ) ^ 2 * (wm j : ℝ) ^ 2 := by
  have h1 : ∑ k : ZMod L, ∑ l : ZMod L, (c1 k + c1 l) ^ j
      = ∑ i ∈ range (j + 1), (∑ k : ZMod L, c1 k ^ i) * (∑ l : ZMod L, c1 l ^ (j - i)) * j.choose i := by
    simp only [add_pow]
    rw [sum_congr rfl fun k _ => sum_comm, sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul_sum, sum_mul]
    exact sum_congr rfl fun k _ => (sum_mul _ _ _).symm
  rw [h1, sum_congr rfl fun i hi => by rw [mom1 (show i < L by have := mem_range.1 hi; omega), mom1 (show j - i < L by omega)]]
  have h2 : ((∑ i ∈ range (j + 1), wm i * wm (j - i) * j.choose i : ℕ) : ℝ) = ((wm j ^ 2 : ℕ) : ℝ) := by rw [conv_two]
  push_cast at h2
  rw [← h2, mul_sum]
  exact sum_congr rfl fun i _ => by ring

theorem sum_tr {M : Type*} [AddCommMonoid M] (f : ZMod L → ZMod L → ZMod L → M) :
    ∑ p : Tr L, f (p 0) (p 1) (p 2) = ∑ i, ∑ j, ∑ k, f i j k := by
  let e : Tr L ≃ ZMod L × ZMod L × ZMod L := ⟨fun b => (b 0, b 1, b 2), fun t => ![t.1, t.2.1, t.2.2],
    fun b => by funext j; fin_cases j <;> rfl, fun t => rfl⟩
  refine (Fintype.sum_equiv e _ (fun t => f t.1 t.2.1 t.2.2) (fun b => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Fintype.sum_prod_type _

/-- Closed walks as a mean over the momenta. -/
theorem mom3 {n : ℕ} (hn : 2 * n < L) : ∑ p : Tr L, (c1 (p 0) + c1 (p 1) + c1 (p 2)) ^ (2 * n) = (L : ℝ) ^ 3 * Wk n := by
  rw [sum_tr fun i j k => (c1 i + c1 j + c1 k) ^ (2 * n)]
  have h1 : ∑ i : ZMod L, ∑ j : ZMod L, ∑ k : ZMod L, (c1 i + c1 j + c1 k) ^ (2 * n)
      = ∑ a ∈ range (2 * n + 1), (∑ i : ZMod L, ∑ j : ZMod L, (c1 i + c1 j) ^ a) * (∑ k : ZMod L, c1 k ^ (2 * n - a)) * (2 * n).choose a := by
    simp only [fun i j k : ZMod L => add_pow (c1 i + c1 j) (c1 k) (2 * n)]
    rw [sum_congr rfl fun i _ => (sum_congr rfl fun j _ => sum_comm).trans sum_comm, sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_mul, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => (sum_mul _ _ _).symm
  rw [h1, sum_congr rfl fun a ha => by rw [mom2 (show a < L by have := mem_range.1 ha; omega), mom1 (show 2 * n - a < L by omega)]]
  have h2 : ((∑ i ∈ range (2 * n + 1), wm i ^ 2 * wm (2 * n - i) * (2 * n).choose i : ℕ) : ℝ) = (Wk n : ℝ) := by rw [conv_three]
  push_cast at h2
  rw [← h2, mul_sum]
  exact sum_congr rfl fun i _ => by ring
end three

section kernel
/-- `f v`, but the kernel evaluates `v` first. -/
noncomputable def frc (v : ℕ) (f : ℕ → ℕ) : ℕ := @Nat.rec (fun _ => ℕ) (f Nat.zero) (fun k _ => f (Nat.succ k)) v
theorem frc_eq (v : ℕ) (f : ℕ → ℕ) : frc v f = f v := by cases v <;> rfl

/-- Row `n`: adds `fuel` terms, `t` is the term number `j`. -/
noncomputable def rgo (n fuel : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ acc => acc)
    (fun _ ih j t acc => frc (Nat.div (Nat.mul t (Nat.mul (Nat.pow (Nat.sub n j) 2) (Nat.mul 2 (Nat.add (Nat.mul 2 j) 1)))) (Nat.pow (Nat.add j 1) 3)) fun t' =>
      frc (Nat.add acc t) fun acc' => frc (Nat.add j 1) fun j' => ih j' t' acc') fuel

theorem rgo_succ (n f j t acc : ℕ) : rgo n (f + 1) j t acc = rgo n f (j + 1) (t * ((n - j) ^ 2 * (2 * (2 * j + 1))) / (j + 1) ^ 3) (acc + t) := by
  have h : rgo n (f + 1) j t acc = frc (t * ((n - j) ^ 2 * (2 * (2 * j + 1))) / (j + 1) ^ 3) fun t' =>
      frc (acc + t) fun acc' => frc (j + 1) fun j' => rgo n f j' t' acc' := rfl
  rw [h, frc_eq, frc_eq, frc_eq]

theorem Tk_succ (n j : ℕ) : Tk n j * ((n - j) ^ 2 * (2 * (2 * j + 1))) / (j + 1) ^ 3 = Tk n (j + 1) := by
  refine Nat.div_eq_of_eq_mul_left (by positivity) ?_
  have h1 := Nat.choose_succ_right_eq n j
  have h2 := Nat.succ_mul_centralBinom_succ j
  calc Tk n j * ((n - j) ^ 2 * (2 * (2 * j + 1))) = (n.choose j * (n - j)) ^ 2 * (2 * (2 * j + 1) * j.centralBinom) := by rw [Tk]; ring
    _ = Tk n (j + 1) * (j + 1) ^ 3 := by rw [← h1, ← h2, Tk]; ring

theorem rgo_eq (n f : ℕ) : ∀ j acc, rgo n f j (Tk n j) acc = acc + ∑ i ∈ range f, Tk n (j + i) := by
  induction f with
  | zero => intro j acc; simp [rgo]
  | succ f ih =>
    intro j acc
    rw [rgo_succ, Tk_succ, ih, sum_range_succ', add_zero, add_assoc]
    congr 1
    rw [add_comm]
    exact congrArg (· + Tk n j) (sum_congr rfl fun i _ => by rw [show j + 1 + i = j + (i + 1) by ring])

/-- The sum over the rows, in units of `10⁻²⁰`, rounded upwards. `cb = C(2n, n)`, `pw = 36^n`. -/
noncomputable def wgo (fuel : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ :=
  @Nat.rec (fun _ => ℕ → ℕ → ℕ → ℕ → ℕ) (fun _ _ _ acc => acc)
    (fun _ ih n cb pw acc => frc (Nat.add acc (Nat.add (Nat.div (Nat.mul 100000000000000000000 (Nat.mul cb (rgo n (Nat.add n 1) 0 1 0))) pw) 1)) fun acc' =>
      frc (Nat.div (Nat.mul cb (Nat.mul 2 (Nat.add (Nat.mul 2 n) 1))) (Nat.add n 1)) fun cb' =>
        frc (Nat.mul pw 36) fun pw' => frc (Nat.add n 1) fun n' => ih n' cb' pw' acc') fuel

theorem wgo_succ (f n cb pw acc : ℕ) : wgo (f + 1) n cb pw acc = wgo f (n + 1) (cb * (2 * (2 * n + 1)) / (n + 1)) (pw * 36)
    (acc + (100000000000000000000 * (cb * rgo n (n + 1) 0 1 0) / pw + 1)) := by
  have h : wgo (f + 1) n cb pw acc = frc (acc + (100000000000000000000 * (cb * rgo n (n + 1) 0 1 0) / pw + 1)) fun acc' =>
      frc (cb * (2 * (2 * n + 1)) / (n + 1)) fun cb' => frc (pw * 36) fun pw' => frc (n + 1) fun n' => wgo f n' cb' pw' acc' := rfl
  rw [h, frc_eq, frc_eq, frc_eq, frc_eq]

theorem wgo_ge (f : ℕ) : ∀ n acc : ℕ, (acc : ℝ) + 100000000000000000000 * ∑ i ∈ range f, (Wk (n + i) : ℝ) / 36 ^ (n + i)
    ≤ (wgo f n n.centralBinom (36 ^ n) acc : ℕ) := by
  induction f with
  | zero => intro n acc; simp [wgo]
  | succ f ih =>
    intro n acc
    have h1 : n.centralBinom * (2 * (2 * n + 1)) / (n + 1) = (n + 1).centralBinom :=
      Nat.div_eq_of_eq_mul_left (Nat.succ_pos n) (by have := Nat.succ_mul_centralBinom_succ n; rw [mul_comm _ (n + 1), this]; ring)
    have h2 : n.centralBinom * rgo n (n + 1) 0 1 0 = Wk n := by
      have e : rgo n (n + 1) 0 1 0 = rgo n (n + 1) 0 (Tk n 0) 0 := by rw [show Tk n 0 = 1 by simp [Tk]]
      rw [e, rgo_eq, Wk]; simp only [zero_add]
    rw [wgo_succ, h1, h2, ← pow_succ]
    refine le_trans ?_ (ih (n + 1) _)
    have h3 : (100000000000000000000 : ℝ) * ((Wk n : ℝ) / 36 ^ n) ≤ ((100000000000000000000 * Wk n / 36 ^ n + 1 : ℕ) : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      have := (Nat.lt_div_mul_add (a := 100000000000000000000 * Wk n) (show 0 < 36 ^ n by positivity)).le
      have h4 : 100000000000000000000 * Wk n ≤ (100000000000000000000 * Wk n / 36 ^ n + 1) * 36 ^ n := by rw [add_mul, one_mul]; exact this
      exact_mod_cast h4
    rw [sum_range_succ', add_zero, mul_add]
    rw [sum_congr rfl fun i _ => by rw [show n + (i + 1) = n + 1 + i by ring]]
    push_cast at h3 ⊢
    linarith

/-- The certificate: about `80000` steps in the kernel. -/
theorem wgo_le : wgo 400 0 1 1 0 ≤ 149304972000000000000 := by decide +kernel

/-- The first `400` terms. -/
theorem Wk_sum : ∑ n ∈ range 400, (Wk n : ℝ) / 36 ^ n ≤ 149304972 / 100000000 := by
  have h := wgo_ge 400 0 0
  simp only [zero_add, Nat.cast_zero, pow_zero, Nat.centralBinom_zero] at h
  have h2 : ((wgo 400 0 1 1 0 : ℕ) : ℝ) ≤ 149304972000000000000 := by exact_mod_cast wgo_le
  linarith
end kernel
end Potts.LS
