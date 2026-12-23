/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PT3Excl
import PT3Sym
import PT3Pattern

/-!
# The certificate on six corners of the cube

Sites: `x` (corner 0), its neighbours `y₁, y₂, y₃` (corners 1, 2, 4), `z` (corner 3, neighbour of `y₁` and `y₂`) and `w` (corner 7, below `z`).
A certificate has two tables of positive integers, indexed by patterns of 4 and of 5 colours. The first compares the path `w z y₁ x` with its image
`z y₁ x y₃`, the second the sites `y₁ y₂ y₃ z w` with their image `y₃ y₁ w x y₂`; both maps are symmetries of the cube, so the logarithm of the quotients has
mean 0. `six`: finitely many comparisons of integers (`chk`) and seven comparisons of numbers give the jump.
-/

open Finset Function

namespace Potts

/-- The numbers of a certificate; `A11 ... X` are upper bounds in units of `10⁻⁶`, `B` is in units of `10⁻²⁴`; `t1`, `t2` are tables with 40 bits per entry. -/
structure Cert where
  (A11 A1o Aoo Aod X B t1 t2 : ℕ)

def tb (t i : ℕ) : ℕ := (t >>> (40 * i)) % 1099511627776

section defs
variable {C : Type*} [DecidableEq C] (c : Cert)

/-- Weight of a bond. -/
def bf (z x y : C) : ℕ := if x = y then (if x = z then c.A11 else c.Aoo) else if x = z ∨ y = z then c.A1o else c.Aod

def T1a (z x a e f : C) : ℕ := tb c.t1 (cd [z] [a, e, f, x] 2 0)
def T1b (z x a d e : C) : ℕ := tb c.t1 (cd [z] [x, a, e, d] 2 0)
def T2a (z a b d e f : C) : ℕ := tb c.t2 (cd [z] [a, b, d, e, f] 2 0)
def T2b (z x a b d f : C) : ℕ := tb c.t2 (cd [z] [d, a, f, x, b] 2 0)

def num (z x a b d e f : C) : ℕ := bf c z x a * bf c z x b * bf c z x d * (if x = z then c.X else 1000000) * (T1a c z x a e f * T2a c z a b d e f)
def den (z x a b d e f : C) : ℕ := T1b c z x a d e * T2b c z x a b d f

variable {D : Type*} [DecidableEq D] {g : C → D} (hg : Injective g)
include hg

theorem num_map (z x a b d e f : C) : num c (g z) (g x) (g a) (g b) (g d) (g e) (g f) = num c z x a b d e f := by
  have h1 := cd_map hg [a, e, f, x] [z] 2 0
  have h2 := cd_map hg [a, b, d, e, f] [z] 2 0
  simp only [List.map_cons, List.map_nil] at h1 h2
  simp only [num, bf, T1a, T2a, h1, h2, hg.eq_iff]

theorem den_map (z x a b d e f : C) : den c (g z) (g x) (g a) (g b) (g d) (g e) (g f) = den c z x a b d e f := by
  have h1 := cd_map hg [x, a, e, d] [z] 2 0
  have h2 := cd_map hg [d, a, f, x, b] [z] 2 0
  simp only [List.map_cons, List.map_nil] at h1 h2
  simp only [den, T1b, T2b, h1, h2]
end defs

/-- The check for one pattern of the five sites other than `x`. -/
def P6 (c : Cert) (m : ℕ) : List ℕ → Bool
  | [f, e, d, b, a] => (List.range (m + 1)).all (fun i => decide (0 < num c 0 i a b d e f) && decide (0 < den c 0 i a b d e f))
      && decide (((List.range (m + 1)).map fun i => num c 0 i a b d e f / den c 0 i a b d e f + 1).sum ≤ c.B)
  | _ => false

section
variable {m : ℕ}

/-- The function with mean 0. -/
noncomputable def phi6 (c : Cert) (u : Fin 8 → Option (Fin m)) : ℝ :=
  (Real.log (T1a c none (u 0) (u 1) (u 3) (u 7)) - Real.log (T1b c none (u 0) (u 1) (u 4) (u 3)))
    + (Real.log (T2a c none (u 1) (u 2) (u 4) (u 3) (u 7)) - Real.log (T2b c none (u 0) (u 1) (u 2) (u 4) (u 7)))

def rot3 : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩

theorem cv_phi6 (c : Cert) (n : ℕ) [NeZero n] (w ζ : ℝ) : cv w ζ n (phi6 (m := m) c) = 0 := by
  have s1 : CSym (flp 2 ∘ axp rot3) := (csym_flp 2).comp (csym_axp rot3)
  have s2 : CSym ((flp 0 ∘ flp 2) ∘ axp (Equiv.swap 1 2)) := ((csym_flp 0).comp (csym_flp 2)).comp (csym_axp _)
  have e1 := s1 m n w ζ fun u => Real.log (T1a c none (u 0) (u 1) (u 3) (u 7))
  have e2 := s2 m n w ζ fun u => Real.log (T2a c none (u 1) (u 2) (u 4) (u 3) (u 7))
  have p1 : (flp 2 ∘ axp rot3) 0 = 4 ∧ (flp 2 ∘ axp rot3) 1 = 0 ∧ (flp 2 ∘ axp rot3) 3 = 1 ∧ (flp 2 ∘ axp rot3) 7 = 3 := by decide +kernel
  have p2 : ((flp 0 ∘ flp 2) ∘ axp (Equiv.swap 1 2)) 1 = 4 ∧ ((flp 0 ∘ flp 2) ∘ axp (Equiv.swap 1 2)) 2 = 1 ∧ ((flp 0 ∘ flp 2) ∘ axp (Equiv.swap 1 2)) 4 = 7
      ∧ ((flp 0 ∘ flp 2) ∘ axp (Equiv.swap 1 2)) 3 = 0 ∧ ((flp 0 ∘ flp 2) ∘ axp (Equiv.swap 1 2)) 7 = 2 := by decide +kernel
  simp only [comp_apply (f := fun i : Fin 8 => _), Function.comp_def] at e1 e2 p1 p2
  simp only [p1.1, p1.2.1, p1.2.2.1, p1.2.2.2] at e1
  simp only [p2.1, p2.2.1, p2.2.2.1, p2.2.2.2.1, p2.2.2.2.2] at e2
  have h : cv w ζ n (phi6 (m := m) c) = (cv w ζ n (fun u : Fin 8 → Option (Fin m) => Real.log (T1a c none (u 0) (u 1) (u 3) (u 7)))
      - cv w ζ n fun u : Fin 8 → Option (Fin m) => Real.log (T1b c none (u 0) (u 1) (u 4) (u 3)))
      + (cv w ζ n (fun u : Fin 8 → Option (Fin m) => Real.log (T2a c none (u 1) (u 2) (u 4) (u 3) (u 7)))
      - cv w ζ n fun u : Fin 8 → Option (Fin m) => Real.log (T2b c none (u 0) (u 1) (u 2) (u 4) (u 7))) := by
    have : phi6 (m := m) c = fun u => (Real.log (T1a c none (u 0) (u 1) (u 3) (u 7)) + -1 * Real.log (T1b c none (u 0) (u 1) (u 4) (u 3)))
        + (Real.log (T2a c none (u 1) (u 2) (u 4) (u 3) (u 7)) + -1 * Real.log (T2b c none (u 0) (u 1) (u 2) (u 4) (u 7))) := by
      funext u; simp only [phi6]; ring
    rw [this]; unfold cv
    simp only [av_add, av_const_mul]; ring
  have f1 : cv w ζ n (fun u : Fin 8 → Option (Fin m) => Real.log (T1b c none (u 0) (u 1) (u 4) (u 3)))
      = cv w ζ n fun u : Fin 8 → Option (Fin m) => Real.log (T1a c none (u 0) (u 1) (u 3) (u 7)) := e1
  have f2 : cv w ζ n (fun u : Fin 8 → Option (Fin m) => Real.log (T2b c none (u 0) (u 1) (u 2) (u 4) (u 7)))
      = cv w ζ n fun u : Fin 8 → Option (Fin m) => Real.log (T2a c none (u 1) (u 2) (u 4) (u 3) (u 7)) := e2
  rw [h, f1, f2]; ring

theorem bf_le (c : Cert) {w l J : ℝ} (hw : 0 < w) (hm : 1 ≤ m)
    (h11 : (1 + w) * Real.exp (l * J / 3 * (m / (w * (w + m + 1)))) ≤ c.A11 / 1000000)
    (h1o : Real.exp (l * J / 3 * (1 + m / (w * (w + m + 1)))) ≤ c.A1o / 1000000)
    (hoo : (1 + w) * Real.exp (l * J / 3 * (m / (w * (w + m + 1)) * (1 + w / m) / (1 + w))) ≤ c.Aoo / 1000000)
    (hod : Real.exp (l * J / 3 * (m / (w * (w + m + 1)) * (1 + w / m))) ≤ c.Aod / 1000000) (x y : Option (Fin m)) :
    Real.exp (Real.log (1 + w) * (if x = y then 1 else 0) + l * J / 3 * Psi w x y) ≤ bf c none x y / 1000000 := by
  have hc : cw (Fin m) w = m / (w * (w + m + 1)) := by rw [cw, Fintype.card_fin]
  have h1w : (1 + w) ≠ 0 := by linarith
  have hlog : ∀ t, Real.exp (Real.log (1 + w) * 1 + t) = (1 + w) * Real.exp t := fun t => by rw [Real.exp_add, mul_one, Real.exp_log (by linarith)]
  rcases x with _ | x <;> rcases y with _ | y
  · simp only [if_true, hlog, bf, Psi, Pq, Wq, sub_self, hc]
    have e : (0 : ℝ) ^ 2 + m / (w * (w + m + 1)) * (1 + w) / (1 + w) = m / (w * (w + m + 1)) := by rw [mul_div_assoc, div_self h1w]; ring
    rw [e]; exact h11
  · simpa [bf, Psi, Pq, Wq, fav, hc] using h1o
  · simpa [bf, Psi, Pq, Wq, fav, hc] using h1o
  · by_cases h : x = y
    · subst h
      simp only [if_true, hlog, bf, Psi, Pq, Wq, sub_self, hc, Fintype.card_fin]
      simpa using hoo
    · simpa [bf, Psi, Pq, Wq, fav, hc, h] using hod

theorem alg6 (p q r s t1 t2 : ℝ) {b1 b2 : ℝ} (h1 : b1 ≠ 0) (h2 : b2 ≠ 0) :
    p / 1000000 * (q / 1000000) * (r / 1000000) * (s / 1000000) * (t1 / b1 * (t2 / b2)) = p * q * r * s * (t1 * t2) / (b1 * b2) / 10 ^ 24 := by
  field_simp; norm_num; ring

theorem En_le {w a l J : ℝ} {u : Fin 8 → Option (Fin m)} {x y1 y2 y3 : Option (Fin m)} (h0 : u 0 = x) (h1 : u 1 = y1) (h2 : u 2 = y2) (h4 : u 4 = y3)
    {b1 b2 b3 b4 : ℕ}
    (e1 : Real.exp (Real.log (1 + w) * (if x = y1 then 1 else 0) + l * J / 3 * Psi w x y1) ≤ b1 / 1000000)
    (e2 : Real.exp (Real.log (1 + w) * (if x = y2 then 1 else 0) + l * J / 3 * Psi w x y2) ≤ b2 / 1000000)
    (e3 : Real.exp (Real.log (1 + w) * (if x = y3 then 1 else 0) + l * J / 3 * Psi w x y3) ≤ b3 / 1000000)
    (e4 : Real.exp ((a - l) * fav x) ≤ b4 / 1000000) :
    Real.exp (En w a l J u) ≤ (b1 : ℝ) / 1000000 * (b2 / 1000000) * (b3 / 1000000) * (b4 / 1000000) := by
  have e : En w a l J u = (Real.log (1 + w) * (if x = y1 then 1 else 0) + l * J / 3 * Psi w x y1) + (Real.log (1 + w) * (if x = y2 then 1 else 0) + l * J / 3 * Psi w x y2)
      + (Real.log (1 + w) * (if x = y3 then 1 else 0) + l * J / 3 * Psi w x y3) + (a - l) * fav x := by
    simp only [En, h0, h1, h2, h4]; ring
  rw [e, Real.exp_add, Real.exp_add, Real.exp_add]
  have p1 : (0 : ℝ) ≤ (b1 : ℝ) / 1000000 := by positivity
  have p2 : (0 : ℝ) ≤ (b2 : ℝ) / 1000000 := by positivity
  have p3 : (0 : ℝ) ≤ (b3 : ℝ) / 1000000 := by positivity
  exact mul_le_mul (mul_le_mul (mul_le_mul e1 e2 (Real.exp_pos _).le p1) e3 (Real.exp_pos _).le (mul_nonneg p1 p2)) e4 (Real.exp_pos _).le
    (mul_nonneg (mul_nonneg p1 p2) p3)

/-- **The certificate on six corners gives the jump.** -/
theorem six (hm : 1 ≤ m) {w₀ δ Tb a l : ℝ} (c : Cert) (hw0 : 0 < w₀) (hδ : 0 ≤ δ)
    (hK : 3 / 2 * (25287 / 100000) * (m : ℝ) ≤ (1 / 4 - δ ^ 2) * (w₀ * (w₀ + m + 1))) (hT : Tq (m + 1 : ℕ) w₀ ≤ Tb) (hl : 0 ≤ l)
    (h11 : (1 + w₀) * Real.exp (l * (25287 / 100000) / 3 * (m / (w₀ * (w₀ + m + 1)))) ≤ c.A11 / 1000000)
    (h1o : Real.exp (l * (25287 / 100000) / 3 * (1 + m / (w₀ * (w₀ + m + 1)))) ≤ c.A1o / 1000000)
    (hoo : (1 + w₀) * Real.exp (l * (25287 / 100000) / 3 * (m / (w₀ * (w₀ + m + 1)) * (1 + w₀ / m) / (1 + w₀))) ≤ c.Aoo / 1000000)
    (hod : Real.exp (l * (25287 / 100000) / 3 * (m / (w₀ * (w₀ + m + 1)) * (1 + w₀ / m))) ≤ c.Aod / 1000000)
    (hX : Real.exp (a - l) ≤ c.X / 1000000) (hB : 0 < c.B) (hchk : chk (P6 c m) m 5 0 [] = true)
    (e1 : (c.B : ℝ) / 10 ^ 24 * Real.exp (l * (1 / 2 + δ) ^ 2 - a * (1 / 2 + δ)) < ((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3)
    (e2 : (c.B : ℝ) / 10 ^ 24 * Real.exp (l * Tb ^ 2 - a * Tb) < ((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3) : WeakJumpStatement (m + 1) δ := by
  have hBr : (0 : ℝ) < (c.B : ℝ) / 10 ^ 24 := by have : (0 : ℝ) < c.B := by exact_mod_cast hB
                                                 positivity
  have hend : ∀ t : ℝ, (c.B : ℝ) / 10 ^ 24 * Real.exp (l * t ^ 2 - a * t) < ((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3 →
      Real.log ((c.B : ℝ) / 10 ^ 24) - a * t + l * t ^ 2 < Real.log (((m + 1 : ℕ) : ℝ) * (1 + w₀ / (m + 1 : ℕ)) ^ 3) := fun t h => by
    have h1 := Real.log_lt_log (mul_pos hBr (Real.exp_pos _)) h
    rw [Real.log_mul hBr.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    linarith
  refine weak_jump_of_cert hm hw0 hδ hK hT hl hBr (phi6 c) (fun k ζ => (cv_phi6 c (2 ^ k) w₀ ζ).ge) (fun u => ?_) (hend _ e1) (hend _ e2)
  obtain ⟨g, hg, hg0, hsum, hP⟩ := pattern_of_chk hchk [u 1, u 2, u 4, u 3, u 7] rfl
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append, P6, Bool.and_eq_true, List.all_eq_true,
    List.mem_range, decide_eq_true_eq] at hP
  obtain ⟨hpos, hle⟩ := hP
  have key : ∀ x : Option (Fin m), Real.exp (En w₀ a l (25287 / 100000) (update u 0 x) + phi6 c (update u 0 x))
      ≤ (fun i : ℕ => ((num c 0 i (g (u 1)) (g (u 2)) (g (u 4)) (g (u 3)) (g (u 7)) / den c 0 i (g (u 1)) (g (u 2)) (g (u 4)) (g (u 3)) (g (u 7)) + 1 : ℕ) : ℝ) / 10 ^ 24) (g x) := by
    intro x
    have hx : g x < m + 1 := by
      have h1 := hsum fun i => if i = g x then 1 else 0
      by_contra hcon
      have h3 : ∑ i ∈ range (m + 1), (if i = g x then (1 : ℝ) else 0) = 0 :=
        sum_eq_zero fun i hi => if_neg (by have := mem_range.1 hi; omega)
      rw [h3] at h1
      have h2 : (0 : ℝ) < ∑ c, if g c = g x then (1 : ℝ) else 0 := sum_pos' (fun _ _ => by split_ifs <;> norm_num) ⟨x, mem_univ _, by simp⟩
      linarith
    obtain ⟨n0, d0⟩ := hpos _ hx
    dsimp only
    have en := num_map c hg none x (u 1) (u 2) (u 4) (u 3) (u 7)
    have ed := den_map c hg none x (u 1) (u 2) (u 4) (u 3) (u 7)
    rw [hg0] at en ed
    rw [en] at n0 ⊢
    rw [ed] at d0 ⊢
    set A := num c none x (u 1) (u 2) (u 4) (u 3) (u 7) with hA
    set E := den c none x (u 1) (u 2) (u 4) (u 3) (u 7) with hE
    have hd0 : (0 : ℝ) < E := by exact_mod_cast d0
    have h1 : (A : ℝ) / E ≤ ((A / E + 1 : ℕ) : ℝ) := by
      rw [div_le_iff₀ hd0]; exact_mod_cast (Nat.lt_div_mul_add d0).le.trans (by rw [add_mul, one_mul])
    refine le_trans ?_ (div_le_div_of_nonneg_right h1 (by positivity))
    have u0 : update u 0 x 0 = x := update_self ..
    have ui : ∀ i : Fin 8, i ≠ 0 → update u 0 x i = u i := fun i hi => update_of_ne hi _ _
    have hT1a : 0 < T1a c none x (u 1) (u 3) (u 7) := Nat.pos_of_ne_zero fun h => by rw [hA, num, h] at n0; simp at n0
    have hT2a : 0 < T2a c none (u 1) (u 2) (u 4) (u 3) (u 7) := Nat.pos_of_ne_zero fun h => by rw [hA, num, h] at n0; simp at n0
    have hT1b : 0 < T1b c none x (u 1) (u 4) (u 3) := Nat.pos_of_ne_zero fun h => by rw [hE, den, h] at d0; simp at d0
    have hT2b : 0 < T2b c none x (u 1) (u 2) (u 4) (u 7) := Nat.pos_of_ne_zero fun h => by rw [hE, den, h] at d0; simp at d0
    have hphi : Real.exp (phi6 c (update u 0 x)) = (T1a c none x (u 1) (u 3) (u 7) : ℝ) / T1b c none x (u 1) (u 4) (u 3)
        * ((T2a c none (u 1) (u 2) (u 4) (u 3) (u 7) : ℝ) / T2b c none x (u 1) (u 2) (u 4) (u 7)) := by
      simp only [phi6, u0, ui 1 (by decide), ui 2 (by decide), ui 3 (by decide), ui 4 (by decide), ui 7 (by decide)]
      rw [Real.exp_add, Real.exp_sub, Real.exp_sub, Real.exp_log (by exact_mod_cast hT1a), Real.exp_log (by exact_mod_cast hT1b),
        Real.exp_log (by exact_mod_cast hT2a), Real.exp_log (by exact_mod_cast hT2b)]
    have b1 := bf_le c hw0 hm h11 h1o hoo hod x (u 1)
    have b2 := bf_le c hw0 hm h11 h1o hoo hod x (u 2)
    have b3 := bf_le c hw0 hm h11 h1o hoo hod x (u 4)
    have b4 : Real.exp ((a - l) * fav x) ≤ ((if x = none then c.X else 1000000 : ℕ) : ℝ) / 1000000 := by
      rcases x with _ | x
      · simpa [fav] using hX
      · simp [fav]
    have hEn := En_le (w := w₀) (a := a) (l := l) (J := 25287 / 100000) (u := update u 0 x) (x := x) (y1 := u 1) (y2 := u 2) (y3 := u 4)
      u0 (ui 1 (by decide)) (ui 2 (by decide)) (ui 4 (by decide)) b1 b2 b3 b4
    rw [Real.exp_add, hphi]
    refine (mul_le_mul_of_nonneg_right hEn (by positivity)).trans (le_of_eq ?_)
    have hAr : (A : ℝ) = (bf c none x (u 1) : ℝ) * bf c none x (u 2) * bf c none x (u 4) * ((if x = none then c.X else 1000000 : ℕ) : ℝ)
        * (T1a c none x (u 1) (u 3) (u 7) * T2a c none (u 1) (u 2) (u 4) (u 3) (u 7)) := by rw [hA, num]; simp only [Nat.cast_mul]
    have hEr : (E : ℝ) = (T1b c none x (u 1) (u 4) (u 3) : ℝ) * T2b c none x (u 1) (u 2) (u 4) (u 7) := by rw [hE, den]; simp only [Nat.cast_mul]
    rw [hAr, hEr]
    exact alg6 _ _ _ _ _ _ (by exact_mod_cast hT1b.ne') (by exact_mod_cast hT2b.ne')
  have hs := hsum fun i : ℕ => ((num c 0 i (g (u 1)) (g (u 2)) (g (u 4)) (g (u 3)) (g (u 7)) / den c 0 i (g (u 1)) (g (u 2)) (g (u 4)) (g (u 3)) (g (u 7)) + 1 : ℕ) : ℝ) / 10 ^ 24
  refine (sum_le_sum fun x _ => key x).trans (hs.le.trans ?_)
  rw [← sum_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Nat.cast_sum]
  refine Nat.cast_le.2 (le_trans (le_of_eq ?_) hle)
  first
    | rfl
    | (rw [Finset.sum_range, ← List.sum_ofFn]; congr 1; apply List.ext_getElem <;> simp)
end

/-- An upper bound of the exponential by a rational number. -/
theorem exp_ub {x y : ℝ} (hx : |x| ≤ 8) (h : (∑ i ∈ range 8, (x / 8) ^ i / (i.factorial : ℝ) + (x / 8) ^ 8 * (9 * (40320 * 8 : ℝ)⁻¹)) ^ 8 ≤ y) : Real.exp x ≤ y := by
  have h1 : |x / 8| ≤ 1 := by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8), div_le_one (by norm_num)]; exact hx
  have h2 := (abs_le.1 (Real.exp_bound h1 (n := 8) (by norm_num))).2
  have h3 : |x / 8| ^ 8 = (x / 8) ^ 8 := by rw [← abs_pow]; exact abs_of_nonneg (by positivity)
  rw [h3] at h2
  have h4 : Real.exp x = Real.exp (x / 8) ^ 8 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [h4]
  refine le_trans (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 8) h
  have h5 : ((Nat.succ 8 : ℕ) : ℝ) / (((Nat.factorial 8 : ℕ) : ℝ) * (8 : ℕ)) = 9 * (40320 * 8 : ℝ)⁻¹ := by norm_num [Nat.factorial]
  rw [h5] at h2
  linarith

end Potts
