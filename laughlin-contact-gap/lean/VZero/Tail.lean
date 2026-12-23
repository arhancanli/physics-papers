/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Form

/-! The four-body form at total degree `n`: contact term, price term, squares.  Positive for every `n`: matrices for `n < Nt`,
estimate of the coefficients for `n ≥ Nt`. -/

namespace VZero
open Finset Matrix Cert
open scoped ComplexConjugate InnerProductSpace

theorem cz_bound {x : ℝ} (hx : 0 ≤ x) (b e : ℕ) : ∀ a, |(cz b e a : ℝ)| * x ^ (b + e) ≤ x ^ a * ((1 + 2 * x) ^ b * (4 + x) ^ e) := by
  have tri : ∀ c d r s : ℝ, 0 ≤ r → 0 ≤ s → |r * c + s * d| ≤ r * |c| + s * |d| := fun c d r s hr hs => by
    rw [abs_le]; constructor <;> nlinarith [le_abs_self c, neg_abs_le c, le_abs_self d, neg_abs_le d]
  induction b with
  | zero =>
    induction e with
    | zero => intro a; cases a with
      | zero => simp [cz]
      | succ a => rw [cz]; simp; positivity
    | succ e ih =>
      intro a
      have hβ : 0 ≤ (4 + x) ^ e := by positivity
      cases a with
      | zero =>
        have h := mul_le_mul_of_nonneg_left (ih 0) hx
        rw [cz]; push_cast; rw [abs_neg]
        calc |(cz 0 e 0 : ℝ)| * x ^ (0 + (e + 1)) = x * (|(cz 0 e 0 : ℝ)| * x ^ (0 + e)) := by ring
          _ ≤ _ := h
          _ ≤ _ := by simp only [pow_zero, one_mul, pow_succ]; nlinarith
      | succ a =>
        have h1 := mul_le_mul_of_nonneg_left (ih a) hx
        have h2 := mul_le_mul_of_nonneg_left (ih (a + 1)) hx
        have t := tri (cz 0 e a) (-(cz 0 e (a + 1) : ℝ)) 4 1 (by norm_num) (by norm_num)
        rw [abs_neg] at t
        rw [cz]; push_cast
        calc |4 * (cz 0 e a : ℝ) - cz 0 e (a + 1)| * x ^ (0 + (e + 1)) = |4 * (cz 0 e a : ℝ) + 1 * -(cz 0 e (a + 1) : ℝ)| * x ^ (0 + (e + 1)) := by
              congr 2; ring
          _ ≤ (4 * |(cz 0 e a : ℝ)| + 1 * |(cz 0 e (a + 1) : ℝ)|) * x ^ (0 + (e + 1)) := mul_le_mul_of_nonneg_right t (by positivity)
          _ = 4 * (x * (|(cz 0 e a : ℝ)| * x ^ (0 + e))) + x * (|(cz 0 e (a + 1) : ℝ)| * x ^ (0 + e)) := by ring
          _ ≤ 4 * (x * (x ^ a * ((1 + 2 * x) ^ 0 * (4 + x) ^ e))) + x * (x ^ (a + 1) * ((1 + 2 * x) ^ 0 * (4 + x) ^ e)) := by linarith
          _ = _ := by ring
  | succ b ih =>
    intro a
    have hβ : 0 ≤ (1 + 2 * x) ^ b * (4 + x) ^ e := by positivity
    cases a with
    | zero =>
      have h := mul_le_mul_of_nonneg_left (ih 0) hx
      rw [cz]; push_cast; rw [abs_mul, abs_two]
      calc 2 * |(cz b e 0 : ℝ)| * x ^ (b + 1 + e) = 2 * (x * (|(cz b e 0 : ℝ)| * x ^ (b + e))) := by ring
        _ ≤ 2 * (x * (x ^ 0 * ((1 + 2 * x) ^ b * (4 + x) ^ e))) := by linarith
        _ ≤ (1 + 2 * x) * ((1 + 2 * x) ^ b * (4 + x) ^ e) := by rw [pow_zero, one_mul]; nlinarith
        _ = _ := by ring
    | succ a =>
      have h1 := mul_le_mul_of_nonneg_left (ih a) hx
      have h2 := mul_le_mul_of_nonneg_left (ih (a + 1)) hx
      have t := tri (cz b e a) (cz b e (a + 1)) 1 2 (by norm_num) (by norm_num)
      rw [cz]; push_cast
      calc |(cz b e a : ℝ) + 2 * cz b e (a + 1)| * x ^ (b + 1 + e) = |1 * (cz b e a : ℝ) + 2 * cz b e (a + 1)| * x ^ (b + 1 + e) := by rw [one_mul]
        _ ≤ (1 * |(cz b e a : ℝ)| + 2 * |(cz b e (a + 1) : ℝ)|) * x ^ (b + 1 + e) := mul_le_mul_of_nonneg_right t (by positivity)
        _ = x * (|(cz b e a : ℝ)| * x ^ (b + e)) + 2 * (x * (|(cz b e (a + 1) : ℝ)| * x ^ (b + e))) := by ring
        _ ≤ x * (x ^ a * ((1 + 2 * x) ^ b * (4 + x) ^ e)) + 2 * (x * (x ^ (a + 1) * ((1 + 2 * x) ^ b * (4 + x) ^ e))) := by linarith
        _ = _ := by ring

/-- Weight of the degrees `(d, n-d)`. -/
noncomputable def om (n d : ℕ) : ℝ := 1 / (d.factorial * 6 ^ d * ((n - d).factorial * 12 ^ (n - d)))
theorem om_pos (n d : ℕ) : 0 < om n d := by unfold om; positivity

/-- One entry in the tail. -/
theorem tail_pt {p : Pt} (hp : okP p = true) {n : ℕ} (hn : Nt ≤ n) {g u v W : ℝ} (h1 : g ^ 2 ≤ u * v) (u0 : 0 ≤ u) (v0 : 0 ≤ v)
    (hu : om n p.D * u ≤ W) (hv : om n p.E * v ≤ W) : p.c * tc p.a p.D p.b p.E n * g ≤ p.e * (9 / 10) ^ n * W := by
  simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hp
  have hMN : Md ≤ Nt := by decide
  have hED : p.E ≤ p.D := by omega
  have hDn : p.D ≤ n := by omega
  have hEN : p.E ≤ Nt := by omega
  have hx : (4 : ℝ) ≤ p.x := by exact_mod_cast b5
  have hx0 : (0 : ℝ) < p.x := by linarith
  have W0 : 0 ≤ W := le_trans (mul_nonneg (om_pos n p.D).le u0) hu
  set K : ℕ → ℝ := fun m => (p.x : ℝ) ^ p.a * ((1 + 2 * p.x) ^ p.b * (4 + p.x) ^ m) / (3 * p.x) ^ (p.b + m) with hK
  have K0 : ∀ m, 0 ≤ K m := fun m => by simp only [hK]; positivity
  set A : ℝ := |(p.c : ℝ)| * (p.a.factorial * 6 ^ p.a) with hA
  set Fc : ℝ := p.D.factorial * 6 ^ p.D * (p.E.factorial * 6 ^ p.E) with hF
  have A0 : 0 ≤ A := by positivity
  have F0 : 0 < Fc := by positivity
  have c1 : A ^ 2 * Fc * K (Nt - p.E) ^ 2 ≤ (p.e * (9 / 10) ^ Nt) ^ 2 := by
    have b7 : (((p.c.natAbs * (p.a.factorial * 6 ^ p.a)) ^ 2 * (p.D.factorial * 6 ^ p.D * (p.E.factorial * 6 ^ p.E))
      * (p.x ^ p.a * (1 + 2 * p.x) ^ p.b * (4 + p.x) ^ (Nt - p.E) * 10 ^ Nt) ^ 2 : ℕ) : ℝ)
      ≤ (((p.e * 9 ^ Nt * (3 * p.x) ^ (p.b + (Nt - p.E))) ^ 2 : ℕ) : ℝ) := by exact_mod_cast b6
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_natAbs, Int.cast_abs, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] at b7
    generalize Nt - p.E = m at b7 ⊢
    have hT : (0 : ℝ) < ((3 * p.x) ^ (p.b + m) * 10 ^ Nt) ^ 2 := by positivity
    have e1 : A ^ 2 * Fc * K m ^ 2 = (|(p.c : ℝ)| * (p.a.factorial * 6 ^ p.a)) ^ 2 * (p.D.factorial * 6 ^ p.D * (p.E.factorial * 6 ^ p.E))
        * ((p.x : ℝ) ^ p.a * (1 + 2 * p.x) ^ p.b * (4 + p.x) ^ m * 10 ^ Nt) ^ 2 / ((3 * p.x) ^ (p.b + m) * 10 ^ Nt) ^ 2 := by
      simp only [hK, hA, hF]; field_simp
    have e2 : ((p.e : ℝ) * (9 / 10) ^ Nt) ^ 2 = (p.e * 9 ^ Nt * (3 * p.x) ^ (p.b + m)) ^ 2 / ((3 * p.x) ^ (p.b + m) * 10 ^ Nt) ^ 2 := by
      rw [div_pow]; field_simp
    rw [e1, e2]
    exact div_le_div_of_nonneg_right b7 hT.le
  have c2 : K (n - p.E) ≤ K (Nt - p.E) * (9 / 10) ^ (n - Nt) := by
    have e1 : n - p.E = (Nt - p.E) + (n - Nt) := by omega
    have e2 : K (n - p.E) = K (Nt - p.E) * ((4 + p.x) / (3 * p.x)) ^ (n - Nt) := by
      rw [e1]; simp only [hK]; rw [← add_assoc, pow_add _ _ (n - Nt), pow_add _ _ (n - Nt), div_pow]; field_simp
    rw [e2]
    refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ _) (K0 _)
    rw [div_le_iff₀ (by positivity)]; linarith
  have c3 : A ^ 2 * Fc * K (n - p.E) ^ 2 ≤ (p.e * (9 / 10) ^ n) ^ 2 := by
    calc A ^ 2 * Fc * K (n - p.E) ^ 2 ≤ A ^ 2 * Fc * (K (Nt - p.E) * (9 / 10) ^ (n - Nt)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (K0 _) c2 2) (by positivity)
      _ = A ^ 2 * Fc * K (Nt - p.E) ^ 2 * ((9 / 10) ^ (n - Nt)) ^ 2 := by ring
      _ ≤ (p.e * (9 / 10) ^ Nt) ^ 2 * ((9 / 10) ^ (n - Nt)) ^ 2 := mul_le_mul_of_nonneg_right c1 (by positivity)
      _ = _ := by rw [← mul_pow, mul_assoc, ← pow_add, Nat.add_sub_cancel' hn]
  set Z : ℕ → ℝ := fun m => m.factorial * 12 ^ m with hZ
  have Z0 : ∀ m, 0 < Z m := fun m => by simp only [hZ]; positivity
  have Zm : Z (n - p.D) ≤ Z (n - p.E) := by
    have : n - p.D ≤ n - p.E := by omega
    simp only [hZ]
    exact mul_le_mul (by exact_mod_cast Nat.factorial_le this) (pow_le_pow_right₀ (by norm_num) this) (by positivity) (by positivity)
  have c4 : |(p.c : ℝ) * tc p.a p.D p.b p.E n| ≤ A * K (n - p.E) / Z (n - p.E) := by
    rw [tc, if_pos ⟨hDn, by omega⟩]
    have hb := cz_bound hx0.le p.b (n - p.E) p.a
    have e1 : |(cz p.b (n - p.E) p.a : ℝ)| / 3 ^ (p.b + (n - p.E)) ≤ K (n - p.E) := by
      simp only [hK]
      rw [mul_pow, div_le_div_iff₀ (by positivity) (by positivity)]
      calc _ = |(cz p.b (n - p.E) p.a : ℝ)| * p.x ^ (p.b + (n - p.E)) * 3 ^ (p.b + (n - p.E)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
    rw [abs_mul, abs_mul, abs_of_pos (show (0 : ℝ) < p.a.factorial * 6 ^ p.a / ((n - p.E).factorial * 12 ^ (n - p.E)) by positivity),
      abs_div, abs_of_pos (show (0 : ℝ) < 3 ^ (p.b + (n - p.E)) by positivity)]
    calc _ = A / Z (n - p.E) * (|(cz p.b (n - p.E) p.a : ℝ)| / 3 ^ (p.b + (n - p.E))) := by simp only [hA, hZ]; ring
      _ ≤ A / Z (n - p.E) * K (n - p.E) := mul_le_mul_of_nonneg_left e1 (div_nonneg A0 (Z0 _).le)
      _ = _ := by ring
  have hu' : u ≤ p.D.factorial * 6 ^ p.D * Z (n - p.D) * W := by
    rw [om, one_div, inv_mul_le_iff₀ (by positivity)] at hu; simpa only [hZ] using hu
  have hv' : v ≤ p.E.factorial * 6 ^ p.E * Z (n - p.E) * W := by
    rw [om, one_div, inv_mul_le_iff₀ (by positivity)] at hv; simpa only [hZ] using hv
  have c5 : u * v ≤ Fc * Z (n - p.E) ^ 2 * W ^ 2 := by
    calc u * v ≤ (p.D.factorial * 6 ^ p.D * Z (n - p.D) * W) * (p.E.factorial * 6 ^ p.E * Z (n - p.E) * W) :=
          mul_le_mul hu' hv' v0 (le_trans u0 hu')
      _ ≤ (p.D.factorial * 6 ^ p.D * Z (n - p.E) * W) * (p.E.factorial * 6 ^ p.E * Z (n - p.E) * W) := by
          have := Z0 (n - p.E)
          gcongr
      _ = _ := by simp only [hF]; ring
  have c6 : ((p.c : ℝ) * tc p.a p.D p.b p.E n * g) ^ 2 ≤ (p.e * (9 / 10) ^ n * W) ^ 2 := by
    have hZE := Z0 (n - p.E)
    calc ((p.c : ℝ) * tc p.a p.D p.b p.E n * g) ^ 2 = |(p.c : ℝ) * tc p.a p.D p.b p.E n| ^ 2 * g ^ 2 := by rw [sq_abs]; ring
      _ ≤ (A * K (n - p.E) / Z (n - p.E)) ^ 2 * (Fc * Z (n - p.E) ^ 2 * W ^ 2) :=
          mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) c4 2) (h1.trans c5) (sq_nonneg _) (sq_nonneg _)
      _ = A ^ 2 * Fc * K (n - p.E) ^ 2 * W ^ 2 := by field_simp
      _ ≤ (p.e * (9 / 10) ^ n) ^ 2 * W ^ 2 := mul_le_mul_of_nonneg_right c3 (sq_nonneg _)
      _ = _ := by ring
  exact (le_abs_self _).trans (abs_le_of_sq_le_sq c6 (by positivity))

theorem regroup2 {α : Type*} (P : List α) (d d' : α → ℕ) (m : ℕ) (h : ∀ p ∈ P, d p < m ∧ d' p < m) (g : ℕ → ℕ → ℝ) (f : α → ℝ) :
    ∑ D ∈ range m, ∑ E ∈ range m, g D E * (P.map fun p => if d p = D ∧ d' p = E then f p else 0).sum
      = (P.map fun p => g (d p) (d' p) * f p).sum := by
  simp only [← lsum_mul, ← lsum_comm]
  refine lsum_congr fun p hp => ?_
  rw [sum_eq_single (d p) (fun D _ hD => sum_eq_zero fun E _ => by rw [if_neg (fun h => hD h.1.symm), mul_zero])
    (fun h' => absurd (mem_range.2 (h p hp).1) h'), sum_eq_single (d' p) (fun E _ hE => by rw [if_neg (fun h => hE h.2.symm), mul_zero])
    (fun h' => absurd (mem_range.2 (h p hp).2) h'), if_pos ⟨rfl, rfl⟩]

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def WW (i j : ι) (Φ : Fock ι) (k l : ι) (n : ℕ) : ℝ := ∑ d ∈ range (n + 1), om n d * ‖vv i j Φ k l d (n - d)‖ ^ 2
/-- The four-body terms of the squares at total degree `n`. -/
noncomputable def QQ (P : List Pt) (i j : ι) (Φ : Fock ι) (k l : ι) (n : ℕ) : ℝ :=
  (P.map fun p => (p.c : ℝ) * tc p.a p.D p.b p.E n * gg i j Φ k l n p.D p.E).sum
/-- Contact term, price term and squares at total degree `n`. -/
noncomputable def Tg (P : List Pt) (th Bc : ℕ) (i j : ι) (Φ : Fock ι) (k l : ι) (n : ℕ) : ℝ :=
  th * (1 / (n.factorial * 36 ^ n) * ‖yy i j Φ k l n 0‖ ^ 2) + Bc / 100 * (9 / 10) ^ n * WW i j Φ k l n - QQ P i j Φ k l n

theorem okP_mem {P : List Pt} (h : P.all okP = true) {p : Pt} (hp : p ∈ P) : okP p = true := List.all_eq_true.1 h p hp

/-- **The tail.** -/
theorem Tg_tail {P : List Pt} (hP : P.all okP = true) {Bc : ℕ} (hE : (P.map fun p => p.e).sum * 100 ≤ Bc) (th : ℕ) (i j : ι) (Φ : Fock ι)
    (k l : ι) {n : ℕ} (hn : Nt ≤ n) : 0 ≤ Tg P th Bc i j Φ k l n := by
  have W0 : 0 ≤ WW i j Φ k l n := sum_nonneg fun d _ => mul_nonneg (om_pos n d).le (sq_nonneg _)
  have hw : ∀ d, d ≤ n → om n d * ‖vv i j Φ k l d (n - d)‖ ^ 2 ≤ WW i j Φ k l n := fun d hd =>
    single_le_sum (f := fun d => om n d * ‖vv i j Φ k l d (n - d)‖ ^ 2) (fun d _ => mul_nonneg (om_pos n d).le (sq_nonneg _))
      (mem_range.2 (Nat.lt_succ_of_le hd))
  have h1 : QQ P i j Φ k l n ≤ (P.map fun p => ((9 / 10) ^ n * WW i j Φ k l n) * (p.e : ℝ)).sum := by
    refine lsum_le fun p hp => ?_
    have ok := okP_mem hP hp
    have ok' := ok
    have hMN : Md ≤ Nt := by decide
    simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at ok'
    obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := ok'
    have h2 : gg i j Φ k l n p.D p.E ^ 2 ≤ ‖vv i j Φ k l p.D (n - p.D)‖ ^ 2 * ‖vv i j Φ k l p.E (n - p.E)‖ ^ 2 := by
      rw [← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) 2
    refine (tail_pt ok hn h2 (sq_nonneg _) (sq_nonneg _) (hw _ (by omega)) (hw _ (by omega))).trans (le_of_eq (by ring))
  rw [lsum_mul] at h1
  have h3 : (P.map fun p => (p.e : ℝ)).sum ≤ Bc / 100 := by
    have : (((P.map fun p => p.e).sum * 100 : ℕ) : ℝ) ≤ Bc := by exact_mod_cast hE
    have e : (((P.map fun p => p.e).sum : ℕ) : ℝ) = (P.map fun p => (p.e : ℝ)).sum := by
      clear h1 hE hP this
      induction P with
      | nil => simp
      | cons a P ih => simp only [List.map_cons, List.sum_cons]; rw [Nat.cast_add, ih]
    rw [Nat.cast_mul, e, Nat.cast_ofNat] at this
    linarith
  have h4 : (9 / 10 : ℝ) ^ n * WW i j Φ k l n * (P.map fun p => (p.e : ℝ)).sum ≤ (9 / 10 : ℝ) ^ n * WW i j Φ k l n * (Bc / 100) :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 0 ≤ (th : ℝ) * (1 / (n.factorial * 36 ^ n) * ‖yy i j Φ k l n 0‖ ^ 2) := by positivity
  rw [Tg]; linarith

theorem vsq (y : Fock ι) (ρ : ℝ) (z : Fock ι) : (⟪(ρ : ℂ) • y, (ρ : ℂ) • z⟫_ℂ).re = ρ ^ 2 * (⟪y, z⟫_ℂ).re := by
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]; ring

/-- The price terms computed by the kernel. -/
theorem TB_form (Bc : ℕ) (V : ℕ → List ℤ) {n m : ℕ} (hm : m ≤ n + 1) (y : ℕ → Fock ι) (ρ : ℝ) (i j k l : ι) (Φ : Fock ι)
    (hV : ∀ d, d ≤ n → d < m → vdot (V d) y = (ρ : ℂ) • vv i j Φ k l d (n - d)) :
    vfrm (TB Bc V n m) y = ρ ^ 2 * (n.factorial * 36 ^ n * 10 ^ (n + 2))
      * (Bc / 100 * (9 / 10) ^ n * ∑ d ∈ range m, om n d * ‖vv i j Φ k l d (n - d)‖ ^ 2) := by
  rw [vfrm, TB, List.map_map, lsum_range, mul_sum, mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have hdn : d ≤ n := by have := mem_range.1 hd; omega
  simp only [Function.comp]
  rw [hV d hdn (mem_range.1 hd), vsq, show (⟪vv i j Φ k l d (n - d), vv i j Φ k l d (n - d)⟫_ℂ).re = ‖vv i j Φ k l d (n - d)‖ ^ 2 from
    inner_self_eq_norm_sq (𝕜 := ℂ) _, ← Nat.choose_eq_descFactorial_div_factorial]
  generalize ‖vv i j Φ k l d (n - d)‖ ^ 2 = X
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hdn
  rw [om, Nat.add_sub_cancel_left]
  have c1 : (((d + e).choose d : ℕ) : ℝ) = (d + e).factorial / (d.factorial * e.factorial) := by
    rw [Nat.cast_choose ℝ hdn, Nat.add_sub_cancel_left]
  have c2 : (27 : ℝ) ^ (d + e) * 2 ^ d * 6 ^ d * 12 ^ e = 36 ^ (d + e) * 9 ^ (d + e) := by
    rw [pow_add, pow_add, pow_add]
    have a1 : (27 : ℝ) ^ d * 2 ^ d * 6 ^ d = 36 ^ d * 9 ^ d := by rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    have a2 : (27 : ℝ) ^ e * 12 ^ e = 36 ^ e * 9 ^ e := by rw [← mul_pow, ← mul_pow]; norm_num
    linear_combination 27 ^ e * 12 ^ e * a1 + 36 ^ d * 9 ^ d * a2
  push_cast
  rw [c1, div_pow, pow_add (10 : ℝ) (d + e) 2]
  have f1 : (d.factorial : ℝ) ≠ 0 := by positivity
  have f2 : (e.factorial : ℝ) ≠ 0 := by positivity
  have f3 : (6 : ℝ) ^ d ≠ 0 := by positivity
  have f4 : (12 : ℝ) ^ e ≠ 0 := by positivity
  have f5 : (10 : ℝ) ^ (d + e) ≠ 0 := by positivity
  have e3 : (27 : ℝ) ^ (d + e) * 2 ^ d = 36 ^ (d + e) * 9 ^ (d + e) / (6 ^ d * 12 ^ e) := by
    rw [eq_div_iff (by positivity)]; linarith [c2]
  calc _ = Bc * (27 ^ (d + e) * 2 ^ d) * ((d + e).factorial / (d.factorial * e.factorial)) * (ρ ^ 2 * X) := by ring
    _ = _ := by rw [e3]; field_simp; norm_num

/-- The four-body terms computed by the kernel. -/
theorem TK_form {P : List Pt} (hP : P.all okP = true) (V : ℕ → List ℤ) (n : ℕ) (y : ℕ → Fock ι) (ρ : ℝ) (i j k l : ι) (Φ : Fock ι)
    (hV : ∀ d, d ≤ n → d < Md → vdot (V d) y = (ρ : ℂ) • vv i j Φ k l d (n - d)) :
    vfrm (TK P V n) y = -(ρ ^ 2 * (n.factorial * 36 ^ n * 10 ^ (n + 2))) * QQ P i j Φ k l n := by
  have ok : ∀ p ∈ P, p.b ≤ p.a ∧ p.D + p.b = p.E + p.a ∧ p.a < Mk ∧ p.D < Md := fun p hp => by
    have ok' := okP_mem hP hp
    simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at ok'
    obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := ok'
    exact ⟨b1, b2, b3, b4⟩
  have g1 : ∀ D E, D ≤ n → E ≤ n → (grp P n D E : ℝ)
      = n.factorial * 36 ^ n * (P.map fun p => if p.D = D ∧ p.E = E then (p.c : ℝ) * tc p.a p.D p.b p.E n else 0).sum := fun D E hD hE => by
    rw [grp, ← lsum_mul]
    have : ∀ Q : List Pt, (∀ p ∈ Q, p ∈ P) → (((Q.map fun p => cond (Nat.beq p.D D && Nat.beq p.E E) (kco n p) 0).sum : ℤ) : ℝ)
        = (Q.map fun p => (n.factorial * 36 ^ n : ℝ) * if p.D = D ∧ p.E = E then (p.c : ℝ) * tc p.a p.D p.b p.E n else 0).sum := fun Q => by
      induction Q with
      | nil => intro _; simp
      | cons p Q ih =>
        intro hQ
        simp only [List.map_cons, List.sum_cons]
        rw [Int.cast_add, ih fun q hq => hQ q (List.mem_cons_of_mem _ hq)]
        congr 1
        obtain ⟨b1, b2, b3, b4⟩ := ok p (hQ p (List.mem_cons_self ..))
        by_cases h : p.D = D ∧ p.E = E
        · have e : (Nat.beq p.D D && Nat.beq p.E E) = true := by rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]; exact h
          rw [if_pos h, e, cond_true, kco_eq n p (h.1 ▸ hD) (h.2 ▸ hE) b3 b2]
        · have e : (Nat.beq p.D D && Nat.beq p.E E) = false := by
            rw [← Bool.not_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq]; exact h
          rw [if_neg h, e, cond_false]; simp
    exact this P fun p hp => hp
  have t1 : ∀ D ∈ range Md, ∀ E ∈ range Md, (((if D ≤ n ∧ E ≤ n then (-(10 ^ (n + 2) * grp P n D E), V D, V E) else (0, [], []) : Tm).1 : ℤ) : ℝ)
        * (⟪vdot (if D ≤ n ∧ E ≤ n then (-(10 ^ (n + 2) * grp P n D E), V D, V E) else (0, [], []) : Tm).2.1 y,
            vdot (if D ≤ n ∧ E ≤ n then (-(10 ^ (n + 2) * grp P n D E), V D, V E) else (0, [], []) : Tm).2.2 y⟫_ℂ).re
      = -(ρ ^ 2 * (n.factorial * 36 ^ n * 10 ^ (n + 2))) * (gg i j Φ k l n D E
        * (P.map fun p => if p.D = D ∧ p.E = E then (p.c : ℝ) * tc p.a p.D p.b p.E n else 0).sum) := fun D hD E hE => by
    by_cases h : D ≤ n ∧ E ≤ n
    · simp only [if_pos h]
      rw [hV D h.1 (mem_range.1 hD), hV E h.2 (mem_range.1 hE), vsq]
      push_cast
      rw [g1 D E h.1 h.2, gg]; ring
    · simp only [if_neg h]
      have : (P.map fun p => if p.D = D ∧ p.E = E then (p.c : ℝ) * tc p.a p.D p.b p.E n else 0).sum = 0 := by
        have h0 : (P.map fun p => if p.D = D ∧ p.E = E then (p.c : ℝ) * tc p.a p.D p.b p.E n else 0) = P.map fun _ => (0 : ℝ) :=
          List.map_congr_left fun p _ => by
            split_ifs with q
            · rw [tc, if_neg (by rw [q.1, q.2]; exact h), mul_zero]
            · rfl
        rw [h0]; simp
      rw [this]; simp
  rw [vfrm, TK, lsum_flat, lsum_range]
  simp only [List.map_map, lsum_range, Function.comp]
  rw [sum_congr rfl fun D hD => sum_congr rfl fun E hE => t1 D hD E hE]
  simp only [← mul_sum]
  rw [regroup2 P Pt.D Pt.E Md (fun p hp => by obtain ⟨b1, b2, b3, b4⟩ := ok p hp; exact ⟨b4, by omega⟩), QQ]
  congr 2
  exact List.map_congr_left fun p _ => by ring

/-- **Small `n`**, from the matrix in the exchange-symmetric basis. -/
theorem Tg_small {P : List Pt} (hP : P.all okP = true) {th Bc n mu m s : ℕ} {T L : List (List ℤ)}
    (hc : check m (matS (Tn P th Bc (tab T) n mu)) L s = true) (hT : okV T n = true) (hmu : mu = 0 ∨ 1 ≤ n)
    {i j k l : ι} (h : Dist4 i j k l) {Φ : Fock ι} (hs : Sc (Ev k l) (-1) Φ = Φ) {N : ℕ} (hN : Deg N Φ) (h1 : ∀ e, vv i j Φ k l 1 e = 0) :
    0 ≤ Tg P th Bc i j Φ k l n := by
  have hV : ∀ d, d ≤ n → vdot (tab T d) (yy i j Φ k l n) = (((3 : ℝ) ^ n : ℝ) : ℂ) • vv i j Φ k l d (n - d) := fun d hd => by
    have e : tab T d = Vr n d := by
      rw [okV, decide_eq_true_eq] at hT
      rw [tab, hT]; simp [List.getD_eq_getElem?_getD, Nat.lt_succ_of_le hd]
    rw [e, ← h.vv_y hs hd]; push_cast; rfl
  have h0 := vfrm_nonneg (frm_nonneg hc) (y := yy i j Φ k l n) (J := N) fun m hm => Dist4.yy_zero hN (by omega)
  have hmu0 : (mu : ℝ) * (⟪vdot (tab T 1) (yy i j Φ k l n), vdot (tab T 1) (yy i j Φ k l n)⟫_ℂ).re = 0 := by
    rcases hmu with r | r
    · rw [r]; simp
    · rw [hV 1 r, h1, smul_zero, inner_zero_left]; simp
  rw [Tn, vfrm_cons, vfrm_cons, vfrm_append, TB_form Bc _ le_rfl _ (3 ^ n) i j k l Φ (fun d hd _ => hV d hd),
    TK_form hP _ n _ (3 ^ n) i j k l Φ (fun d hd _ => hV d hd)] at h0
  simp only [Int.cast_natCast] at h0
  rw [hmu0] at h0
  have e1 : vdot [1] (yy i j Φ k l n) = yy i j Φ k l n 0 := by simp [vdot]
  rw [e1, show (⟪yy i j Φ k l n 0, yy i j Φ k l n 0⟫_ℂ).re = ‖yy i j Φ k l n 0‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h0
  have hΛ : (0 : ℝ) < (3 ^ n) ^ 2 * (n.factorial * 36 ^ n * 10 ^ (n + 2)) := by positivity
  have e9 : (9 : ℝ) ^ n = (3 ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have f1 : (n.factorial : ℝ) ≠ 0 := by positivity
  refine nonneg_of_mul_nonneg_right (a := ((3 : ℝ) ^ n) ^ 2 * (n.factorial * 36 ^ n * 10 ^ (n + 2))) (le_of_le_of_eq h0 ?_) hΛ
  rw [Tg, WW]; push_cast; rw [e9]; field_simp; ring

/-- **Medium `n`**, from the matrix in the vectors `v_(d,n-d)`, `d < Md`. -/
theorem Tg_mid {P : List Pt} (hP : P.all okP = true) {Bc n m s : ℕ} {L : List (List ℤ)} (hc : check m (matS (Un P Bc n)) L s = true)
    (hn : Md ≤ n + 1) (th : ℕ) (i j k l : ι) (Φ : Fock ι) : 0 ≤ Tg P th Bc i j Φ k l n := by
  set y : ℕ → Fock ι := fun d => if d < Md then vv i j Φ k l d (n - d) else 0 with hy
  have hV : ∀ d, d ≤ n → d < Md → vdot (unit d) y = ((1 : ℝ) : ℂ) • vv i j Φ k l d (n - d) := fun d _ hd => by
    rw [vdot_unit, hy]; simp only [if_pos hd]; simp
  have h0 := vfrm_nonneg (frm_nonneg hc) (y := y) (J := Md) fun m hm => by rw [hy]; simp only [if_neg (not_lt.2 hm)]
  rw [Un, vfrm_append, TB_form Bc _ hn _ 1 i j k l Φ hV, TK_form hP _ n _ 1 i j k l Φ hV] at h0
  have hΛ : (0 : ℝ) < 1 ^ 2 * (n.factorial * 36 ^ n * 10 ^ (n + 2)) := by positivity
  have h2 := nonneg_of_mul_nonneg_right (a := (1 : ℝ) ^ 2 * (n.factorial * 36 ^ n * 10 ^ (n + 2)))
    (b := Bc / 100 * (9 / 10) ^ n * ∑ d ∈ range Md, om n d * ‖vv i j Φ k l d (n - d)‖ ^ 2 - QQ P i j Φ k l n)
    (le_of_le_of_eq h0 (by ring)) hΛ
  have h3 : ∑ d ∈ range Md, om n d * ‖vv i j Φ k l d (n - d)‖ ^ 2 ≤ WW i j Φ k l n :=
    sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hn))
      fun d _ _ => mul_nonneg (om_pos n d).le (sq_nonneg _)
  have h4 : (Bc : ℝ) / 100 * (9 / 10) ^ n * ∑ d ∈ range Md, om n d * ‖vv i j Φ k l d (n - d)‖ ^ 2 ≤ Bc / 100 * (9 / 10) ^ n * WW i j Φ k l n :=
    mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : 0 ≤ (th : ℝ) * (1 / (n.factorial * 36 ^ n) * ‖yy i j Φ k l n 0‖ ^ 2) := by positivity
  rw [Tg]; linarith
end
end VZero
