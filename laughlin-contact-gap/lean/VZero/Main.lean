/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import VZero.Tail
import VZero.Blocks

/-! The sum of all parts: `gap_of_fourBody`: if the four-body form `Tg` is positive at every total degree, then `Gap (1/3)`. -/

namespace VZero
open Finset Matrix Cert
open scoped ComplexConjugate InnerProductSpace

theorem lsum_add {α : Type*} (l : List α) (f g : α → ℝ) : (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; ring
theorem lsum_cast {α : Type*} (l : List α) (f : α → ℤ) : (((l.map f).sum : ℤ) : ℝ) = (l.map fun a => (f a : ℝ)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons]; rw [Int.cast_add, ih]

theorem tri_sum (N : ℕ) (F : ℕ → ℕ → ℝ) (h : ∀ d e, 0 ≤ F d e) :
    ∑ n ∈ range N, ∑ d ∈ range (n + 1), F d (n - d) ≤ ∑ e ∈ range N, ∑ d ∈ range N, F d e := by
  rw [Finset.sum_range_diag_flip N F, sum_comm (s := range N) (t := range N)]
  exact sum_le_sum fun d _ => sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (Nat.sub_le _ _)))
    fun e _ _ => h d e

section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem Sc_deg {v : ι → ℝ} (hv : v ⬝ᵥ v ≠ 0) {N : ℕ} {f : Fock ι} (hf : Deg N f) (q : ℝ) :
    (⟪f, Sc v q f⟫_ℂ).re = ∑ k ∈ range N, (q / (v ⬝ᵥ v)) ^ k / k.factorial * ‖P0 v ((cV v ^ k) f)‖ ^ 2 := by
  obtain ⟨n₀, h⟩ := Sc_form hv q f
  rw [h (max n₀ N) (le_max_left _ _), Complex.ofReal_re]
  symm
  refine sum_subset (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) (le_max_right _ _))) fun k _ hk => ?_
  rw [hf.eq_zero (not_lt.1 fun h => hk (mem_range.2 h)), map_zero, norm_zero]; simp

/-- Sum over the ordered pairs of particles outside `i, j`. -/
noncomputable def s2 (i j : ι) (f : ι → ι → ℝ) : ℝ := ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, f k l
theorem s2_add (i j : ι) (f g : ι → ι → ℝ) : s2 i j (fun k l => f k l + g k l) = s2 i j f + s2 i j g := by simp only [s2, sum_add_distrib]
theorem s2_mul (i j : ι) (c : ℝ) (f : ι → ι → ℝ) : s2 i j (fun k l => c * f k l) = c * s2 i j f := by simp only [s2, mul_sum]
theorem s2_le {i j : ι} (hij : i ≠ j) {f g : ι → ι → ℝ} (h : ∀ k l, Dist4 i j k l → f k l ≤ g k l) : s2 i j f ≤ s2 i j g :=
  sum_le_sum fun _ hk => sum_le_sum fun _ hl => h _ _ (dist4 hij hk hl)

/-- The three-body part of an entry. -/
noncomputable def dg (i j : ι) (Φ : Fock ι) (p : Pt) : ℝ := if p.a = p.b then (p.c : ℝ) * (p.a.factorial * 6 ^ p.a) else 0

/-- **One block of the squares.** -/
theorem sq_block {i j : ι} (hij : i ≠ j) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) (hs : ∀ k l, Dist4 i j k l → Sc (Ev k l) (-1) Φ = Φ)
    {b : Blk} (hb : okB b = true) (hP : ∀ p ∈ b.P, okP p = true) :
    0 ≤ (b.cT : ℝ) * ‖Φ‖ ^ 2 + (b.Q.map fun q => S3 i j Φ q.2 * (q.1 : ℝ)).sum + (b.P.map fun p => S3 i j Φ p.D * dg i j Φ p).sum
      + s2 i j fun k l => ∑ n ∈ range N, QQ b.P i j Φ k l n := by
  simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨h1, h2⟩, h3⟩ := hb
  set y : ℕ → Fock ι := fun a => if a < Mk then FF i j Φ a (Int.toNat (a + b.t)) else if a = Mk then Φ else 0 with hy
  have yT : y Mk = Φ := by simp only [hy, lt_irrefl, if_false, if_true]
  have h0 := vfrm_nonneg (frm_nonneg h1) (y := y) (J := Mk + 1) fun a ha => by
    simp only [hy]; rw [if_neg (by omega), if_neg (by omega)]
  have e1 : ∀ q ∈ b.Q, (q.1 : ℝ) * (⟪vdot (unit Mk) y, vdot (unit q.2) y⟫_ℂ).re = S3 i j Φ q.2 * (q.1 : ℝ) := fun q hq => by
    obtain ⟨⟨t0, t1⟩, t2⟩ := h3 q hq
    have : y q.2 = FF i j Φ q.2 q.2 := by simp only [hy, if_pos t1, t0, add_zero, Int.toNat_natCast]
    rw [vdot_unit, vdot_unit, yT, this, gram_T hij, mul_comm]
  have e2 : ∀ p ∈ b.P, (p.c : ℝ) * (⟪vdot (unit p.a) y, vdot (unit p.b) y⟫_ℂ).re = S3 i j Φ p.D * dg i j Φ p
      + ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ∑ n ∈ range N, (p.c : ℝ) * tc p.a p.D p.b p.E n * gg i j Φ k l n p.D p.E := fun p hp => by
    obtain ⟨t1, t2⟩ := h2 p hp
    have ok' := hP p hp
    simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at ok'
    obtain ⟨⟨⟨⟨⟨b1, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := ok'
    have ya : y p.a = FF i j Φ p.a p.D := by simp only [hy, if_pos b3]; rw [← t1, Int.toNat_natCast]
    have yb : y p.b = FF i j Φ p.b p.E := by simp only [hy]; rw [if_pos (lt_of_le_of_lt b1 b3), ← t2, Int.toNat_natCast]
    rw [vdot_unit, vdot_unit, ya, yb, gram_F hij hN hs b2, mul_add]
    congr 1
    · rw [dg]; split_ifs <;> ring
    · simp only [mul_sum]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun n _ => by ring
  rw [T0, vfrm_cons, vfrm_append, vfrm, vfrm, List.map_map, List.map_map] at h0
  simp only [Function.comp_def] at h0
  rw [lsum_congr e1, lsum_congr e2, lsum_add, vdot_unit, yT,
    show (⟪Φ, Φ⟫_ℂ).re = ‖Φ‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) _] at h0
  simp only [lsum_comm] at h0
  simp only [s2, QQ]
  linarith

theorem QQ_append (P Q : List Pt) (i j : ι) (Φ : Fock ι) (k l : ι) (n : ℕ) : QQ (P ++ Q) i j Φ k l n = QQ P i j Φ k l n + QQ Q i j Φ k l n := by
  simp [QQ]

/-- **All squares.** -/
theorem sq_all {i j : ι} (hij : i ≠ j) {Φ : Fock ι} {N : ℕ} (hN : Deg N Φ) (hs : ∀ k l, Dist4 i j k l → Sc (Ev k l) (-1) Φ = Φ)
    (B : List Blk) (hb : ∀ b ∈ B, okB b = true) (hP : ∀ p ∈ allP B, okP p = true) :
    0 ≤ (allT B : ℝ) * ‖Φ‖ ^ 2 + ((allQ B).map fun q => S3 i j Φ q.2 * (q.1 : ℝ)).sum + ((allP B).map fun p => S3 i j Φ p.D * dg i j Φ p).sum
      + s2 i j fun k l => ∑ n ∈ range N, QQ (allP B) i j Φ k l n := by
  induction B with
  | nil => simp [allT, allQ, allP, s2, QQ]
  | cons b B ih =>
    have e1 : allP (b :: B) = b.P ++ allP B := rfl
    have e2 : allQ (b :: B) = b.Q ++ allQ B := rfl
    have e3 : (allT (b :: B) : ℝ) = b.cT + allT B := by simp [allT]
    rw [e1] at hP
    have a := sq_block hij hN hs (hb b (List.mem_cons_self ..)) fun p hp => hP p (List.mem_append_left _ hp)
    have c := ih (fun b' h' => hb b' (List.mem_cons_of_mem _ h')) fun p hp => hP p (List.mem_append_right _ hp)
    rw [e1, e2, e3, List.map_append, List.map_append, List.sum_append, List.sum_append]
    simp only [QQ_append, sum_add_distrib]
    rw [s2_add]; linarith
end

/-- The four-body forms are positive at every total degree. -/
def FourBody : Prop := ∀ {N : ℕ} {i j k l : Fin N}, Dist4 i j k l → ∀ Φ : Fock (Fin N), Sc (Ev k l) (-1) Φ = Φ → ∀ M, Deg M Φ →
  (∀ e, vv i j Φ k l 1 e = 0) → ∀ n, 0 ≤ Tg Pd thn Bcn i j Φ k l n

/-- The condition on the weight of relative degree `D`. -/
theorem row_real (D : ℕ) (hD : D < Md) (h1 : D ≠ 1) : (cS (allQ Bd) Pd D : ℝ) * (D.factorial * 6 ^ D)
    ≤ 2 ^ Ed * (2 * (-1 / 2) ^ D + (An / 2 ^ 20 : ℝ) * (1 / 10 * (9 / 10) ^ D)) := by
  have h := okS D hD h1
  rw [rowS, decide_eq_true_eq] at h
  generalize cS (allQ Bd) Pd D = z at h ⊢
  generalize An = A at h ⊢
  have h' : (((z * ((D.factorial * 6 ^ D * 10 ^ (D + 1) : ℕ) : ℤ)) : ℤ) : ℝ)
      ≤ ((((if D % 2 = 0 then 1 else -1) * ((2 ^ (Ed + 1 - D) * 10 ^ (D + 1) : ℕ) : ℤ) + ((A * 2 ^ (Ed - 20) * 9 ^ D : ℕ) : ℤ)) : ℤ) : ℝ) := by
    exact_mod_cast h
  clear h
  change D < 9 at hD
  interval_cases D
  all_goals first
    | exact absurd rfl h1
    | (norm_num [Nat.factorial] at h' ⊢; linarith)

theorem constants {t A B Bc : ℕ} {T : ℤ} {th x y z : ℕ} (h1 : th + 3 * A * 2 ^ x + 6 * B * 2 ^ y = 2 ^ z) (h2 : Bc = B * 2 ^ y)
    (h3 : 3 * (T + ((3 * A * 2 ^ x + 4 * B * 2 ^ y : ℕ) : ℤ)) ≤ 2 * 2 ^ t) :
    (th : ℝ) + 3 * A * 2 ^ x + 6 * B * 2 ^ y = 2 ^ z ∧ (Bc : ℝ) = B * 2 ^ y ∧ 3 * ((T : ℝ) + (3 * A * 2 ^ x + 4 * B * 2 ^ y)) ≤ 2 * 2 ^ t := by
  refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
  have h' : ((3 * (T + ((3 * A * 2 ^ x + 4 * B * 2 ^ y : ℕ) : ℤ)) : ℤ) : ℝ) ≤ ((2 * 2 ^ t : ℤ) : ℝ) := by exact_mod_cast h3
  push_cast at h'; exact h'

/-- The last step: arithmetic of the constants. -/
theorem final_arith {E x21 x26 x1 A B th Bc cT h C X Y1 Y2 w qq sQ : ℝ} (hE : 0 < E) (e21 : E = x21 * 2 ^ 21) (e1 : E = x1 * 2)
    (h0 : 0 ≤ h) (k1 : th + 3 * A * x21 + 6 * B * x26 = x1) (k2 : Bc = B * x26) (k3 : 3 * (cT + (3 * A * x21 + 4 * B * x26)) ≤ 2 * E)
    (q1 : 0 ≤ cT * h + sQ + qq) (q2 : 0 ≤ th * C + Bc * w - qq) (t4 : Bc * w ≤ Bc * (4 * h + 6 * C)) (t1 : sQ ≤ E * (2 * Y1 + Y2))
    (f1 : X = h + 2 * Y1 + 1 / 2 * C) (t3 : Y2 ≤ A / 2 ^ 20 * (3 / 2 * (h + C))) : 1 / 3 * h ≤ X := by
  have u2 : E * Y2 ≤ 3 * A * x21 * (h + C) := by
    calc E * Y2 ≤ E * (A / 2 ^ 20 * (3 / 2 * (h + C))) := mul_le_mul_of_nonneg_left t3 hE.le
      _ = 3 * A * x21 * (h + C) := by rw [e21]; ring
  have k1' : th = E / 2 - 3 * A * x21 - 6 * B * x26 := by linarith
  have u5 := mul_le_mul_of_nonneg_right k3 h0
  have u6 : E * X = E * h + 2 * (E * Y1) + 1 / 2 * (E * C) := by rw [f1]; ring
  have u7 : th * C = E / 2 * C - 3 * A * x21 * C - 6 * B * x26 * C := by rw [k1']; ring
  have u8 : Bc * (4 * h + 6 * C) = 4 * B * x26 * h + 6 * B * x26 * C := by rw [k2]; ring
  have u9 : 0 ≤ E * (X - 1 / 3 * h) := by linarith
  have := nonneg_of_mul_nonneg_right u9 hE
  linarith

theorem gap_of_fourBody (H : FourBody) : Gap (1/3) := by
  refine gap_of_pair fun N ψ hψ i j hij => ?_
  set Φ := Pr i j ψ with hΦ
  obtain ⟨M₀, hM₀⟩ := exists_deg Φ
  set M := max M₀ Md with hMd
  have hM : Deg M Φ := hM₀.mono (le_max_left _ _)
  have hMM : Md ≤ M := le_max_right _ _
  have hs : ∀ k l, Dist4 i j k l → Sc (Ev k l) (-1) Φ = Φ := fun k l h => hψ.refl h
  have m1 : ∀ k ∈ rest i j, mm i j Φ k 1 = 0 := fun k hk => by
    obtain ⟨a, b⟩ := mem_rest.1 hk
    rw [mm, pow_one]; exact hψ.one hij b a
  have hR : ∀ k ∈ rest i j, Rv i j k ⬝ᵥ Rv i j k = 6 := fun k hk => Rv_sq hij (mem_rest.1 hk).2 (mem_rest.1 hk).1
  -- the energy
  have f1 := hψ.form hij
  rw [← hΦ] at f1
  have f2 : ∑ k ∈ rest i j, (⟪Φ, Sc (Rv i j k) (-1/2) Φ⟫_ℂ).re = ∑ D ∈ range M, (-1 / 2) ^ D / (D.factorial * 6 ^ D) * S3 i j Φ D := by
    rw [sum_congr rfl fun k hk => Sc_deg (by rw [hR k hk]; norm_num) hM (-1/2), sum_comm]
    refine sum_congr rfl fun D _ => ?_
    rw [S3, mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [hR k hk, mm, div_pow, div_div, mul_comm ((6 : ℝ) ^ D)]
  have f3 : ∑ k ∈ rest i j, ∑ l ∈ (rest i j).erase k, ‖Pr k l Φ‖ ^ 2 = cc i j Φ := rfl
  rw [f2, f3] at f1
  -- the prices
  have p3 := price3 hij hM (q := 9/10) (by norm_num) (by norm_num)
  have p4 := price4 hij hM (q := 9/10) (by norm_num) (by norm_num)
  have p4' : s2 i j (fun k l => ∑ n ∈ range M, 1 / 100 * (9 / 10) ^ n * WW i j Φ k l n) ≤ 4 * ‖Φ‖ ^ 2 + 6 * cc i j Φ := by
    refine le_trans (s2_le hij fun k l _ => ?_) p4
    refine le_trans (le_of_eq ?_) (tri_sum M (fun d e => (1 - 9 / 10) ^ 2 * (9 / 10) ^ (d + e) / (d.factorial * 6 ^ d * (e.factorial * 12 ^ e))
      * ‖vv i j Φ k l d e‖ ^ 2) fun d e => by positivity)
    refine sum_congr rfl fun n _ => ?_
    rw [WW, mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have : d + (n - d) = n := by have := mem_range.1 hd; omega
    rw [this, om]; norm_num; ring
  -- the squares and the four-body forms
  have hB : ∀ b ∈ Bd, okB b = true := List.all_eq_true.1 okBd
  have hPd : ∀ p ∈ allP Bd, okP p = true := List.all_eq_true.1 okPd
  have q1 := sq_all hij hM hs Bd hB hPd
  have q2 : 0 ≤ s2 i j fun k l => ∑ n ∈ range M, Tg Pd thn Bcn i j Φ k l n := by
    refine le_trans (le_of_eq ?_) (s2_le hij (f := fun _ _ => 0) fun k l h => sum_nonneg fun n _ => H h Φ (hs k l h) M hM (fun e => ?_) n)
    · simp [s2]
    · rw [vv, m1 k (mem_rest.2 ⟨h.kj, h.ki⟩), map_zero, map_zero]
  have q3 : s2 i j (fun k l => ∑ n ∈ range M, Tg Pd thn Bcn i j Φ k l n) = (thn : ℝ) * cc i j Φ
      + (Bcn : ℝ) * s2 i j (fun k l => ∑ n ∈ range M, 1 / 100 * (9 / 10) ^ n * WW i j Φ k l n)
      - s2 i j (fun k l => ∑ n ∈ range M, QQ (allP Bd) i j Φ k l n) := by
    have e : cc i j Φ = s2 i j (fun k l => ∑ n ∈ range M, 1 / (n.factorial * 36 ^ n) * ‖yy i j Φ k l n 0‖ ^ 2) :=
      sum_congr rfl fun k hk => sum_congr rfl fun l hl => (dist4 hij hk hl).contact hM
    rw [e]
    simp only [s2, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => sum_congr rfl fun n _ => ?_
    rw [Tg, Pd]; ring
  -- the weights of three particles
  have r1 : ((allQ Bd).map fun q => S3 i j Φ q.2 * (q.1 : ℝ)).sum + ((allP Bd).map fun p => S3 i j Φ p.D * dg i j Φ p).sum
      = ∑ D ∈ range Md, S3 i j Φ D * (cS (allQ Bd) Pd D : ℝ) := by
    have hQ : ∀ q ∈ allQ Bd, q.2 < Md := fun q hq => by
      obtain ⟨b, hb, hq'⟩ := List.mem_flatMap.1 hq
      have := hB b hb
      simp only [okB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
      exact (this.2 q hq').2
    have hP' : ∀ p ∈ allP Bd, p.D < Md := fun p hp => by
      have := hPd p hp
      simp only [okP, Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1.1.2
    rw [← regroup (allQ Bd) Prod.snd Md hQ (S3 i j Φ) (fun q => (q.1 : ℝ)), ← regroup (allP Bd) Pt.D Md hP' (S3 i j Φ) (dg i j Φ),
      ← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    rw [← mul_add, cS, Int.cast_add, lsum_cast, lsum_cast, Pd]
    congr 2
    · exact lsum_congr fun q _ => by split_ifs <;> simp
    · refine lsum_congr fun p _ => ?_
      rw [dg]
      by_cases a : p.D = D <;> by_cases b : p.a = p.b <;> simp [a, b]
  have s0 : ∀ D, 0 ≤ S3 i j Φ D := fun D => sum_nonneg fun k _ => sq_nonneg _
  have r2 : ∀ D ∈ range Md, S3 i j Φ D * (cS (allQ Bd) Pd D : ℝ)
      ≤ 2 ^ Ed * ((2 * (-1 / 2) ^ D + (An / 2 ^ 20 : ℝ) * (1 / 10 * (9 / 10) ^ D)) / (D.factorial * 6 ^ D) * S3 i j Φ D) := fun D hD => by
    by_cases h1 : D = 1
    · have : S3 i j Φ D = 0 := by
        rw [h1, S3]; exact sum_eq_zero fun k hk => by rw [m1 k hk, norm_zero]; norm_num
      rw [this]; simp
    · have h := row_real D (mem_range.1 hD) h1
      have hf : (0 : ℝ) < D.factorial * 6 ^ D := by positivity
      have h' := (le_div_iff₀ hf).2 h
      calc _ ≤ S3 i j Φ D * (2 ^ Ed * (2 * (-1 / 2) ^ D + (An / 2 ^ 20 : ℝ) * (1 / 10 * (9 / 10) ^ D)) / (D.factorial * 6 ^ D)) :=
            mul_le_mul_of_nonneg_left h' (s0 D)
        _ = _ := by ring
  have hA : (20 : ℝ) ≤ An / 2 ^ 20 * (9 / 5) ^ Md := by
    have : ((20 * 5 ^ Md * 2 ^ 20 : ℕ) : ℝ) ≤ ((An * 9 ^ Md : ℕ) : ℝ) := by exact_mod_cast okA
    push_cast at this
    rw [div_pow, div_mul_div_comm, le_div_iff₀ (by positivity)]; linarith
  have r3 : ∑ D ∈ range Md, (2 * (-1 / 2) ^ D + (An / 2 ^ 20 : ℝ) * (1 / 10 * (9 / 10) ^ D)) / (D.factorial * 6 ^ D) * S3 i j Φ D
      ≤ ∑ D ∈ range M, (2 * (-1 / 2) ^ D + (An / 2 ^ 20 : ℝ) * (1 / 10 * (9 / 10) ^ D)) / (D.factorial * 6 ^ D) * S3 i j Φ D := by
    refine sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.2 (lt_of_lt_of_le (mem_range.1 hx) hMM)) fun D _ hD => ?_
    have hD' : Md ≤ D := not_lt.1 fun h => hD (mem_range.2 h)
    refine mul_nonneg (div_nonneg ?_ (by positivity)) (s0 D)
    have a1 : (20 : ℝ) ≤ An / 2 ^ 20 * (9 / 5) ^ D :=
      hA.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hD') (by positivity))
    have a2 : (9 / 10 : ℝ) ^ D = (9 / 5) ^ D * (1 / 2) ^ D := by rw [← mul_pow]; norm_num
    have a3 : -(1 / 2 : ℝ) ^ D ≤ (-1 / 2) ^ D := by
      have := neg_abs_le ((-1 / 2 : ℝ) ^ D)
      rw [abs_pow] at this
      have e : |(-1 / 2 : ℝ)| = 1 / 2 := by rw [abs_of_neg (by norm_num)]; norm_num
      rwa [e] at this
    have a4 : (0 : ℝ) < (1 / 2) ^ D := by positivity
    rw [a2]
    nlinarith [mul_le_mul_of_nonneg_right a1 a4.le]
  have r4 : ∑ D ∈ range M, (2 * (-1 / 2) ^ D + (An / 2 ^ 20 : ℝ) * (1 / 10 * (9 / 10) ^ D)) / (D.factorial * 6 ^ D) * S3 i j Φ D
      = 2 * ∑ D ∈ range M, (-1 / 2) ^ D / (D.factorial * 6 ^ D) * S3 i j Φ D
        + (An / 2 ^ 20 : ℝ) * ∑ D ∈ range M, (1 - 9 / 10) * (9 / 10) ^ D / (D.factorial * 6 ^ D) * S3 i j Φ D := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun D _ => ?_
    have : (D.factorial : ℝ) * 6 ^ D ≠ 0 := by positivity
    field_simp; ring
  -- the constants
  obtain ⟨k1, k2, k3⟩ := constants (x := Ed - 21) (y := Ed - 26) (z := Ed - 1) (t := Ed) okth okBc okD
  have k4 : (0 : ℝ) ≤ Bcn := Nat.cast_nonneg _
  have t1 := (sum_le_sum r2)
  rw [← mul_sum] at t1
  have hE : (0 : ℝ) < 2 ^ Ed := by positivity
  have t2 := mul_le_mul_of_nonneg_left (r3.trans (le_of_eq r4)) hE.le
  have t3 : (An / 2 ^ 20 : ℝ) * ∑ D ∈ range M, (1 - 9 / 10) * (9 / 10) ^ D / (D.factorial * 6 ^ D) * S3 i j Φ D
      ≤ (An / 2 ^ 20 : ℝ) * (3 / 2 * (‖Φ‖ ^ 2 + cc i j Φ)) := mul_le_mul_of_nonneg_left p3 (by positivity)
  have t4 := mul_le_mul_of_nonneg_left p4' k4
  rw [q3] at q2
  have pw : ∀ m, m ≤ Ed → (2 : ℝ) ^ Ed = 2 ^ (Ed - m) * 2 ^ m := fun m hm => by rw [← pow_add, Nat.sub_add_cancel hm]
  exact final_arith hE (pw 21 (by decide)) ((pw 1 (by decide)).trans (by rw [pow_one])) (sq_nonneg _) k1 k2 k3
    (le_of_le_of_eq q1 (by rw [add_assoc ((allT Bd : ℝ) * ‖Φ‖ ^ 2)])) q2 t4 (r1.le.trans (t1.trans t2)) f1 t3
end VZero
