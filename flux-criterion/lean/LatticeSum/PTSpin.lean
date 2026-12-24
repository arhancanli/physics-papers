/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTTorus

/-!
# Gaussian domination for one colour of the Potts model

The colours are `Option T`: the favoured colour is `none`, and `m = |T| = q - 1` is the number of the others. `w = e^β - 1`.
`Wq a b = 1 + w` if `a = b`, and `1` otherwise. The twisted bond is

  `W u a b = Wq a b + P a b (cos (ω u) - 1) + (f a - f b) sin (ω u) / ω`,   `ω² = c = m / (w (w + m + 1))`,

where `f` is the indicator of the favoured colour. `bw_vec`: `W (h - h') a b` is the inner product of an explicit vector of `(h, a)` and one of
`(h', b)`: a fixed vector of the other colours and a rotating vector in the plane. This is formula `W_u = Q^{1/2} e^{uB} Q^{1/2}` of the paper written out.

`potts_gaussian_domination` is Lemma 3.1 of the paper for tori of side `2 n` in every dimension `d`.
-/

open Finset

namespace Potts
variable {T : Type*} [Fintype T] [DecidableEq T]

/-- The indicator of the favoured colour. -/
noncomputable def fav : Option T → ℝ | none => 1 | some _ => 0
/-- The weight of a bond: `e^β` for equal colours, `1` for different ones. -/
noncomputable def Wq (w : ℝ) (a b : Option T) : ℝ := if a = b then 1 + w else 1
/-- The part of `Wq` that rotates. -/
noncomputable def Pq (w : ℝ) : Option T → Option T → ℝ
  | none, none => 1 + w
  | none, some _ => 1
  | some _, none => 1
  | some _, some _ => 1 + w / Fintype.card T
/-- `c = (q - 1) / (w (w + q))`, `q = |T| + 1`. -/
noncomputable def cw (T : Type*) [Fintype T] (w : ℝ) : ℝ := Fintype.card T / (w * (w + Fintype.card T + 1))
/-- The twisted bond. -/
noncomputable def W (w u : ℝ) (a b : Option T) : ℝ :=
  Wq w a b + Pq w a b * (Real.cos (√(cw T w) * u) - 1) + (fav a - fav b) * (Real.sin (√(cw T w) * u) / √(cw T w))

omit [DecidableEq T] in
theorem cw_pos [Nonempty T] {w : ℝ} (hw : 0 < w) : 0 < cw T w := by
  have : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  unfold cw; positivity

/-- The part of the vector of a colour that does not rotate. -/
noncomputable def fixedPart (w : ℝ) : Option T → T → ℝ
  | none, _ => 0
  | some a, i => √w * ((if a = i then 1 else 0) - 1 / Fintype.card T)
/-- The two coordinates in the plane before the rotation. -/
noncomputable def al (w : ℝ) : Option T → ℝ | none => √(1 + w) | some _ => 1 / √(1 + w)
noncomputable def be (w : ℝ) : Option T → ℝ | none => 0 | some _ => 1 / (√(cw T w) * √(1 + w))

/-- The vector of a colour with external variable `h`. -/
noncomputable def vec (w : ℝ) (p : ℝ × Option T) : T ⊕ Fin 2 → ℝ
  | .inl i => fixedPart w p.2 i
  | .inr 0 => al w p.2 * Real.cos (√(cw T w) * p.1) - be w p.2 * Real.sin (√(cw T w) * p.1)
  | .inr 1 => al w p.2 * Real.sin (√(cw T w) * p.1) + be w p.2 * Real.cos (√(cw T w) * p.1)

theorem fixed_inner [Nonempty T] {w : ℝ} (hw : 0 < w) (a b : Option T) :
    ∑ i, fixedPart w a i * fixedPart w b i = Wq w a b - Pq w a b := by
  have hm : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hs : √w * √w = w := Real.mul_self_sqrt hw.le
  rcases a with _ | a <;> rcases b with _ | b
  · simp [fixedPart, Wq, Pq]
  · simp [fixedPart, Wq, Pq]
  · simp [fixedPart, Wq, Pq]
  · have h1 : ∀ i : T, fixedPart w (some a) i * fixedPart w (some b) i
        = w * ((if a = i then (if b = i then 1 else 0) else 0) - (if a = i then 1 else 0) * (1 / (Fintype.card T : ℝ))
          - (if b = i then 1 else 0) * (1 / (Fintype.card T : ℝ)) + 1 / (Fintype.card T : ℝ) ^ 2) := by
      intro i
      calc _ = (√w * √w) * (((if a = i then 1 else 0) - 1 / (Fintype.card T : ℝ)) * ((if b = i then 1 else 0) - 1 / (Fintype.card T : ℝ))) := by
            simp only [fixedPart]; ring
        _ = _ := by rw [hs]; split_ifs <;> ring
    simp_rw [h1]
    rw [← mul_sum, sum_add_distrib, sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul]
    simp only [sum_ite_eq, mem_univ, if_true, sum_const, card_univ, nsmul_eq_mul, Wq, Pq, Option.some.injEq]
    by_cases hab : a = b
    · subst hab; simp; field_simp; ring
    · rw [if_neg (Ne.symm hab), if_neg hab]; field_simp; ring

omit [DecidableEq T] in
theorem plane_inner [Nonempty T] {w : ℝ} (hw : 0 < w) (a b : Option T) : al w a * al w b + be w a * be w b = Pq w a b := by
  have hm : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hs : √(1 + w) * √(1 + w) = 1 + w := Real.mul_self_sqrt (by linarith)
  have hs0 : √(1 + w) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hc : √(cw T w) * √(cw T w) = cw T w := Real.mul_self_sqrt (cw_pos hw).le
  have hc0 := cw_pos (T := T) hw
  rcases a with _ | a <;> rcases b with _ | b
  · simp [al, be, Pq, hs]
  · simp [al, be, Pq, hs0]
  · simp [al, be, Pq, hs0]
  · simp only [al, be, Pq]
    calc _ = 1 / (√(1 + w) * √(1 + w)) + 1 / ((√(cw T w) * √(cw T w)) * (√(1 + w) * √(1 + w))) := by
          rw [div_mul_div_comm, div_mul_div_comm]; ring_nf
      _ = _ := by rw [hs, hc, cw]; field_simp; ring

omit [DecidableEq T] in
theorem plane_cross {w : ℝ} (hw : 0 < w) (a b : Option T) : al w a * be w b - be w a * al w b = (fav a - fav b) / √(cw T w) := by
  have hs0 : √(1 + w) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have h : √(1 + w) * (1 / (√(cw T w) * √(1 + w))) = 1 / √(cw T w) := by
    rw [mul_one_div, mul_comm (√(cw T w)), ← div_div, div_self hs0]
  rcases a with _ | a <;> rcases b with _ | b
  · simp [al, be, fav]
  · simp only [al, be, fav]; linear_combination h
  · simp only [al, be, fav]; linear_combination -h
  · simp only [al, be, fav]; ring

/-- The twisted bond is an inner product. -/
theorem bw_vec [Nonempty T] {w : ℝ} (hw : 0 < w) (h h' : ℝ) (a b : Option T) : bw (vec w) (h, a) (h', b) = W w (h - h') a b := by
  have h1 := fixed_inner hw a b
  have h2 := plane_inner hw a b
  have h3 := plane_cross hw a b
  rw [bw, Fintype.sum_sum_type, Fin.sum_univ_two]
  simp only [vec]
  rw [h1, W, show √(cw T w) * (h - h') = √(cw T w) * h - √(cw T w) * h' from mul_sub _ _ _, Real.cos_sub, Real.sin_sub, ← h2]
  linear_combination (Real.sin (√(cw T w) * h) * Real.cos (√(cw T w) * h') - Real.cos (√(cw T w) * h) * Real.sin (√(cw T w) * h')) * h3

variable {d n : ℕ} [NeZero n]

/-- The partition function with twisted bonds. -/
noncomputable def Ztw (w ζ : ℝ) (h : Tor d n → ℝ) : ℝ :=
  ∑ s : Tor d n → Option T, (∏ x, Real.exp (ζ * fav (s x))) * ∏ e : Tor d n × Fin d, W w (h (bs e) - h (bt e)) (s (bs e)) (s (bt e))

/-- **Gaussian domination for one colour** (Lemma 3.1 of the paper), for the torus `(ℤ/2n)^d` and every field `ζ`. -/
theorem potts_gaussian_domination [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (h : Tor d n → ℝ) :
    |Ztw (T := T) w ζ h| ≤ ∑ s : Tor d n → Option T,
      (∏ x, Real.exp (ζ * fav (s x))) * ∏ e : Tor d n × Fin d, Wq w (s (bs e)) (s (bt e)) := by
  let wt : ℝ × Option T → ℝ := fun p => Real.exp (ζ * fav p.2)
  have hZ : ∀ h : Tor d n → ℝ, Zf bs bt wt (vec w) h = Ztw (T := T) w ζ h := fun h => by
    simp only [Zf, Zfe, Ztw, wt, bw_vec hw]
  have hW0 : ∀ a b : Option T, W w 0 a b = Wq w a b := fun a b => by simp [W]
  have hZ0 : Ztw (T := T) w ζ (fun _ : Tor d n => 0) = ∑ s : Tor d n → Option T,
      (∏ x, Real.exp (ζ * fav (s x))) * ∏ e : Tor d n × Fin d, Wq w (s (bs e)) (s (bt e)) := by
    simp only [Ztw, sub_self, hW0]
  have hq : ∀ a b : Option T, 0 < Wq w a b := fun a b => by unfold Wq; split_ifs <;> linarith
  have hpos : 0 < Zf bs bt wt (vec w) (fun _ : Tor d n => 0) := by
    rw [hZ, hZ0]
    exact sum_pos (fun s _ => mul_pos (prod_pos fun _ _ => Real.exp_pos _) (prod_pos fun _ _ => hq _ _)) univ_nonempty
  have := torus_gaussian_domination wt (vec w) (0 : ℝ) (fun _ _ => rfl) (fun u a b => by rw [bw_vec hw, bw_vec hw, sub_self, sub_self]) hpos h
  rwa [hZ, hZ, hZ0] at this

end Potts
