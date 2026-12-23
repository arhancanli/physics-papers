/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTState

/-!
# The local bound (first half of Proposition 3.5 of the paper)

`R e b b'` is the sum over the configurations with `s = b'` at the first and `s = b` at the second end of the bond `e`, where the weight of `e` itself is removed.
Reflection in a plane that cuts `e` gives `R e b b' ^ 2 ≤ R e b b * R e b' b'` (`R_sq_le`). Hence for every bond
`⟨Ψ(s_x, s_y)⟩ ≤ c + ⟨(f_x - f_y)²⟩` (`psi_le`).
-/

open Finset

namespace Potts
variable {T : Type*} [Fintype T] [DecidableEq T] {d n : ℕ} [NeZero n]

/-- Configurations with prescribed colours at the ends of `e`, without the weight of `e`. -/
noncomputable def R (w ζ : ℝ) (e : Tor d n × Fin d) (b b' : Option T) : ℝ :=
  ∑ s : Tor d n → Option T, gw w ζ s / Wq w (s (bs e)) (s (bt e)) * if s (bt e) = b ∧ s (bs e) = b' then 1 else 0

theorem R_nonneg {w : ℝ} (hw : 0 < w) (ζ : ℝ) (e : Tor d n × Fin d) (b b' : Option T) : 0 ≤ R w ζ e b b' :=
  sum_nonneg fun s _ => mul_nonneg (div_pos (gw_pos hw ζ s) (Wq_pos hw _ _)).le (by split_ifs <;> norm_num)

theorem R_sq_le [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (e0 : Tor d n × Fin d) (b b' : Option T) :
    R w ζ e0 b b' ^ 2 ≤ R w ζ e0 b b * R w ζ e0 b' b' := by
  classical
  obtain ⟨x, μ⟩ := e0
  let M := mir (d := d) (n := n) μ (x μ)
  let y : Tor d n := x + Pi.single μ 1
  have hry : refl μ (x μ) y = x := by
    funext i; by_cases hi : i = μ
    · subst hi; simp [refl, y]; ring
    · simp [refl, y, hi]
  have hrx : refl μ (x μ) x = y := by have := refl_refl μ (x μ) y; rwa [hry] at this
  have hly : M.left y := by
    show ((x + Pi.single μ 1 : Tor d n) μ - (x μ + 1)).val < n
    rw [Pi.add_apply, Pi.single_eq_same, sub_self, ZMod.val_zero]; exact Nat.pos_of_ne_zero (NeZero.ne n)
  have hlx : ¬ M.left x := by
    have := (M.left_r y).not_left.2 hly
    rwa [show M.r y = x from hry] at this
  have hxy : x ≠ y := fun h => hlx (h ▸ hly)
  -- external variable `some b`: the spin is `b`
  let wt : Option (Option T) × Option T → ℝ := fun p => Real.exp (ζ * fav p.2) * if p.1 = none ∨ p.1 = some p.2 then 1 else 0
  let ξ : Tor d n × Fin d → Option (Option T) × Option T → T ⊕ Fin 2 → ℝ :=
    fun e p => if e = (x, μ) then fun i => if i = Sum.inr 0 then 1 else 0 else vec w (0, p.2)
  have hρ0 : M.ρ (x, μ) = (x, μ) := by
    show (if μ = μ then (refl μ (x μ) (bt (x, μ)), μ) else _) = _
    rw [if_pos rfl]; exact Prod.ext hry rfl
  have hρ : ∀ e, ξ (M.ρ e) = ξ e := fun e => by
    have : M.ρ e = (x, μ) ↔ e = (x, μ) :=
      ⟨fun h => by rw [← M.ρρ e, h, hρ0], fun h => by rw [h, hρ0]⟩
    simp only [ξ, this]
  let g : Option T → Tor d n → Option (Option T) := fun b v => if v = y then some b else none
  have key : ∀ b b', Zfe bs bt wt ξ (M.glue (g b) (g b')) = R w ζ (x, μ) b b' := by
    intro b b'
    refine sum_congr rfl fun s => fun _ => ?_
    have g1 : M.glue (g b) (g b') y = some b := by simp only [Mirror.glue, if_pos hly, g, if_true]
    have g2 : M.glue (g b) (g b') x = some b' := by
      simp only [Mirror.glue, if_neg hlx, g, show M.r x = y from hrx, if_true]
    have g3 : ∀ v, v ≠ x → v ≠ y → M.glue (g b) (g b') v = none := by
      intro v hv1 hv2
      by_cases hl : M.left v
      · simp only [Mirror.glue, if_pos hl, g, if_neg hv2]
      · have : M.r v ≠ y := fun h => hv1 (by rw [← M.rr v, h]; exact hry)
        simp only [Mirror.glue, if_neg hl, g, if_neg this]
    have p1 : ∏ v, wt (M.glue (g b) (g b') v, s v)
        = (∏ v, Real.exp (ζ * fav (s v))) * if s y = b ∧ s x = b' then 1 else 0 := by
      simp only [wt]
      rw [prod_mul_distrib]
      congr 1
      split_ifs with hs
      · refine prod_eq_one fun v _ => ?_
        rw [if_pos]
        by_cases hv1 : v = x
        · subst hv1; right; rw [g2, hs.2]
        by_cases hv2 : v = y
        · rw [hv2]; right; rw [g1, hs.1]
        · left; exact g3 v hv1 hv2
      · by_cases h1 : s y = b
        · have h2 : s x ≠ b' := fun h => hs ⟨h1, h⟩
          refine prod_eq_zero (mem_univ x) ?_
          rw [g2, if_neg]; rintro (h | h)
          · cases h
          · exact h2 (Option.some.inj h).symm
        · refine prod_eq_zero (mem_univ y) ?_
          rw [g1, if_neg]; rintro (h | h)
          · cases h
          · exact h1 (Option.some.inj h).symm
    have p2 : ∏ e, bw (ξ e) (M.glue (g b) (g b') (bs e), s (bs e)) (M.glue (g b) (g b') (bt e), s (bt e))
        = (∏ e : Tor d n × Fin d, Wq w (s (bs e)) (s (bt e))) / Wq w (s x) (s y) := by
      rw [← mul_prod_erase univ _ (mem_univ (x, μ)), ← mul_prod_erase univ (fun e : Tor d n × Fin d => Wq w (s (bs e)) (s (bt e))) (mem_univ (x, μ))]
      have q0 : bw (ξ (x, μ)) (M.glue (g b) (g b') (bs (x, μ)), s (bs (x, μ))) (M.glue (g b) (g b') (bt (x, μ)), s (bt (x, μ))) = 1 := by
        simp [bw, ξ]
      rw [q0, one_mul]
      show _ = Wq w (s x) (s y) * _ / Wq w (s x) (s y)
      rw [mul_div_cancel_left₀ _ (Wq_pos hw _ _).ne']
      refine prod_congr rfl fun e he => ?_
      have he' : e ≠ (x, μ) := ne_of_mem_erase he
      have : bw (ξ e) (M.glue (g b) (g b') (bs e), s (bs e)) (M.glue (g b) (g b') (bt e), s (bt e))
          = bw (vec w) ((0 : ℝ), s (bs e)) (0, s (bt e)) := by simp only [bw, ξ, if_neg he']
      rw [this, bw_vec hw]; simp [W]
    rw [p1, p2, gw]
    show _ = _ / Wq w (s x) (s y) * (if s y = b ∧ s x = b' then 1 else 0)
    ring
  have := M.reflection_e wt ξ hρ (g b) (g b')
  rwa [key, key, key] at this

theorem R_le [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (e : Tor d n × Fin d) (b b' : Option T) :
    R w ζ e b b' ≤ (R w ζ e b b + R w ζ e b' b') / 2 := by
  have h := R_sq_le hw ζ e b b'
  have h1 := R_nonneg hw ζ e b b
  have h2 := R_nonneg hw ζ e b' b'
  exact le_of_sq_le_sq (h.trans (by nlinarith [sq_nonneg (R w ζ e b b - R w ζ e b' b')])) (by positivity)

/-- **The local bound** for one bond: `⟨Ψ⟩ ≤ c + ⟨(f_x - f_y)²⟩`. -/
theorem psi_le [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) (e : Tor d n × Fin d) :
    av w ζ (fun s : Tor d n → Option T => Psi w (s (bs e)) (s (bt e)))
      ≤ cw T w + av w ζ fun s : Tor d n → Option T => (fav (s (bs e)) - fav (s (bt e))) ^ 2 := by
  have hm : (0 : ℝ) < Fintype.card T := by exact_mod_cast Fintype.card_pos
  have hc := cw_pos (T := T) hw
  set k : ℝ := cw T w * w / Fintype.card T with hk
  have hk0 : 0 ≤ k := by positivity
  have point : ∀ s : Tor d n → Option T, gw w ζ s * (cw T w + (fav (s (bs e)) - fav (s (bt e))) ^ 2 - Psi w (s (bs e)) (s (bt e)))
      = ∑ b : T, ∑ b' : T, k * ((if b = b' then (Fintype.card T : ℝ) else 0) - 1)
        * (gw w ζ s / Wq w (s (bs e)) (s (bt e)) * if s (bt e) = some b ∧ s (bs e) = some b' then 1 else 0) := by
    intro s
    generalize gw w ζ s = G
    rcases h1 : s (bs e) with _ | a' <;> rcases h2 : s (bt e) with _ | a
    · simp [Psi, fav, Pq, Wq]; right; field_simp; ring
    · simp [Psi, fav, Pq, Wq]; right; ring
    · simp [Psi, fav, Pq, Wq]; right; ring
    · have z1 : ∀ b b' : T, b ≠ a → (if some a = some b ∧ some a' = some b' then (1 : ℝ) else 0) = 0 :=
        fun _ _ hb => if_neg fun h => hb (Option.some.inj h.1).symm
      have z2 : ∀ b b' : T, b' ≠ a' → (if some a = some b ∧ some a' = some b' then (1 : ℝ) else 0) = 0 :=
        fun _ _ hb => if_neg fun h => hb (Option.some.inj h.2).symm
      have z3 : (if some a = some a ∧ some a' = some a' then (1 : ℝ) else 0) = 1 := if_pos ⟨rfl, rfl⟩
      rw [sum_eq_single a (fun b _ hb => sum_eq_zero fun b' _ => by rw [z1 b b' hb]; ring) (fun h => absurd (mem_univ _) h),
        sum_eq_single a' (fun b' _ hb => by rw [z2 a b' hb]; ring) (fun h => absurd (mem_univ _) h), z3]
      by_cases haa : a = a'
      · subst haa
        have : (1 + w) ≠ 0 := by linarith
        simp only [Psi, fav, Pq, Wq, if_true, hk]; field_simp; ring
      · have h3 : ¬ (some a' = some a) := fun h => haa (Option.some.inj h).symm
        simp only [Psi, fav, Pq, Wq, if_neg haa, if_neg h3, hk]; field_simp; ring
  have h0 : 0 ≤ ∑ s : Tor d n → Option T, gw w ζ s * (cw T w + (fav (s (bs e)) - fav (s (bt e))) ^ 2 - Psi w (s (bs e)) (s (bt e))) := by
    simp_rw [point]
    rw [sum_comm]
    have e1 : ∀ b : T, ∑ s : Tor d n → Option T, ∑ b' : T, k * ((if b = b' then (Fintype.card T : ℝ) else 0) - 1)
        * (gw w ζ s / Wq w (s (bs e)) (s (bt e)) * if s (bt e) = some b ∧ s (bs e) = some b' then 1 else 0)
        = ∑ b' : T, k * ((if b = b' then (Fintype.card T : ℝ) else 0) - 1) * R w ζ e (some b) (some b') := fun b => by
      rw [sum_comm]; exact sum_congr rfl fun b' _ => by rw [R, mul_sum]
    simp_rw [e1]
    set r : T → ℝ := fun b => R w ζ e (some b) (some b) with hr
    have e2 : ∀ b b' : T, k * ((if b = b' then (Fintype.card T : ℝ) else 0) * r b - (r b + r b') / 2)
        ≤ k * ((if b = b' then (Fintype.card T : ℝ) else 0) - 1) * R w ζ e (some b) (some b') := by
      intro b b'
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hk0
      have := R_le hw ζ e (some b) (some b')
      by_cases h : b = b'
      · subst h; simp only [if_true, hr]; linarith
      · simp only [if_neg h, hr]; linarith
    have e3 : ∑ b : T, ∑ b' : T, k * ((if b = b' then (Fintype.card T : ℝ) else 0) * r b - (r b + r b') / 2) = 0 := by
      simp_rw [← mul_sum, sum_sub_distrib, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, ← sum_div, sum_add_distrib]
      simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      ring
    exact e3.symm.le.trans (sum_le_sum fun b _ => sum_le_sum fun b' _ => e2 b b')
  have h1 : 0 ≤ av w ζ fun s : Tor d n → Option T => cw T w + (fav (s (bs e)) - fav (s (bt e))) ^ 2 + -1 * Psi w (s (bs e)) (s (bt e)) := by
    refine div_nonneg (h0.trans_eq (sum_congr rfl fun s _ => by ring)) (Zp_pos hw ζ).le
  rw [av_add, av_add, av_const hw, av_const_mul] at h1
  linarith

end Potts
