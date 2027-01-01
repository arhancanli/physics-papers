import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-! The scales (Proposition 6.4, step 2 of [HS]): only real numbers. In place of an infinite product: the potential
`f L = 1 + 24 D L^(-1/3)` grows by more than the loss `1 - D L^(-1/3)` of one step. -/

namespace KagomeGap

/-- the cube root of `1/L` -/
noncomputable def cr (L : ℕ) : ℝ := ((L : ℝ)⁻¹) ^ ((1 : ℝ) / 3)

theorem cr_nonneg (L : ℕ) : 0 ≤ cr L := Real.rpow_nonneg (by positivity) _

theorem cr_cube (L : ℕ) : cr L ^ 3 = (L : ℝ)⁻¹ := by
  rw [cr, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num

theorem cr_le {x : ℝ} (hx : 0 ≤ x) {L : ℕ} (h : (L : ℝ)⁻¹ ≤ x ^ 3) : cr L ≤ x :=
  (pow_le_pow_iff_left₀ (cr_nonneg L) hx three_ne_zero).1 (by rw [cr_cube]; exact h)

theorem le_cr {x : ℝ} (hx : 0 ≤ x) {L : ℕ} (h : x ^ 3 ≤ (L : ℝ)⁻¹) : x ≤ cr L :=
  (pow_le_pow_iff_left₀ hx (cr_nonneg L) three_ne_zero).1 (by rw [cr_cube]; exact h)

/-- one step gains more than it loses -/
theorem gain {D : ℝ} (hD : 0 < D) {L a : ℕ} (hL : 12 ≤ L) (hD' : (26 * D) ^ 3 ≤ L) (ha : 1 ≤ a) (h : 3 * a ≤ 2 * L + 3) :
    0 < 1 - D * cr L ∧ 1 + 24 * D * cr L ≤ (1 + 24 * D * cr a) * (1 - D * cr L) := by
  have L0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have small : 26 * D * cr L ≤ 1 := by
    have : cr L ≤ (26 * D)⁻¹ := cr_le (by positivity) (by rw [inv_pow]; exact inv_anti₀ (by positivity) hD')
    calc 26 * D * cr L ≤ 26 * D * (26 * D)⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ (by positivity)
  have big : 13 / 12 * cr L ≤ cr a := by
    refine le_cr (by have := cr_nonneg L; positivity) ?_
    rw [mul_pow, cr_cube, ← div_eq_mul_inv, ← one_div, div_le_div_iff₀ L0 a0]
    have h4 : 4 * a ≤ 3 * L := by omega
    have : (4 : ℝ) * a ≤ 3 * L := by exact_mod_cast h4
    nlinarith
  have c0 := cr_nonneg L
  generalize cr L = t at *
  generalize cr a = u at *
  have Dt : 0 ≤ D * t := by positivity
  refine ⟨by nlinarith, ?_⟩
  have p : 0 ≤ 1 - D * t := by nlinarith
  have q : 1 + 26 * (D * t) ≤ 1 + 24 * D * u := by nlinarith
  calc 1 + 24 * D * t ≤ (1 + 26 * (D * t)) * (1 - D * t) := by nlinarith
    _ ≤ _ := mul_le_mul_of_nonneg_right q p

/-- **The product over the scales.** `good a b g`: every parallelogram with `a` columns and `b` rows has the gap `g`. -/
theorem scales (good : ℕ → ℕ → ℝ → Prop) (mono : ∀ a b g g', good a b g → g' ≤ g → good a b g')
    (base : ∀ a b, 2 ≤ a → 2 ≤ b → ∃ g, 0 < g ∧ good a b g) {D : ℝ} (hD : 0 < D) (L₁ : ℕ)
    (col : ∀ L b g, L₁ ≤ L → 2 ≤ b → b ≤ L → 0 < g → (∀ a, 2 ≤ a → 3 * a ≤ 2 * L + 3 → good a b g) →
      good L b (g * (1 - D * cr L)))
    (row : ∀ L a g, L₁ ≤ L → 2 ≤ a → a ≤ L → 0 < g → (∀ b, 2 ≤ b → 3 * b ≤ 2 * L + 3 → good a b g) →
      good a L (g * (1 - D * cr L))) :
    ∃ γ, 0 < γ ∧ ∀ a b, 2 ≤ a → 2 ≤ b → good a b γ := by
  obtain ⟨L₂, hL₂⟩ := exists_nat_ge ((26 * D) ^ 3)
  set N := max (max L₁ L₂) 12 with hN
  have base' : ∀ a b, ∃ g, 0 < g ∧ (2 ≤ a → 2 ≤ b → good a b g) := by
    intro a b
    by_cases h : 2 ≤ a ∧ 2 ≤ b
    · obtain ⟨g, h0, h1⟩ := base a b h.1 h.2; exact ⟨g, h0, fun _ _ => h1⟩
    · exact ⟨1, one_pos, fun u v => absurd ⟨u, v⟩ h⟩
  choose G G0 G1 using base'
  obtain ⟨p, -, hp⟩ := (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).exists_min_image (fun p => G p.1 p.2) ⟨(0, 0), by simp⟩
  set g₀ := G p.1 p.2 with hg₀
  have g0 : 0 < g₀ := G0 _ _
  set f : ℕ → ℝ := fun a => 1 + 24 * D * cr a with hf
  set M := 1 + 24 * D with hM
  have f1 : ∀ a, 1 ≤ f a := fun a => by have := cr_nonneg a; simp only [hf]; linarith [show 0 ≤ 24 * D * cr a by positivity]
  have fM : ∀ a, 1 ≤ a → f a ≤ M := fun a ha => by
    have : cr a ≤ 1 := cr_le zero_le_one (by rw [one_pow]; exact inv_le_one_of_one_le₀ (by exact_mod_cast ha))
    simp only [hf, hM]; nlinarith
  have M0 : 0 < M := by positivity
  set γ := g₀ / (M * M) with hγ
  have γ0 : 0 < γ := by positivity
  have key : ∀ n a b, a + b = n → 2 ≤ a → 2 ≤ b → good a b (γ * f a * f b) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a b hab ha hb
      have fa := f1 a
      have fb := f1 b
      by_cases hs : a ≤ N ∧ b ≤ N
      · refine mono a b _ _ (G1 a b ha hb) ?_
        refine le_trans ?_ (hp (a, b) (by simp; omega))
        calc γ * f a * f b ≤ γ * M * M := by gcongr <;> exact fM _ (by omega)
          _ = g₀ := by rw [hγ]; field_simp
      · rcases le_total b a with h | h
        · have aN : N < a := by omega
          have hd : (26 * D) ^ 3 ≤ (a : ℝ) := hL₂.trans (by exact_mod_cast (by omega : L₂ ≤ a))
          have pos := (gain hD (by omega : 12 ≤ a) hd (by omega : 1 ≤ 2) (by omega)).1
          have := col a b (γ * f a * f b / (1 - D * cr a)) (by omega) hb h (by positivity) fun a' h1 h2 => by
            refine mono a' b _ _ (ih (a' + b) (by omega) a' b rfl h1 hb) ?_
            rw [div_le_iff₀ pos]
            have := (gain hD (by omega : 12 ≤ a) hd (by omega : 1 ≤ a') h2).2
            calc γ * f a * f b ≤ γ * (f a' * (1 - D * cr a)) * f b := by gcongr
              _ = _ := by ring
          rwa [div_mul_cancel₀ _ pos.ne'] at this
        · have bN : N < b := by omega
          have hd : (26 * D) ^ 3 ≤ (b : ℝ) := hL₂.trans (by exact_mod_cast (by omega : L₂ ≤ b))
          have pos := (gain hD (by omega : 12 ≤ b) hd (by omega : 1 ≤ 2) (by omega)).1
          have := row b a (γ * f a * f b / (1 - D * cr b)) (by omega) ha h (by positivity) fun b' h1 h2 => by
            refine mono a b' _ _ (ih (a + b') (by omega) a b' rfl ha h1) ?_
            rw [div_le_iff₀ pos]
            have := (gain hD (by omega : 12 ≤ b) hd (by omega : 1 ≤ b') h2).2
            calc γ * f a * f b ≤ γ * f a * (f b' * (1 - D * cr b)) := by gcongr
              _ = _ := by ring
          rwa [div_mul_cancel₀ _ pos.ne'] at this
  refine ⟨γ, γ0, fun a b ha hb => mono a b _ _ (key _ a b rfl ha hb) ?_⟩
  calc γ = γ * 1 * 1 := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (f1 a) γ0.le) (f1 b) zero_le_one
        (mul_nonneg γ0.le (zero_le_one.trans (f1 a)))

open Filter in
theorem eventually_params {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m : ℕ, m₀ ≤ m → K * (3 * Real.log (2 * m + 4)) ≤ (m - 1 : ℕ) ∧ m * c ^ m ≤ 1 / 3 := by
  have h1 : ∀ᶠ m : ℕ in atTop, (m : ℝ) * c ^ m ≤ 1 / 3 :=
    (tendsto_self_mul_const_pow_of_lt_one hc hc1).eventually_le_const (by norm_num)
  have t : Tendsto (fun m : ℕ => 2 * (m : ℝ) + 4) atTop atTop :=
    tendsto_atTop_add_const_right _ _ (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  have h2 : ∀ᶠ m : ℕ in atTop, ‖Real.log (2 * (m : ℝ) + 4)‖ ≤ 1 / (12 * (K + 1)) * ‖2 * (m : ℝ) + 4‖ :=
    t.eventually (Real.isLittleO_log_id_atTop.def (by positivity))
  obtain ⟨m₀, h⟩ := eventually_atTop.1 (h1.and h2)
  refine ⟨max m₀ 4, by omega, fun m hm => ⟨?_, (h m (by omega)).1⟩⟩
  have a := (h m (by omega)).2
  have m4 : (4 : ℝ) ≤ m := by exact_mod_cast (by omega : 4 ≤ m)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 2 * (m : ℝ) + 4)] at a
  have a := (le_abs_self _).trans a
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  have b : K * (3 * (1 / (12 * (K + 1)) * (2 * m + 4))) = K / (K + 1) * ((2 * m + 4) / 4) := by field_simp; ring
  have d : K / (K + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  calc K * (3 * Real.log (2 * m + 4)) ≤ K * (3 * (1 / (12 * (K + 1)) * (2 * m + 4))) := by gcongr
    _ = K / (K + 1) * ((2 * m + 4) / 4) := b
    _ ≤ 1 * ((2 * m + 4) / 4) := by gcongr
    _ ≤ m - 1 := by linarith

/-- **The numbers of one step**: about `L^(1/3)` divisions, blocks of more than `K log (2 + L)` columns, loss at most `4 L^(-1/3)` -/
theorem params {K c : ℝ} (hK : 0 ≤ K) (hc : 0 ≤ c) (hc1 : c < 1) :
    ∃ L₁ : ℕ, ∀ L : ℕ, L₁ ≤ L → ∃ s n h₀ : ℕ, 1 ≤ s ∧ 1 ≤ n ∧ K * Real.log (2 + L) ≤ h₀ ∧
      n * (h₀ + 1) ≤ L / (3 * s) + 1 ∧ 2 ≤ L / (3 * s) ∧ 1 - 4 * cr L ≤ (1 - c ^ n) / (1 + 1 / s) := by
  obtain ⟨m₀, hm₀, H⟩ := eventually_params hK hc hc1
  refine ⟨(2 * m₀ + 1) ^ 3, fun L hL => ?_⟩
  have ex : ∃ s, L < (s + 1) ^ 3 := ⟨L, by nlinarith [Nat.zero_le L, Nat.zero_le (L ^ 3), Nat.zero_le (L ^ 2)]⟩
  obtain ⟨s, h1, h2⟩ : ∃ s, s ^ 3 ≤ L ∧ L < (s + 1) ^ 3 := by
    refine ⟨Nat.find ex, ?_, Nat.find_spec ex⟩
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h | h
    · rw [h]; simp
    · have := Nat.find_min ex (Nat.sub_lt h one_pos)
      have e : Nat.find ex - 1 + 1 = Nat.find ex := by omega
      rwa [e, not_lt] at this
  have sm : 2 * m₀ + 1 < s + 1 := lt_of_pow_lt_pow_left₀ 3 (by omega) (hL.trans_lt h2)
  obtain ⟨m, e1, e2⟩ : ∃ m, 2 * m ≤ s ∧ s ≤ 2 * m + 1 := ⟨s / 2, by omega, by omega⟩
  have mm : m₀ ≤ m := by omega
  obtain ⟨g1, g2⟩ := H m mm
  have s0 : 0 < s := by omega
  have sR : (0 : ℝ) < s := by exact_mod_cast s0
  have mR : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have L0 : 0 < L := lt_of_lt_of_le (by positivity) hL
  have LR : (0 : ℝ) < L := by exact_mod_cast L0
  have dv : m * m - 1 ≤ L / (3 * s) := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have a : 4 * (m * m) ≤ s * s := by nlinarith
    calc (m * m - 1) * (3 * s) ≤ m * m * (3 * s) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 4 * (m * m) * s := by nlinarith [Nat.zero_le (m * m * s)]
      _ ≤ s * s * s := Nat.mul_le_mul_right _ a
      _ = s ^ 3 := by ring
      _ ≤ L := h1
  have m2 : 4 ≤ m * m := by nlinarith
  refine ⟨s, m, m - 1, s0, by omega, le_trans ?_ g1, ?_, by omega, ?_⟩
  · gcongr
    have : (2 + L : ℝ) ≤ (2 * m + 4) ^ 3 := by
      have : 2 + L ≤ (2 * m + 4) ^ 3 := by
        have a : (s + 1) ^ 3 ≤ (2 * m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
        nlinarith [Nat.zero_le (m ^ 2), Nat.zero_le m]
      exact_mod_cast this
    calc Real.log (2 + L) ≤ Real.log ((2 * m + 4) ^ 3) := Real.log_le_log (by positivity) this
      _ = 3 * Real.log (2 * m + 4) := by rw [Real.log_pow]; norm_num
  · rw [Nat.sub_add_cancel (by omega)]; omega
  · have cm : c ^ m ≤ 1 / s := by
      have : (s : ℝ) ≤ 3 * m := by exact_mod_cast (by omega : s ≤ 3 * m)
      rw [le_div_iff₀ sR]
      calc c ^ m * s ≤ c ^ m * (3 * m) := by gcongr
        _ = 3 * (m * c ^ m) := by ring
        _ ≤ 1 := by linarith
    have ct : 1 / (2 * s) ≤ cr L := by
      refine le_cr (by positivity) ?_
      rw [div_pow, one_pow, one_div]
      refine inv_anti₀ LR ?_
      have : L ≤ (2 * s) ^ 3 := h2.le.trans (Nat.pow_le_pow_left (by omega) 3)
      exact_mod_cast this
    have e : 1 / (2 * (s : ℝ)) = 1 / s / 2 := by field_simp
    rw [e] at ct
    have q0 : 0 < 1 / (s : ℝ) := by positivity
    rw [le_div_iff₀ (by positivity)]
    generalize 1 / (s : ℝ) = q at *
    nlinarith
end KagomeGap
