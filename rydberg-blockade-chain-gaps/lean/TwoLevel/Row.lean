import TwoLevel.Step

/-! From one step to all even rings: a `Row` carries all numbers of Theorem 2 for one step (without `L`). -/

namespace TwoLevel

/-- All numbers of one step.  Every field that is not a number is an inequality between numbers. -/
structure Row (u d e₁ e₂ v u' d' e₁' e₂' v' Γ c : ℝ) where
  (G Sq s σ A B C x u₂ d₂ G₂ Sq₂ s₂ t ea Ra ρa v₂ G₃ Sq₃ s₃ Rb ρb v₄ t₄ e₄ Rc ρc v₅ t₅ e₅ R ρ g δ : ℝ)
  P1 : PointNum u d e₁ v G Sq s
  hσ : σ + s ^ 2 ≤ Sq
  O : FreeNum u d σ s A B C x u₂ d₂
  P2 : PointNum u₂ d₂ e₂ v G₂ Sq₂ s₂
  hs₂ : s₂ ^ 2 ≤ Sq₂
  ht : 2 + s ^ 2 ≤ t * (1 + (1 - d) ^ 2) ^ 2
  ha : 2 * (2 + s₂ ^ 2) ≤ (1 + ea) * (1 + (1 - d₂) ^ 2) ^ 2
  Oa : OutNum v t ea Ra ρa
  hv₂ : 1 - v₂ ≤ (1 - ρa) ^ 2
  P3 : PointNum u₂ d₂ e₂ v₂ G₃ Sq₃ s₃
  hs₃ : s₃ ^ 2 ≤ Sq₃
  h1 : 2 * (2 + s₃ ^ 2) ≤ (1 + e₁') * (1 + (1 - d₂) ^ 2) ^ 2
  Ob : OutNum v t e₁' Rb ρb
  h2 : 4 * (e₁' + 1 - (1 - ρb) ^ 2) * (1 - ρb) ^ 2 + 8 * ρb ^ 4 ≤ e₂' * (1 - ρb) ^ 4
  hv₄ : (1 - v₄) * (2 + u ^ 4) ^ 2 ≤ σ ^ 2
  ht₄ : 2 + s ^ 4 ≤ t₄ * (1 + (1 - d) ^ 4) ^ 2
  he₄ : 2 * (2 + s₃ ^ 4) ≤ (1 + e₄) * (1 + (1 - d₂) ^ 4) ^ 2
  Oc : OutNum v₄ t₄ e₄ Rc ρc
  hv' : 1 - v' ≤ (1 - ρc) ^ 2
  hu' : u₂ ^ 2 ≤ u'
  hd' : 1 - d' ≤ (1 - d₂) ^ 2
  hv₅ : (1 - v₅) * (2 + u ^ 2) ^ 2 ≤ σ ^ 2
  ht₅ : 2 + s ^ 2 ≤ t₅ * (1 + (1 - d) ^ 4) ^ 2
  he₅ : 2 * (2 + s₃ ^ 2) ≤ (1 + e₅) * (1 + (1 - d₂) ^ 4) ^ 2
  Od : OutNum v₅ t₅ e₅ R ρ
  g0 : 0 ≤ g
  hg : e₅ + 1 - (1 - ρ) ^ 2 ≤ g ^ 2
  g1 : g < 1 - ρ
  hδ : g ≤ δ * (1 - ρ - g)
  hγ : 2 * R * Γ * (1 - ρ + g) ≤ (1 - ρ - g) * (1 - v₅)
  δ0 : 0 ≤ δ
  hc : δ * Γ ≤ c

/-- The conclusion for all even rings from `2L` on: gap `g/b`, splitting at most `c exp(-gN/(4L))/b`. -/
def Tail (S : RingSystem) (L : ℕ) (b g c : ℝ) : Prop :=
  ∀ N, Even N → 2 * L ≤ N → TwoLevels S N (g / b) (c * Real.exp (-(g * N / (4 * L))) / b)

/-- Data with these five numbers give the conclusion at every `L`, `b` and every `g` with `exp g ≤ Γ`. -/
def Good (u d e₁ e₂ v Γ c : ℝ) : Prop :=
  ∀ (S : RingSystem) (L : ℕ) (b g : ℝ), Even L → 2 ≤ L → 0 < b → 0 ≤ g → Real.exp g ≤ Γ →
    TwoData S L b u d e₁ e₂ v → Tail S L b g c

variable {u d e₁ e₂ v u' d' e₁' e₂' v' Γ c : ℝ}

theorem Row.levels (r : Row u d e₁ e₂ v u' d' e₁' e₂' v' Γ c) {S : RingSystem} {L : ℕ} {b g : ℝ}
    (he : Even L) (hL : 2 ≤ L) (hb : 0 < b) (g0 : 0 ≤ g) (hΓ : Real.exp g ≤ Γ)
    (D : TwoData S L b u d e₁ e₂ v) :
    TwoData S (2 * L) (2 * b) u' d' e₁' e₂' v' ∧ ∀ N, Even N → 2 * L ≤ N → N ≤ 4 * L →
      TwoLevels S N (g / b) (c * Real.exp (-(g * N / (4 * L))) / b) := by
  obtain ⟨h1, h2⟩ := step hb hL he D r.P1 r.hσ (r.O.odd hL) r.P2 r.hs₂ r.ht r.ha r.Oa r.hv₂ r.P3 r.hs₃ r.h1
    r.Ob r.h2 r.hv₄ r.ht₄ r.he₄ r.Oc r.hv' r.hu' r.hd'
  refine ⟨h1, fun N hN hN1 hN2 => ?_⟩
  refine (h2 r.hv₅ r.ht₅ r.he₅ r.Od r.g0 r.hg r.g1 r.hδ hΓ r.hγ N hN hN1 hN2).mono ?_
  refine div_le_div_of_nonneg_right ?_ hb.le
  have hL0 : (0 : ℝ) < 4 * L := by have : 0 < L := by omega
                                   positivity
  have hx : g * N / (4 * L) ≤ g := by
    rw [div_le_iff₀ hL0]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hN2) g0
  have c0 : 0 ≤ c := (mul_nonneg r.δ0 ((Real.exp_pos g).le.trans hΓ)).trans r.hc
  have e1 : Real.exp (-g) ≤ Real.exp (-(g * N / (4 * L))) := Real.exp_le_exp.2 (by linarith)
  have e2 : 1 ≤ Γ * Real.exp (-g) := by
    have := mul_le_mul_of_nonneg_right hΓ (Real.exp_pos (-g)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
  calc r.δ = r.δ * 1 := (mul_one _).symm
    _ ≤ r.δ * (Γ * Real.exp (-g)) := mul_le_mul_of_nonneg_left e2 r.δ0
    _ = r.δ * Γ * Real.exp (-g) := by ring
    _ ≤ c * Real.exp (-g) := mul_le_mul_of_nonneg_right r.hc (Real.exp_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left e1 c0

theorem tail_of_double {S : RingSystem} {L M : ℕ} {b g c : ℝ} (hL : 2 ≤ L)
    (h : ∀ N, Even N → 2 * (2 * L) ≤ N → N ≤ M →
      TwoLevels S N (2 * g / (2 * b)) (2 * c * Real.exp (-(2 * g * N / (4 * (2 * L : ℕ)))) / (2 * b)))
    (h' : ∀ N, Even N → 2 * L ≤ N → N ≤ 4 * L → TwoLevels S N (g / b) (c * Real.exp (-(g * N / (4 * L))) / b)) :
    ∀ N, Even N → 2 * L ≤ N → N ≤ M → TwoLevels S N (g / b) (c * Real.exp (-(g * N / (4 * L))) / b) := by
  intro N hN h1 hM
  rcases le_total N (4 * L) with h2 | h2
  · exact h' N hN h1 h2
  · have h3 := h N hN (by omega) hM
    have q1 : 2 * g / (2 * b) = g / b := mul_div_mul_left _ _ two_ne_zero
    have q2 : 2 * g * (N : ℝ) / (4 * ((2 * L : ℕ) : ℝ)) = g * N / (4 * L) := by
      push_cast
      rw [show 2 * g * (N : ℝ) = 2 * (g * N) by ring, show 4 * (2 * (L : ℝ)) = 2 * (4 * L) by ring]
      exact mul_div_mul_left _ _ two_ne_zero
    rw [q1, q2, mul_assoc 2 c, mul_div_mul_left _ _ two_ne_zero] at h3
    exact h3

theorem exp_two_mul_le {g Γ : ℝ} (h : Real.exp g ≤ Γ) : Real.exp (2 * g) ≤ Γ ^ 2 := by
  have : Real.exp (2 * g) = Real.exp g ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
  rw [this]; exact pow_le_pow_left₀ (Real.exp_pos g).le h 2

theorem Row.good (r : Row u d e₁ e₂ v u' d' e₁' e₂' v' Γ c) {Γ' : ℝ} (hΓ' : Γ ^ 2 ≤ Γ')
    (h : Good u' d' e₁' e₂' v' Γ' (2 * c)) : Good u d e₁ e₂ v Γ c := by
  intro S L b g he hL hb g0 hΓ D
  obtain ⟨h1, h2⟩ := r.levels he hL hb g0 hΓ D
  intro N hN hN1
  exact tail_of_double hL (M := N) (fun N' a1 a2 _ => h S (2 * L) (2 * b) (2 * g) (even_two_mul L) (by omega)
    (by linarith) (by linarith) ((exp_two_mul_le hΓ).trans hΓ') h1 N' a1 a2) h2 N hN hN1 le_rfl

theorem Good.mono {u₁ d₁ a₁ a₂ w : ℝ} (h : Good u d e₁ e₂ v Γ c) (h1 : u₁ ≤ u) (h2 : d₁ ≤ d) (h3 : a₁ ≤ e₁)
    (h4 : a₂ ≤ e₂) (h5 : w ≤ v) : Good u₁ d₁ a₁ a₂ w Γ c :=
  fun S L b g he hL hb g0 hΓ D => h S L b g he hL hb g0 hΓ (D.mono h1 h2 h3 h4 h5)

end TwoLevel
