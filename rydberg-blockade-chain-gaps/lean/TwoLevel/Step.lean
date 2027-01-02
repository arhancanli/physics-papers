import TwoLevel.Odd
import TwoLevel.Levels

/-! Theorem 2: the step from `(L, b)` to `(2L, 2b)`, and the levels of all even rings from `2L` to `4L`. -/

namespace TwoLevel

variable {S : RingSystem} {L : ℕ} {b u d e₁ e₂ v : ℝ}

theorem TwoData.mono {u' d' e₁' e₂' v' : ℝ} (h : TwoData S L b u d e₁ e₂ v) (hu : u ≤ u') (hd : d ≤ d')
    (h1 : e₁ ≤ e₁') (h2 : e₂ ≤ e₂') (hv : v ≤ v') : TwoData S L b u' d' e₁' e₂' v' where
  negative := h.negative
  second := by linarith [h.second]
  rest := h.rest.trans hu
  upper := h.upper.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  upper' := h.upper'.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  lower := (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)).trans h.lower

theorem TwoLevels.mono {N : ℕ} {g δ δ' : ℝ} (h : TwoLevels S N g δ) (hδ : δ ≤ δ') : TwoLevels S N g δ' := by
  obtain ⟨i₀, i₁, h0, h1, h2, h3⟩ := h
  exact ⟨i₀, i₁, h0, h1, by linarith, h3⟩

theorem div_sq_le {a c t z y : ℝ} (hc : 0 < c) (h : z * c ≤ a * y) (ht : a ≤ t * c) (hy : 0 ≤ y) : z ≤ t * y := by
  refine le_of_mul_le_mul_right (h.trans ?_) hc
  calc a * y ≤ t * c * y := mul_le_mul_of_nonneg_right ht hy
    _ = t * y * c := by ring

/-- Theorem 2.  All numbers after the first line are intermediate; the hypotheses are inequalities between
numbers.  The first five of them contain `T(2L,2b) ≥ (1-v)/2`, the next ones its better form `v₂`. -/
theorem step (hb : 0 < b) (hL : 2 ≤ L) (he : Even L) (D : TwoData S L b u d e₁ e₂ v)
    {G Sq s σ A B C U V x u₂ d₂ G₂ Sq₂ s₂ t ea Ra ρa v₂ G₃ Sq₃ s₃ e₁' Rb ρb e₂' v₄ t₄ e₄ Rc ρc u' d' v' : ℝ}
    (P1 : PointNum u d e₁ v G Sq s) (hσ : σ + s ^ 2 ≤ Sq) (O : OddNum L u d σ s A B C U V x u₂ d₂)
    (P2 : PointNum u₂ d₂ e₂ v G₂ Sq₂ s₂) (hs₂ : s₂ ^ 2 ≤ Sq₂) (ht : 2 + s ^ 2 ≤ t * (1 + (1 - d) ^ 2) ^ 2)
    (ha : 2 * (2 + s₂ ^ 2) ≤ (1 + ea) * (1 + (1 - d₂) ^ 2) ^ 2) (Oa : OutNum v t ea Ra ρa)
    (hv₂ : 1 - v₂ ≤ (1 - ρa) ^ 2) (P3 : PointNum u₂ d₂ e₂ v₂ G₃ Sq₃ s₃) (hs₃ : s₃ ^ 2 ≤ Sq₃)
    (h1 : 2 * (2 + s₃ ^ 2) ≤ (1 + e₁') * (1 + (1 - d₂) ^ 2) ^ 2) (Ob : OutNum v t e₁' Rb ρb)
    (h2 : 4 * (e₁' + 1 - (1 - ρb) ^ 2) * (1 - ρb) ^ 2 + 8 * ρb ^ 4 ≤ e₂' * (1 - ρb) ^ 4)
    (hv₄ : (1 - v₄) * (2 + u ^ 4) ^ 2 ≤ σ ^ 2) (ht₄ : 2 + s ^ 4 ≤ t₄ * (1 + (1 - d) ^ 4) ^ 2)
    (he₄ : 2 * (2 + s₃ ^ 4) ≤ (1 + e₄) * (1 + (1 - d₂) ^ 4) ^ 2) (Oc : OutNum v₄ t₄ e₄ Rc ρc)
    (hv' : 1 - v' ≤ (1 - ρc) ^ 2) (hu' : u₂ ^ 2 ≤ u') (hd' : 1 - d' ≤ (1 - d₂) ^ 2) :
    TwoData S (2 * L) (2 * b) u' d' e₁' e₂' v' ∧
      ∀ {v₅ t₅ e₅ R ρ g δ γ Γ : ℝ}, (1 - v₅) * (2 + u ^ 2) ^ 2 ≤ σ ^ 2 →
        2 + s ^ 2 ≤ t₅ * (1 + (1 - d) ^ 4) ^ 2 → 2 * (2 + s₃ ^ 2) ≤ (1 + e₅) * (1 + (1 - d₂) ^ 4) ^ 2 →
        OutNum v₅ t₅ e₅ R ρ → 0 ≤ g → e₅ + 1 - (1 - ρ) ^ 2 ≤ g ^ 2 → g < 1 - ρ → g ≤ δ * (1 - ρ - g) →
        Real.exp γ ≤ Γ → 2 * R * Γ * (1 - ρ + g) ≤ (1 - ρ - g) * (1 - v₅) →
        ∀ N, Even N → 2 * L ≤ N → N ≤ 4 * L → TwoLevels S N (γ / b) (δ / b) := by
  have h2b : 0 < 2 * b := by linarith
  have hβ := S.top_pos _ h2b
  have q4 : 2 * (2 * b) = 4 * b := by ring
  have q8 : 4 * (2 * b) = 8 * b := by ring
  have hu : rest 0 1 (fun a => (|S.κ b a| / S.κ b 0) ^ L) ≤ u := by
    rw [rest_nat (S.summable_ratio hb hL _)]; exact D.rest
  have P := point hb hL he hu D.second D.upper D.lower P1 (by linarith [O.σ1]) hσ
  obtain ⟨neg2, sec2, rest2⟩ := odd_step hb hL D.negative P O
  have hL2 : 2 ≤ 2 * L := by omega
  have e2L : Even (2 * L) := even_two_mul L
  have e4L : Even (4 * L) := by rw [show 4 * L = 2 * (2 * L) by ring]; exact even_two_mul _
  have Zp : ∀ N, 2 ≤ N → Even N → 0 < S.Z b N := fun N h1 h2 => S.Z_pos hb h1 h2
  have up2 := D.upper'
  -- first round
  have low1 : (1 - v) * S.Z (2 * b) (2 * L) ^ 2 ≤ 2 * S.Z (4 * b) (2 * L) :=
    S.lower_two hb hL2 (Zp _ hL2 e2L) D.lower
  have P' := point (σ := 0) h2b hL he rest2 sec2 (by rw [q4]; exact up2) (by rw [q4]; exact low1) P2 le_rfl
    (by linarith)
  have cd2 : 0 < (1 + (1 - d) ^ 2) ^ 2 := by positivity
  have cd4 : 0 < (1 + (1 - d) ^ 4) ^ 2 := by
    have : 0 ≤ (1 - d) ^ 4 := (by decide : Even 4).pow_nonneg _
    positivity
  have ce2 : 0 < (1 + (1 - d₂) ^ 2) ^ 2 := by positivity
  have ce4 : 0 < (1 + (1 - d₂) ^ 4) ^ 2 := by
    have : 0 ≤ (1 - d₂) ^ 4 := (by decide : Even 4).pow_nonneg _
    positivity
  have t2 : S.Z (2 * b) (2 * L) ≤ t * S.Z b (2 * L) ^ 2 :=
    div_sq_le cd2 (P.upper hb hL e2L (m₁ := 2) (m₂ := 2) (by norm_num) le_rfl le_rfl) ht (sq_nonneg _)
  have up : ∀ {s' e' : ℝ} {m₁ m₂ N : ℕ}, Pair S L (2 * b) u₂ d₂ 0 s' → Even N → 1 ≤ m₁ → m₁ * L ≤ N →
      N ≤ m₂ * L → 0 < (1 + (1 - d₂) ^ m₂) ^ 2 → 2 * (2 + s' ^ m₁) ≤ (1 + e') * (1 + (1 - d₂) ^ m₂) ^ 2 →
      2 * S.Z (4 * b) N ≤ (1 + e') * S.Z (2 * b) N ^ 2 := by
    intro s' e' m₁ m₂ N hP hN h1 h2 h3 hc h
    have := hP.upper h2b hL hN h1 h2 h3
    rw [q4] at this
    exact div_sq_le hc (by linarith) h (sq_nonneg _)
  have a3 := up P' e2L (by norm_num) le_rfl le_rfl ce2 ha
  have low2 : (1 - v₂) * S.Z (2 * b) (2 * L) ^ 2 ≤ 2 * S.Z (4 * b) (2 * L) :=
    (mul_le_mul_of_nonneg_right hv₂ (sq_nonneg _)).trans
      (ring_improve hb hL2 (Zp _ hL2 e2L) Oa D.lower t2 a3)
  -- second round
  have P'' := point (σ := 0) h2b hL he rest2 sec2 (by rw [q4]; exact up2) (by rw [q4]; exact low2) P3 le_rfl
    (by linarith)
  have b3 := up P'' e2L (by norm_num) le_rfl le_rfl ce2 h1
  have b4 := ring_eight hb hL2 (Zp _ hL2 e2L) Ob D.lower t2 b3 h2
  -- the ring of `4L` sites
  have hL4 : 2 ≤ 4 * L := by omega
  have c1 : (1 - v₄) * S.Z b (4 * L) ^ 2 ≤ 2 * S.Z (2 * b) (4 * L) := by
    have h := P.lower hb hL e4L (m₁ := 4) (by norm_num) le_rfl le_rfl
    have hc : 0 < (2 + u ^ 4) ^ 2 := by
      have : 0 ≤ u ^ 4 := (by decide : Even 4).pow_nonneg _
      positivity
    refine le_of_mul_le_mul_right ?_ hc
    linarith [mul_le_mul_of_nonneg_right hv₄ (sq_nonneg (S.Z b (4 * L)))]
  have c2 : S.Z (2 * b) (4 * L) ≤ t₄ * S.Z b (4 * L) ^ 2 :=
    div_sq_le cd4 (P.upper hb hL e4L (m₁ := 4) (m₂ := 4) (by norm_num) le_rfl le_rfl) ht₄ (sq_nonneg _)
  have c3 := up P'' e4L (by norm_num) le_rfl le_rfl ce4 he₄
  have c4 := ring_improve hb hL4 (Zp _ hL4 e4L) Oc c1 c2 c3
  refine ⟨⟨neg2, ?_, ?_, by rw [q4]; exact b3, by rw [q8, q4]; exact b4, ?_⟩, ?_⟩
  · rw [mul_comm 2 L, pow_mul]
    exact hd'.trans (pow_le_pow_left₀ (by linarith [O.d₂1]) sec2 2)
  · rw [← rest_nat (S.summable_ratio h2b hL2 _)]
    exact (rest_pow_ge_le (y := fun a => |S.κ (2 * b) a| / S.κ (2 * b) 0) (fun a => by positivity) (S.ratio_le_one h2b) (by omega) (by norm_num) le_rfl
      (S.summable_ratio h2b hL _) rest2).trans hu'
  · rw [q4, show 2 * (2 * L) = 4 * L by ring]
    exact (mul_le_mul_of_nonneg_right hv' (sq_nonneg _)).trans c4
  · intro v₅ t₅ e₅ R ρ g δ γ Γ hv5 ht5 he5 O5 g0 hg g1 hδ hΓ hγ N hN hN1 hN2
    have hN' : 2 ≤ N := hL2.trans hN1
    have f1 : (1 - v₅) * S.Z b N ^ 2 ≤ 2 * S.Z (2 * b) N := by
      have h := P.lower hb hL hN (m₁ := 2) (by norm_num) hN1 hN2
      have hc : 0 < (2 + u ^ 2) ^ 2 := by positivity
      refine le_of_mul_le_mul_right ?_ hc
      linarith [mul_le_mul_of_nonneg_right hv5 (sq_nonneg (S.Z b N))]
    have f2 : S.Z (2 * b) N ≤ t₅ * S.Z b N ^ 2 :=
      div_sq_le cd4 (P.upper hb hL hN (m₁ := 2) (m₂ := 4) (by norm_num) hN1 hN2) ht5 (sq_nonneg _)
    have f3 := up P'' hN (m₁ := 2) (m₂ := 4) (by norm_num) hN1 hN2 ce4 he5
    exact ring_levels hb hN' (Zp _ hN' hN) O5 f1 f2 f3 g0 hg g1 hδ hΓ hγ

end TwoLevel
