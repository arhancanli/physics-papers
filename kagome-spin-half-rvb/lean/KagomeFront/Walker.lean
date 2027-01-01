/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Lawful
import KagomeFront.Circuit

/-! # Section 9 for a walk on the lattice

`exists_rule`: if in every state there is a move as described by `At`, there is a rule that follows the moves.
`circuit_lattice`: then the circuit closes, except with probability `C exp (-κ n)`.  Nothing is assumed about long paths: `Steps` speaks about one step from one state. -/

namespace KagomeFront

open Finset

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι]

/-- **The hypothesis that is left:** in every state there is a move as the rule describes it. -/
def Steps (c : Params) (K Kf : ℝ) (Λ : Law) (ι : Type*) [Fintype ι] : Prop := ∀ s : State c K Kf Λ, ∃ D : Coins (State c K Kf Λ) ι, At D s

/-- `At` depends only on the results in this state and on their probabilities -/
theorem At.transport {C D : Coins (State c K Kf Λ) ι} {s : State c K Kf Λ} (hp : C.p s = D.p s) (hn : C.next s = D.next s) (h : At D s) : At C s := by
  have ch : ∀ W, (ruleOf C).chance W s = (ruleOf D).chance W s := by
    intro W
    unfold Coins.chance
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have e1 : (ruleOf C).next s i = (ruleOf D).next s i := congrFun hn i
    have e2 : (ruleOf C).p s i = (ruleOf D).p s i := congrFun hp i
    rw [e1, e2]
  have fa : (ruleOf D).Fall c s → (ruleOf C).Fall c s := by
    intro F
    change (∀ i, C.p s i = 0 ∨ c.p₀ ≤ C.p s i) ∧ (∀ i, (C.next s i).V - s.V ≤ c.J) ∧ ∑ i, C.p s i * ((C.next s i).V - s.V) ≤ -c.q
    rw [hp, hn]; exact F
  refine ⟨?_, fun h1 => ?_, ?_, fun h1 h2 h3 h4 h5 h6 => ?_, ?_, ?_, fun h1 h2 h3 h4 h5 h6 => ?_⟩
  · rw [hn]; exact h.moves
  · obtain ⟨b1, b2, b3⟩ := h.begins h1
    refine ⟨b1, by rw [ch]; exact b2, fun i => ?_⟩
    rw [hn]
    rcases b3 i with F | F
    · exact Or.inl ⟨F.ph, F.start, F.clock, F.base, F.X, F.depth, F.far, F.front, F.late⟩
    · exact Or.inr F
  · rw [hn]; exact h.fails
  · obtain ⟨u1, u2, u3⟩ := h.unit h1 h2 h3 h4 h5 h6
    exact ⟨fa u1, by rw [hn]; exact u2, fun l => ⟨fun q => by rw [ch]; exact (u3 l).1 q, fun q => by rw [ch]; exact (u3 l).2 q⟩⟩
  · rw [hn]; exact h.turned
  · rw [hn]; exact h.last
  · rcases h.close h1 h2 h3 h4 h5 h6 with ⟨u1, u2⟩ | ⟨u1, u2⟩
    · exact Or.inl ⟨fa u1, by rw [hn]; exact u2⟩
    · exact Or.inr ⟨by rw [hn]; exact u1, by rw [ch]; exact u2⟩

/-- **From one step to a rule.** -/
theorem exists_rule (h : Steps c K Kf Λ ι) : ∃ C : Coins (State c K Kf Λ) ι, Follows C := by
  classical
  choose D hD using h
  exact ⟨⟨fun s => (D s).p s, fun s => (D s).next s, fun s => (D s).p_nonneg s, fun s => (D s).p_sum s⟩, fun s => At.transport (D := D s) rfl rfl (hD s)⟩

/-- **Section 9 on the lattice.**  Constants as in `circuit`; `K`, `Kf` belong to the costs and to the size of the beginning of a try. -/
theorem circuit_lattice {ι : Type*} [Fintype ι] {q J p₀ η K₁ K₃ K₀ K : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hη : 0 < η) (hK₃ : 0 ≤ K₃) (hK₀ : 0 ≤ K₀)
    (hK : 0 ≤ K) (hK₁ : K + J + 2 * η ≤ K₁) :
    ∃ δ c₂ : ℝ, 0 < δ ∧ 0 < c₂ ∧ ∃ lam₀ : ℕ, ∀ lam, lam₀ ≤ lam → ∀ ps K₂ pc Kf : ℝ, 0 < ps → 2 ≤ Kf → Kf + 2 ≤ K₂ → 0 < pc → pc ≤ 1 →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ n : ℝ, 0 ≤ n → ∀ Λ : Law, Steps ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ K Kf Λ ι →
        ∃ w : Coins (State ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ K Kf Λ) ι, Follows w ∧
          ∀ s, s.start → n / 1024 ≤ av 0 (s.B.Γ.p s.B.a) → av 0 (s.B.Γ.p s.B.a) ≤ n / 440 →
            ∃ N, w.pr N s (fun f => ∀ j, j ≤ N → (f j).ph ≠ 7) ≤ C * Real.exp (-(κ * n)) := by
  obtain ⟨δ, c₂, h1, h2, lam₀, h3⟩ := circuit (ι := ι) hq hJ hp hp1 hη (by linarith : 0 ≤ K₁) hK₃ hK₀
  refine ⟨δ, c₂, h1, h2, lam₀, fun lam hl ps K₂ pc Kf a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨C, κ, k1, k2⟩ := h3 lam hl ps K₂ pc a1 (by linarith) a4 a5
  refine ⟨max C (Real.exp (κ * (1048576 * Kf))), κ, k1, fun n hn Λ st => ?_⟩
  obtain ⟨w, hw⟩ := exists_rule st
  refine ⟨w, hw, fun s b1 b2 b3 => ?_⟩
  have e0 := Real.exp_pos (-(κ * n))
  rcases le_or_gt (1048576 * Kf) n with big | small
  · have room : Room ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ K Kf := ⟨hη, hJ, hK, hK₁, a2, a3, by change Kf ≤ n / 1048576; linarith⟩
    obtain ⟨N, hN⟩ := k2 n hn _ (ruleOf w) (lawful_of_follows room hw) s b1 b2 b3
    exact ⟨N, hN.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) e0.le)⟩
  · refine ⟨0, (w.pr_le_one 0 s _).trans ?_⟩
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) e0.le)
    rw [← Real.exp_add, ← Real.exp_zero]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left small.le k1.le
    linarith

end KagomeFront
