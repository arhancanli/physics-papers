/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Real

/-! # The circuit with the real coins

`Steps` (Walker) says only that SOME coins exist.  `StepsReal` adds: `z s` is the set of ALL states `(U, M)` of the model that fit the state `s` of the walk (its chain is cut, the lost cells are outside and away from its plan), and in every state the coins are those of the comparison (`Ensemble.RealAt`), as long as the walk has not
left the region (`State.Low`: a try that began nearer to `e₀` than `n / 2^20`; there no real coins are asked for, and none exist when the first window contains `e₀`).
`circuit_real`: then the ratios `Z(M + e₀) / Z(M)` of any two functionals differ by at most `h C exp (-κ n)`, which is (LT) of the text. -/

namespace KagomeFront

open Finset

variable {c : Params} {K Kf : ℝ} {Λ : Law} {ι : Type*} [Fintype ι]

/-- the try began too near to `e₀`.  This is improbable (the tries begin at heights between `n/1024` and `n/440`); the text stops there. -/
def State.Low (s : State c K Kf Λ) : Prop := s.ph = 0 ∧ av 0 (s.B.Γ.p s.B.a) < c.n / 1048576

/-- **The hypothesis that is left, with the real coins.**  `h`: a bound for all ratios while the lost cells are away from `e₀` (`h₁` of the text); in phase 7 the circuit is closed and all lost cells are outside. -/
def StepsReal (c : Params) (K Kf : ℝ) (Λ : Law) (ι : Type*) [Fintype ι] (m : Ensemble) (z : State c K Kf Λ → Set m.St) (h : ℝ) : Prop := ∀ s : State c K Kf Λ,
  (∀ u ∈ z s, m.Osc u h) ∧ (s.ph = 7 → ∀ u ∈ z s, m.Osc u 0) ∧
    ∃ D : Coins (State c K Kf Λ) ι, At D s ∧ (s.ph ≠ 7 → ¬ s.Low → m.RealAt D z s)

/-- a try that began too low goes on as `At` asks for, but its final direction is never raised (`Round` is false); so it never closes -/
theorem exists_real_rule {m : Ensemble} {z : State c K Kf Λ → Set m.St} {h : ℝ} (H : StepsReal c K Kf Λ ι m z h) :
    ∃ C : Coins (State c K Kf Λ) ι, Follows C ∧ (∀ s, s.ph ≠ 7 → ¬ s.Low → m.RealAt C z s) ∧ ∀ s, s.Low → ∀ i, (C.next s i).Low := by
  classical
  choose top done D hD real using H
  let bad : State c K Kf Λ → Prop := fun s => s.Low ∧ ¬ s.start ∧ ¬ (ruleOf (D s)).failed c s ∧ ¬ ((ruleOf (D s)).safe c s ∧ ¬ s.turn)
  let D' : State c K Kf Λ → Coins (State c K Kf Λ) ι := fun s => if bad s then { D s with next := fun t _ => t } else D s
  have stay : ∀ s, bad s → At { D s with next := fun t _ => t } s := fun s ⟨lo, ns, nf, nb⟩ => by
    have p0 : s.ph = 0 := lo.1
    refine ⟨fun _ _ _ => Or.inl rfl, fun h => absurd h ns, fun h => absurd h nf, fun _ _ _ h1 h2 _ => absurd ⟨h2, h1⟩ nb, fun _ _ _ _ _ rd _ _ => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    have ao := s.B.a_le
    have t0 : s.tag s.B.a = 0 := by have := s.tag_le s.B.a le_rfl ao; omega
    have := (rd s.B.a le_rfl ao (by omega)).2
    rw [t0] at this
    exact absurd lo.2 (not_lt.mpr (by exact_mod_cast this))
  have hD' : ∀ s, At (D' s) s := fun s => by
    by_cases b : bad s
    · rw [show D' s = { D s with next := fun t _ => t } from if_pos b]; exact stay s b
    · rw [show D' s = D s from if_neg b]; exact hD s
  let C : Coins (State c K Kf Λ) ι := ⟨fun s => (D' s).p s, fun s => (D' s).next s, fun s => (D' s).p_nonneg s, fun s => (D' s).p_sum s⟩
  have F : Follows C := fun s => At.transport (D := D' s) rfl rfl (hD' s)
  refine ⟨C, F, fun s p7 lo => ?_, fun s lo i => ?_⟩
  · have e : D' s = D s := if_neg fun b => lo b.1
    refine Ensemble.RealAt.transport (D := D s) ?_ ?_ (real s p7 lo)
    · change (D' s).p s = _; rw [e]
    · change (D' s).next s = _; rw [e]
  · have p0 : s.ph = 0 := lo.1
    have A := F s
    have begun : ∀ t : State c K Kf Λ, t.start → av 0 (t.B.Γ.p t.B.a) ≤ av 0 (s.B.Γ.p s.B.a) → t.Low := fun t t1 t2 => ⟨((F t).begins t1).1, t2.trans_lt lo.2⟩
    by_cases st : s.start
    · rcases (A.begins st).2.2 i with f | ⟨f1, -, f3⟩
      · have e : (C.next s i).B.Γ.p (C.next s i).B.a = s.B.Γ.p s.B.a := f.base
        exact ⟨f.ph, by rw [e]; exact lo.2⟩
      · exact begun _ f1 f3
    by_cases fa : (ruleOf C).failed c s
    · obtain ⟨f1, -, f3⟩ := A.fails fa i
      exact begun _ f1 f3
    by_cases ok : (ruleOf C).safe c s ∧ ¬ s.turn
    · have M := (A.unit (by omega) st fa ok.2 ok.1 (fun h => absurd h (by omega))).2.1 i
      have e : (C.next s i).B.Γ.p (C.next s i).B.a = s.B.Γ.p s.B.a := move_base M.path
      exact ⟨M.ph.trans p0, by rw [e]; exact lo.2⟩
    · have b : bad s := ⟨lo, st, fa, ok⟩
      have e : C.next s i = s := by
        change (D' s).next s i = s
        rw [show D' s = { D s with next := fun t _ => t } from if_pos b]
      rw [e]; exact lo

/-- `circuit_lattice` for every rule that follows the moves -/
theorem circuit_follows {ι : Type*} [Fintype ι] {q J p₀ η K₁ K₃ K₀ K : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hη : 0 < η) (hK₃ : 0 ≤ K₃) (hK₀ : 0 ≤ K₀)
    (hK : 0 ≤ K) (hK₁ : K + J + 2 * η ≤ K₁) :
    ∃ δ c₂ : ℝ, 0 < δ ∧ 0 < c₂ ∧ ∃ lam₀ : ℕ, ∀ lam, lam₀ ≤ lam → ∀ ps K₂ pc Kf : ℝ, 0 < ps → 2 ≤ Kf → Kf + 2 ≤ K₂ → 0 < pc → pc ≤ 1 →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ n : ℝ, 0 ≤ n → ∀ (Λ : Law) (w : Coins (State ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ K Kf Λ) ι), Follows w →
        ∀ s, s.start → n / 1024 ≤ av 0 (s.B.Γ.p s.B.a) → av 0 (s.B.Γ.p s.B.a) ≤ n / 440 →
          ∃ N, w.pr N s (fun f => ∀ j, j ≤ N → (f j).ph ≠ 7) ≤ C * Real.exp (-(κ * n)) := by
  obtain ⟨δ, c₂, h1, h2, lam₀, h3⟩ := circuit (ι := ι) hq hJ hp hp1 hη (by linarith : 0 ≤ K₁) hK₃ hK₀
  refine ⟨δ, c₂, h1, h2, lam₀, fun lam hl ps K₂ pc Kf a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨C, κ, k1, k2⟩ := h3 lam hl ps K₂ pc a1 (by linarith) a4 a5
  refine ⟨max C (Real.exp (κ * (1048576 * Kf))), κ, k1, fun n hn Λ w hw s b1 b2 b3 => ?_⟩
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

/-- **(LT) of the text from single steps with real coins.**  `u`: the state `(∅, {k_1, ..., k_{i-1}})` at the start; the values of `Z(M + e₀) / Z(M)` for two positive functionals differ by at most `h C exp (-κ n)`. -/
theorem circuit_real {ι : Type*} [Fintype ι] {q J p₀ η K₁ K₃ K₀ K : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) (hη : 0 < η) (hK₃ : 0 ≤ K₃) (hK₀ : 0 ≤ K₀)
    (hK : 0 ≤ K) (hK₁ : K + J + 2 * η ≤ K₁) :
    ∃ δ c₂ : ℝ, 0 < δ ∧ 0 < c₂ ∧ ∃ lam₀ : ℕ, ∀ lam, lam₀ ≤ lam → ∀ ps K₂ pc Kf : ℝ, 0 < ps → 2 ≤ Kf → Kf + 2 ≤ K₂ → 0 < pc → pc ≤ 1 →
      ∃ C κ : ℝ, 0 < κ ∧ ∀ n : ℝ, 0 ≤ n → ∀ (Λ : Law) (m : Ensemble) (z : State ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ K Kf Λ → Set m.St) (h : ℝ), 0 ≤ h →
        StepsReal ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ K Kf Λ ι m z h →
          ∀ s : State ⟨q, J, p₀, η, K₁, K₃, K₀, δ, c₂, lam, ps, K₂, pc, n⟩ K Kf Λ, s.start → n / 1024 ≤ av 0 (s.B.Γ.p s.B.a) → av 0 (s.B.Γ.p s.B.a) ≤ n / 440 →
            ∀ u ∈ z s, ∀ x ∈ m.R u, ∀ y ∈ m.R u, |x - y| ≤ h * (C * Real.exp (-(κ * n))) := by
  obtain ⟨δ, c₂, h1, h2, lam₀, h3⟩ := circuit_follows (ι := ι) hq hJ hp hp1 hη hK₃ hK₀ hK hK₁
  refine ⟨δ, c₂, h1, h2, lam₀, fun lam hl ps K₂ pc Kf a1 a2 a3 a4 a5 => ?_⟩
  obtain ⟨C, κ, k1, k2⟩ := h3 lam hl ps K₂ pc Kf a1 a2 a3 a4 a5
  refine ⟨C, κ, k1, fun n hn Λ m z h h0 H s b1 b2 b3 u hu => ?_⟩
  obtain ⟨w, F, real, low⟩ := exists_real_rule H
  obtain ⟨N, hN⟩ := k2 n hn Λ w F s b1 b2 b3
  have P := Ensemble.osc_le_pr (C := w) (z := z) (Done := fun t => t.ph = 7) (Low := State.Low) h0 (fun s => (H s).1) (fun s => (H s).2.1) real N s u hu
  refine P.mono (mul_le_mul_of_nonneg_left (le_trans (w.pr_mono N s _ _ fun f hf ev j hj e7 => ?_) hN) h0)
  obtain ⟨i, i1, i2⟩ := ev j hj e7
  have go : ∀ k, i + k ≤ N → (f (i + k)).Low := fun k => by
    induction k with
    | zero => exact fun _ => i2
    | succ k ih =>
      intro hk
      obtain ⟨r, hr⟩ := hf.2 (i + k) (by omega)
      rw [show i + (k + 1) = i + k + 1 by omega, hr]
      exact low _ (ih (by omega)) r
  have := (go (j - i) (by omega)).1
  rw [show i + (j - i) = j by omega] at this
  omega

end KagomeFront

#print axioms KagomeFront.circuit_real
#print axioms KagomeFront.Ensemble.real_unit
#print axioms KagomeFront.Ensemble.real_start
