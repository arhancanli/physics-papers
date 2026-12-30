import GMR.Check
import GMR.RandomLayers

/-!
# Giant magnetoresistance of coherent multilayers: summary of the theorems and their axioms

Source: "An inequality for the mean conductance of coherent magnetic multilayers with equal or
random spacers" (30 December 2026).

* Theorem 1 (one channel, equal spacers, one uniformly distributed phase, mirror symmetric layers):
  `meanTEqual_like`, `meanTEqual_alt`, `gap_formula`, `gap_pos`, `tendsto_parallel`,
  `tendsto_alternating`; together in `theorem_one`.
* Theorem 2 for ONE channel (independent spacer phases): fixed layers `independent_spacers`,
  `independent_spacers_strict`, `alternating_bound`; random layers `random_layers`,
  `random_layers_strict`.  NOT in Lean: `M ≥ 2` channels with Haar distributed mixing.
* Proposition 5 (three layers): `word_three_log`, `three_layers`.
* Theorem 3 (three dimensions, thick spacers, no average): `tendsto_equal`,
  `theorem_three_limits` (closed forms), `tendsto_generic`,
  `giant_magnetoresistance_equal`, `giant_magnetoresistance_generic`.
* Not in Lean: Propositions 4 (`M` channels), 6 and 7 and the numerical examples of the paper.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace GMR

/-- **Theorem 1.**  One channel, `N ≥ 2` layers with mirror symmetry, equal spacers whose common
phase is uniformly distributed.  `a = tanh α` and `b = tanh β` are the moduli of the reflection
amplitudes of a layer for the two spin directions, `n = ⌊N/2⌋`, `m = N - n`, `s = α + β`,
`d = α - β`.  The mean transmissions of `N` like layers and of the alternating sequence, the
difference of the mean conductances of the parallel and of the alternating state, its strict
positivity if `a ≠ b`, and the limits for many layers. -/
theorem theorem_one {A B : Scatterer} (hA : A.Unitary) (hB : B.Unitary) (mA : A.Mirror)
    (mB : B.Mirror) (tA : A.t ≠ 0) (tB : B.t ≠ 0) :
    let a := ‖A.r‖; let b := ‖B.r‖; let α := Real.artanh a; let β := Real.artanh b
    let s := α + β; let d := α - β
    (∀ N : ℕ, 2 ≤ N →
      let n := N / 2; let m := N - n
      let c₁ := if Even N then 1 else Real.cosh d
      let c₂ := if Even N then 1 else Real.cosh s
      meanTEqual (fun _ => A) N = 1 - a * Real.tanh (N * α) ∧
      meanTEqual (fun j => if Even j then A else B) N =
        1 - ((a + b) * Real.tanh (m * α + n * β) + (a - b) * Real.tanh (m * α - n * β)) / 2 ∧
      conductanceEqual A B parallel N - conductanceEqual A B alternating N =
        (a + b) * Real.sinh (N * s) *
            (1 / (Real.cosh (N * s) + c₁) - 1 / (Real.cosh (N * s) + Real.cosh (N * d))) +
          (a - b) * Real.sinh (N * d) *
            (1 / (Real.cosh (N * d) + c₂) - 1 / (Real.cosh (N * s) + Real.cosh (N * d))) ∧
      (a ≠ b → conductanceEqual A B alternating N < conductanceEqual A B parallel N)) ∧
    Tendsto (conductanceEqual A B parallel) atTop (𝓝 (2 - a - b)) ∧
    Tendsto (conductanceEqual A B alternating) atTop (𝓝 (2 - 2 * max a b)) ∧
    Tendsto (fun N => conductanceEqual A B parallel N - conductanceEqual A B alternating N) atTop
      (𝓝 |a - b|) := by
  intro a b α β s d
  refine ⟨fun N hN => ⟨?_, ?_, ?_, ?_⟩, tendsto_parallel hA hB mA mB tA tB,
    tendsto_alternating hA hB mA mB tA tB, ?_⟩
  · have h := meanTEqual_like hA mA tA (N := N) (by omega)
    have e : alt A A = fun _ => A := by funext j; simp [alt]
    rwa [e] at h
  · exact meanTEqual_alt hA hB mA mB tA tB (by omega)
  · exact gap_formula hA hB mA mB tA tB (by omega)
  · intro hab; exact gap_pos hA hB mA mB tA tB hab hN
  · have h := (tendsto_parallel hA hB mA mB tA tB).sub (tendsto_alternating hA hB mA mB tA tB)
    have e : 2 - ‖A.r‖ - ‖B.r‖ - (2 - 2 * max ‖A.r‖ ‖B.r‖) = |a - b| := by
      simp only [a, b]
      rcases le_total ‖B.r‖ ‖A.r‖ with h | h
      · rw [max_eq_left h, abs_of_nonneg (by linarith)]; ring
      · rw [max_eq_right h, abs_of_nonpos (by linarith)]; ring
    rwa [e] at h

/-- The two forms of the bound for the alternating state agree: `2√(ab) = (a + b) √(1 - P²)` with the
polarisation `P = (a - b)/(a + b)` of the current in the parallel state. -/
theorem polarisation_form {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    2 * Real.sqrt (a * b) = (a + b) * Real.sqrt (1 - ((a - b) / (a + b)) ^ 2) := by
  have hs : 0 < a + b := by linarith
  have e : 1 - ((a - b) / (a + b)) ^ 2 = (2 / (a + b)) ^ 2 * (a * b) := by field_simp; ring
  have h1 : Real.sqrt ((2 / (a + b)) ^ 2 * (a * b)) = 2 / (a + b) * Real.sqrt (a * b) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [e, h1, ← mul_assoc, mul_div_cancel₀ _ hs.ne']

/-- **Theorem 3 (a), the limits in closed form.**  Layers with mirror symmetry that transmit at every
open channel, equal spacers of thickness `D → ∞`: the conductances per area tend to the integrals of
the closed forms of Theorem 1 over the Fermi disc, with `a k`, `b k` the moduli of the reflection
amplitudes at the wave vector `k`. -/
theorem theorem_three_limits {kF : ℝ} {A B : ℝ × ℝ → Scatterer} (mA : MeasurableLayer A)
    (mB : MeasurableLayer B) (hA : ∀ k ∈ fermiDisc kF, (A k).Unitary)
    (hB : ∀ k ∈ fermiDisc kF, (B k).Unitary) (sA : ∀ k ∈ fermiDisc kF, (A k).Mirror)
    (sB : ∀ k ∈ fermiDisc kF, (B k).Mirror) (tA : ∀ k ∈ fermiDisc kF, (A k).t ≠ 0)
    (tB : ∀ k ∈ fermiDisc kF, (B k).t ≠ 0) {N : ℕ} (hN : 1 ≤ N) :
    let a : ℝ × ℝ → ℝ := fun k => ‖(A k).r‖
    let b : ℝ × ℝ → ℝ := fun k => ‖(B k).r‖
    let like : ℝ → ℝ := fun x => 1 - x * Real.tanh (N * Real.artanh x)
    let mixed : ℝ → ℝ → ℝ := fun x y => 1 - ((x + y) *
        Real.tanh ((N - N / 2 : ℕ) * Real.artanh x + (N / 2 : ℕ) * Real.artanh y) +
      (x - y) * Real.tanh ((N - N / 2 : ℕ) * Real.artanh x - (N / 2 : ℕ) * Real.artanh y)) / 2
    Tendsto (fun D : ℝ => conductance3D kF A B parallel (fun _ => D) N) atTop
        (𝓝 ((∫ k in fermiDisc kF, (like (a k) + like (b k))) / (2 * Real.pi) ^ 2)) ∧
      Tendsto (fun D : ℝ => conductance3D kF A B alternating (fun _ => D) N) atTop
        (𝓝 ((∫ k in fermiDisc kF, (mixed (a k) (b k) + mixed (b k) (a k))) / (2 * Real.pi) ^ 2)) := by
  intro a b like mixed
  have hs := measurableSet_fermiDisc kF
  constructor
  · have h := tendsto_equal mA mB hA hB parallel N
    rwa [setIntegral_congr_fun hs fun k hk => ?_] at h
    show conductanceEqual (A k) (B k) parallel N = like (a k) + like (b k)
    rw [conductanceEqual_parallel (hA k hk) (hB k hk) (sA k hk) (sB k hk) (tA k hk) (tB k hk) hN]
    simp only [like, a, b]; ring
  · have h := tendsto_equal mA mB hA hB alternating N
    rwa [setIntegral_congr_fun hs fun k hk => ?_] at h
    show conductanceEqual (A k) (B k) alternating N = mixed (a k) (b k) + mixed (b k) (a k)
    rw [conductanceEqual, Fintype.sum_bool, seen_alternating_true, seen_alternating_false,
      meanTEqual_alt (hA k hk) (hB k hk) (sA k hk) (sB k hk) (tA k hk) (tB k hk) hN,
      meanTEqual_alt (hB k hk) (hA k hk) (sB k hk) (sA k hk) (tB k hk) (tA k hk) hN]

end GMR

#print axioms GMR.theorem_one
#print axioms GMR.independent_spacers
#print axioms GMR.independent_spacers_strict
#print axioms GMR.alternating_bound
#print axioms GMR.random_layers
#print axioms GMR.random_layers_strict
#print axioms GMR.polarisation_form
#print axioms GMR.three_layers
#print axioms GMR.tendsto_equal
#print axioms GMR.theorem_three_limits
#print axioms GMR.tendsto_generic
#print axioms GMR.giant_magnetoresistance_equal
#print axioms GMR.giant_magnetoresistance_generic
#print axioms GMR.comp_waves
#print axioms GMR.two_layers_agree
#print axioms GMR.fixed_phase_fails
#print axioms GMR.example_three_dimensions
