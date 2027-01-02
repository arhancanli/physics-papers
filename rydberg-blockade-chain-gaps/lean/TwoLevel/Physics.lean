import TwoLevel.Main

/-! The same in the words of a physicist: the levels `E₀ ≤ E₁ ≤ E₂` of each ring and the limit of long rings. -/

namespace TwoLevel

open Filter Topology

variable (S : RingSystem)

/-- `e₀ ≤ e₁` are the two lowest energies of the ring of `N` sites, counted with multiplicity. -/
def LowestTwo (N : ℕ) (e₀ e₁ : ℝ) : Prop :=
  ∃ i₀ i₁ : S.Λ N, i₀ ≠ i₁ ∧ S.E N i₀ = e₀ ∧ S.E N i₁ = e₁ ∧ e₀ ≤ e₁ ∧ ∀ i, i ≠ i₀ → i ≠ i₁ → e₁ ≤ S.E N i

/-- `e₀ ≤ e₁ ≤ e₂` are the three lowest energies of the ring of `N` sites, counted with multiplicity. -/
def LowestThree (N : ℕ) (e₀ e₁ e₂ : ℝ) : Prop :=
  ∃ i₀ i₁ i₂ : S.Λ N, i₀ ≠ i₁ ∧ i₀ ≠ i₂ ∧ i₁ ≠ i₂ ∧ S.E N i₀ = e₀ ∧ S.E N i₁ = e₁ ∧ S.E N i₂ = e₂ ∧
    e₀ ≤ e₁ ∧ e₁ ≤ e₂ ∧ ∀ i, i ≠ i₀ → i ≠ i₁ → i ≠ i₂ → e₂ ≤ S.E N i

variable {S} {N : ℕ} {g δ e₀ e₁ e₂ : ℝ}

theorem OneLevel.lowest (h : OneLevel S N g) (hg : 0 ≤ g) (h2 : LowestTwo S N e₀ e₁) : g ≤ e₁ - e₀ := by
  obtain ⟨j, hj⟩ := h
  obtain ⟨i₀, i₁, hne, h0, h1, h01, hr⟩ := h2
  by_cases c1 : i₁ = j
  · have := hj i₀ (fun h => hne (h.trans c1.symm))
    rw [← c1] at this; linarith
  · have a := hj i₁ c1
    by_cases c0 : i₀ = j
    · rw [← c0] at a; linarith
    · have := hr j (fun h => c0 h.symm) (fun h => c1 h.symm); linarith

theorem TwoLevels.lowest (h : TwoLevels S N g δ) (hg : 0 ≤ g) (h3 : LowestThree S N e₀ e₁ e₂) :
    e₁ - e₀ ≤ δ ∧ g ≤ e₂ - e₁ := by
  obtain ⟨j₀, j₁, hj, hj01, hδ, hB⟩ := h
  obtain ⟨i₀, i₁, i₂, n01, n02, n12, h0, h1, h2, h01, h12, hr⟩ := h3
  have hA : ∀ k, S.E N j₀ ≤ S.E N k := fun k => by
    by_cases c0 : k = j₀
    · rw [c0]
    · by_cases c1 : k = j₁
      · rw [c1]; exact hj01
      · have := hB k c0 c1; linarith
  have hD : ∀ k, k ≠ i₀ → e₁ ≤ S.E N k := fun k k0 => by
    by_cases c1 : k = i₁
    · rw [c1, h1]
    · by_cases c2 : k = i₂
      · rw [c2, h2]; exact h12
      · exact h12.trans (hr k k0 c1 c2)
  have a0 : S.E N j₀ ≤ e₀ := by rw [← h0]; exact hA i₀
  have a1 : e₁ ≤ S.E N j₁ := by
    by_cases c : j₁ = i₀
    · exact (hD j₀ fun h => hj (h.trans c.symm)).trans hj01
    · exact hD j₁ c
  have a2 : S.E N j₁ + g ≤ e₂ := by
    by_cases c2 : i₂ = j₀ ∨ i₂ = j₁
    · by_cases c1 : i₁ = j₀ ∨ i₁ = j₁
      · have c0 : i₀ ≠ j₀ ∧ i₀ ≠ j₁ := by
          rcases c2 with c2 | c2 <;> rcases c1 with c1 | c1
          · exact absurd (c1.trans c2.symm) n12
          · exact ⟨fun h => n02 (h.trans c2.symm), fun h => n01 (h.trans c1.symm)⟩
          · exact ⟨fun h => n01 (h.trans c1.symm), fun h => n02 (h.trans c2.symm)⟩
          · exact absurd (c1.trans c2.symm) n12
        have := hB i₀ c0.1 c0.2; linarith
      · push Not at c1
        have := hB i₁ c1.1 c1.2; linarith
    · push Not at c2
      have := hB i₂ c2.1 c2.2; linarith
  exact ⟨by linarith, by linarith⟩

/-- Two vacua.  Let traces on the rings of `L - 2`, `L`, `L + 1` sites give five numbers in a box for which the
rule holds.  Then on every even ring `N ≥ 2L` the splitting is at most `exp(-gN/(4L))/(8b)` and the third level
lies at least `g/b` above the second; for `N → ∞` the splitting tends to `0`, and every limit of `E₂ - E₀` is at
least `g/b`. -/
theorem two_vacua {m g : ℝ} (hg : 0 < g) (rule : TwoTraceRule m g) {L : ℕ} {b u d ε₁ ε₂ v η W π : ℝ}
    (he : Even L) (hL : 4 ≤ L) (hb : 0 < b) (hd : 0 ≤ d) (h1 : u ≤ m) (h2 : d ≤ m) (h3 : ε₁ ≤ m) (h4 : ε₂ ≤ m)
    (h5 : v ≤ m) (T : TwoTraces S L b u d ε₁ ε₂ v η W π) (E₀ E₁ E₂ : ℕ → ℝ)
    (hE : ∀ N, Even N → 2 * L ≤ N → LowestThree S N (E₀ N) (E₁ N) (E₂ N)) :
    (∀ N, Even N → 2 * L ≤ N → 0 ≤ E₁ N - E₀ N ∧
      E₁ N - E₀ N ≤ Real.exp (-(g * N / (4 * L))) / (8 * b) ∧ g / b ≤ E₂ N - E₁ N) ∧
    Tendsto (fun n : ℕ => E₁ (2 * n) - E₀ (2 * n)) atTop (𝓝 0) ∧
    ∀ l, Tendsto (fun n : ℕ => E₂ (2 * n) - E₀ (2 * n)) atTop (𝓝 l) → g / b ≤ l := by
  have hgb : 0 ≤ g / b := by positivity
  have main : ∀ N, Even N → 2 * L ≤ N → 0 ≤ E₁ N - E₀ N ∧
      E₁ N - E₀ N ≤ Real.exp (-(g * N / (4 * L))) / (8 * b) ∧ g / b ≤ E₂ N - E₁ N := fun N hN hN1 => by
    have h := (rule S L b u d ε₁ ε₂ v η W π he hL hb hd h1 h2 h3 h4 h5 T N hN hN1).lowest hgb (hE N hN hN1)
    obtain ⟨_, _, _, _, _, _, _, _, _, h01, _⟩ := hE N hN hN1
    exact ⟨by linarith, h.1, h.2⟩
  have hL0 : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have ev : ∀ᶠ n : ℕ in atTop, 2 * L ≤ 2 * n := by
    filter_upwards [eventually_ge_atTop L] with n hn; omega
  refine ⟨main, ?_, fun l hl => ?_⟩
  · have hc : 0 < g * 2 / (4 * L) := by positivity
    have t1 : Tendsto (fun n : ℕ => g * 2 / (4 * L) * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop hc
    have t2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp t1).div_const (8 * b)
    rw [zero_div] at t2
    refine squeeze_zero' ?_ ?_ t2
    · filter_upwards [ev] with n hn; exact (main _ (even_two_mul n) hn).1
    · filter_upwards [ev] with n hn
      refine (main _ (even_two_mul n) hn).2.1.trans (le_of_eq ?_)
      simp only [Function.comp]; congr 3; push_cast; ring
  · refine ge_of_tendsto hl ?_
    filter_upwards [ev] with n hn
    have := main _ (even_two_mul n) hn; linarith

/-- One vacuum: the gap `E₁ - E₀` is at least `3/(5b)` on every ring `N ≥ 2L`, even or odd, and so is every
limit of it for `N → ∞`. -/
theorem one_vacuum {L : ℕ} {b p q η : ℝ} (he : Even L) (hL : 4 ≤ L) (hb : 0 < b) (hp : p ≤ 1 / 10) (hq : q ≤ 1 / 10)
    (T : OneTraces S L b p q η) (E₀ E₁ : ℕ → ℝ) (hE : ∀ N, 2 * L ≤ N → LowestTwo S N (E₀ N) (E₁ N)) :
    (∀ N, 2 * L ≤ N → 3 / 5 / b ≤ E₁ N - E₀ N) ∧
      ∀ l, Tendsto (fun N => E₁ N - E₀ N) atTop (𝓝 l) → 3 / 5 / b ≤ l := by
  have main : ∀ N, 2 * L ≤ N → 3 / 5 / b ≤ E₁ N - E₀ N := fun N hN =>
    (mainStatement.2.1 S L b p q η he hL hb hp hq T N hN).lowest (by positivity) (hE N hN)
  exact ⟨main, fun l hl => ge_of_tendsto hl ((eventually_ge_atTop (2 * L)).mono main)⟩

end TwoLevel
