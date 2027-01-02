import Chain.Model

/-! # Neutral atoms on a ring under Rydberg blockade: two regions of the detuning, every number of atoms

Units: the Rabi frequency is `Ω = 1`, so every energy below is a multiple of `Ω`, and `Δ` stands for `Δ/Ω`.
The ring has `N = n + 1` atoms.  Each atom is down (`false`) or excited (`true`); two neighbours are never both
excited.  The Hamiltonian is `H_N = (1/2) ∑ₓ P σˣₓ P - Δ ∑ₓ nₓ`, a real symmetric matrix on the allowed words:
`ham n Δ 1`, with the entries `-Δ · (number of excited atoms)` on the diagonal and `1/2` between two words
that differ in one atom.  Its eigenvalues are counted with multiplicity, one label for each allowed word. -/

namespace Chain

/-- The eigenvalues of `H_N` for `N = n + 1` atoms, with multiplicity. -/
noncomputable def energy (n : ℕ) (Δ : ℝ) : Word n → ℝ := (ham_symm n Δ 1).eigenvalues

/-- DISORDERED REGION.  For `Δ ≤ -12` and every ring of `N ≥ 4` atoms, `N` even or odd, there is one lowest
state, and all other energies lie at least `|Δ|/10` above it. -/
def OneVacuum : Prop :=
  ∀ Δ : ℝ, Δ ≤ -12 → ∀ n : ℕ, 4 ≤ n + 1 →
    ∃ i₀ : Word n, ∀ i, i ≠ i₀ → energy n Δ i₀ + |Δ| / 10 ≤ energy n Δ i

/-- ORDERED REGION.  For `Δ ≥ 400` and every ring of `N ≥ 4` atoms, `N` even, there are two lowest states.
Their distance is at most `(3Δ/512) exp(-N/20)`, and every other energy lies at least `3Δ/160` above both. -/
def TwoVacua : Prop :=
  ∀ Δ : ℝ, 400 ≤ Δ → ∀ n : ℕ, 4 ≤ n + 1 → Even (n + 1) →
    ∃ i₀ i₁ : Word n, i₀ ≠ i₁ ∧ energy n Δ i₀ ≤ energy n Δ i₁ ∧
      energy n Δ i₁ ≤ energy n Δ i₀ + 3 * Δ / 512 * Real.exp (-((n + 1 : ℕ) : ℝ) / 20) ∧
      ∀ i, i ≠ i₀ → i ≠ i₁ → energy n Δ i₁ + 3 * Δ / 160 ≤ energy n Δ i

end Chain
