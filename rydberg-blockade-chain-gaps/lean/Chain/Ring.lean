import Chain.Tight
import Chain.Spec
import TwoLevel.Main

/-! Lemma 1 of the paper: the ring of atoms with blockade, `H_N = ½ ∑ P σˣ P - Δ ∑ n_x`, is a `RingSystem`. -/

namespace Chain

open Matrix Finset Filter Topology TwoLevel

/-- The partition function of the ring of `N` atoms, from the eigenvalues of `H_N`. -/
noncomputable def Zring (Δ b : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i)

theorem ker_exists_top (m : ℕ) (c h t : ℝ) : ∃ p₀, ∀ p, |(ker_symm m c h t).eigenvalues p| ≤ (ker_symm m c h t).eigenvalues p₀ := by
  refine exists_top _ fun k => ?_
  rw [← trace_pow_eq, trace_pow_cycle]
  exact sum_nonneg fun s _ => prod_nonneg fun i _ => ker_nonneg _ _

/-- Lemma 1: one sequence `κ` whose power sums are the partition functions of all rings of `N ≥ 2` atoms. -/
theorem exists_kappa (Δ : ℝ) {b : ℝ} (hb : 0 < b) : ∃ κ : ℕ → ℝ, 0 < κ 0 ∧ (∀ a, |κ (a + 1)| ≤ |κ a|) ∧
    (Summable fun a => κ a ^ 2) ∧ ∀ N, 2 ≤ N → HasSum (fun a => κ a ^ N) (Zring Δ b N) := by
  have hl : ∀ m : ℕ, ∃ l : ℕ → ℝ, 0 ≤ l 0 ∧ (∀ a, |l (a + 1)| ≤ |l a|) ∧ ∀ φ : ℝ → ℝ, φ 0 = 0 →
      HasSum (fun a => φ (l a)) (∑ i, φ ((ker_symm m (b * Δ) (b / 2) (1 / ((m : ℝ) + 1))).eigenvalues i)) := fun m => by
    obtain ⟨p₀, hp⟩ := ker_exists_top m (b * Δ) (b / 2) (1 / ((m : ℝ) + 1))
    exact exists_sorted _ p₀ hp
  choose l l0 ls lφ using hl
  have h2 : (0 : ℝ) ≤ b / 2 := by positivity
  refine exists_limit l0 ls (fun m => (lφ m (fun x => x ^ 2) (by norm_num)).summable) (fun N hN => ?_) (fun η hη => ?_) ?_
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    refine (trace_ker_tendsto n Δ hb).congr fun m => ?_
    rw [(lφ m (fun x => x ^ (n + 1)) (zero_pow (Nat.succ_ne_zero n))).tsum_eq]
    exact trace_pow_eq (ker_symm m _ _ _) (n + 1)
  · obtain ⟨ε, ε0, hε⟩ := ker_tight (b * Δ) h2 hη
    refine ⟨ε, ε0, hε.mono fun m hm => ?_⟩
    have h := (lφ m (fun x => if |x| ≤ ε then x ^ 2 else 0) (by simp)).tsum_eq
    refine (le_of_eq h).trans ?_
    convert hm using 1
  · exact sum_pos (fun i _ => Real.exp_pos _) univ_nonempty

/-- Labels of the states of the ring of `N` atoms: the allowed words. -/
def States : ℕ → Type
  | 0 => Empty
  | n + 1 => Word n

/-- The eigenvalues of `H_N`, with multiplicity. -/
noncomputable def levels (Δ : ℝ) : (N : ℕ) → States N → ℝ
  | 0 => fun x => x.elim
  | n + 1 => (ham_symm n Δ 1).eigenvalues

/-- The ring of atoms with blockade satisfies the hypotheses `RingSystem` of the rule. -/
noncomputable def rydberg (Δ : ℝ) : RingSystem where
  κ b a := if hb : 0 < b then (exists_kappa Δ hb).choose a else 0
  Λ := States
  E := levels Δ
  top_pos b hb := by rw [dif_pos hb]; exact (exists_kappa Δ hb).choose_spec.1
  ordered b hb a := by rw [dif_pos hb, dif_pos hb]; exact (exists_kappa Δ hb).choose_spec.2.1 a
  summable_sq b hb := by simp only [dif_pos hb]; exact (exists_kappa Δ hb).choose_spec.2.2.1
  summable_exp b hb N hN := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    exact (hasSum_fintype fun i : Word n => Real.exp (-b * (ham_symm n Δ 1).eigenvalues i)).summable
  trace b hb N hN := by
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ N by omega)
    simp only [dif_pos hb]
    rw [((exists_kappa Δ hb).choose_spec.2.2.2 (n + 1) hN).tsum_eq]
    have h : ∑' i : Word n, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) =
        ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) := tsum_fintype _
    exact h

/-- The partition function in the trace conditions is `Tr exp(-b H_N)`. -/
theorem rydberg_Z (Δ b : ℝ) (n : ℕ) : (rydberg Δ).Z b (n + 1) = trace (NormedSpace.exp ((-b) • ham n Δ 1)) := by
  rw [trace_exp_eq (ham_symm n Δ 1)]
  have h : ∑' i : Word n, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) =
      ∑ i, Real.exp (-b * (ham_symm n Δ 1).eigenvalues i) := tsum_fintype _
  exact h

/-- Two low levels for the ring of atoms: traces of `exp(-bH)` on the rings of `L - 2`, `L`, `L + 1` atoms inside
the box `4.2e-3` give, for every even `N ≥ 2L`, two eigenvalues of `H_N` at a distance `≤ exp(-N/(160L))/(8b)`, and
all others at least `1/(40b)` above both. -/
theorem rydberg_two_levels (Δ : ℝ) {L : ℕ} {b u d e₁ e₂ v η W π : ℝ} (he : Even L) (hL : 4 ≤ L) (hb : 0 < b)
    (hd : 0 ≤ d) (h1 : u ≤ 21 / 5000) (h2 : d ≤ 21 / 5000) (h3 : e₁ ≤ 21 / 5000) (h4 : e₂ ≤ 21 / 5000)
    (h5 : v ≤ 21 / 5000) (T : TwoTraces (rydberg Δ) L b u d e₁ e₂ v η W π) :
    ∀ N, Even N → 2 * L ≤ N →
      TwoLevels (rydberg Δ) N (1 / 40 / b) (Real.exp (-(1 / 40 * N / (4 * L))) / (8 * b)) :=
  mainStatement.2.2.1 (rydberg Δ) L b u d e₁ e₂ v η W π he hL hb hd h1 h2 h3 h4 h5 T

/-- One lowest level for the ring of atoms, `N` even or odd. -/
theorem rydberg_one_level (Δ : ℝ) {L : ℕ} {b p q η : ℝ} (he : Even L) (hL : 4 ≤ L) (hb : 0 < b)
    (hp : p ≤ 1 / 10) (hq : q ≤ 1 / 10) (T : OneTraces (rydberg Δ) L b p q η) :
    ∀ N, 2 * L ≤ N → OneLevel (rydberg Δ) N (3 / 5 / b) :=
  mainStatement.2.1 (rydberg Δ) L b p q η he hL hb hp hq T

end Chain
