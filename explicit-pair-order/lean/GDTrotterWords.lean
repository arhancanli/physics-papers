import GDTrotterSys

/-!
# Continuous time, part 6: the words `X_B X_{B'}` and `|w|²` of the slicing converge
-/

open Filter Topology MeasureTheory Finset

noncomputable section

namespace GD

theorem tendsto_times {β : ℝ} (hβ : 0 < β) {n : ℕ} {t : Fin n → ℝ} (ht : ∀ j, t j ∈ Set.Ioc 0 β) :
    Tendsto (fun N : ℕ => fun j => β - ((cell β N (t j) : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) atTop (𝓝 t) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  have := (tendsto_cell hβ (ht j)).const_sub β
  rwa [show β - (β - t j) = t j by ring] at this

/-- A kernel that is continuous at almost every point of the square is continuous at `(t a, t b)` for almost every `t`. -/
theorem ae_continuousAt_pair {β : ℝ} {g : ℝ → ℝ → ℝ}
    (hg : ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) p)
    {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    ∀ᵐ t ∂(volume.restrict (cube β n)), ContinuousAt (fun t : Fin n → ℝ => g (t a) (t b)) t := by
  have ms : MeasurableSet ((Set.Ioc 0 β ×ˢ Set.Ioc 0 β : Set (ℝ × ℝ))ᶜ
      ∪ {p : ℝ × ℝ | ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) p}) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).compl.union (measurableSet_of_continuousAt _)
  have h := ae_pair hab ms (hg.mono fun p hp => by
    by_cases h : p ∈ (Set.Ioc 0 β ×ˢ Set.Ioc 0 β : Set (ℝ × ℝ))
    · exact Or.inr (hp h)
    · exact Or.inl h)
  filter_upwards [ae_restrict_of_ae h, ae_restrict_mem (measurableSet_cube n)] with t h1 h2
  have h3 : ContinuousAt (fun p : ℝ × ℝ => g p.1 p.2) (t a, t b) := by
    rcases h1 with h1 | h1
    · exact absurd ⟨h2 a (Set.mem_univ a), h2 b (Set.mem_univ b)⟩ h1
    · exact h1
  exact ContinuousAt.comp (f := fun t : Fin n → ℝ => (t a, t b)) (g := fun p : ℝ × ℝ => g p.1 p.2) h3 (by fun_prop)

namespace Sys

section Words
open scoped Matrix.Norms.Operator

variable {Bl Bd A I : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype I] [LinearOrder I] (S : Sys Bl Bd A I) (k : I → Bil A) {β : ℝ} (hβ : 0 < β) {w : I → I → ℝ → ℝ → ℝ}

/-- The weights of the four letters. -/
def W4 (w : I → I → ℝ → ℝ → ℝ) (i : Fin 4 → I) (t : Fin 4 → ℝ) : ℝ :=
  S.g (i 0) * S.g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (S.g (i 2) * S.g (i 3) * w (i 2) (i 3) (t 2) (t 3))

theorem XX_sliced (N : ℕ) (B B' : Bl) :
    (S.sliced k hβ N).XX (wN β w N) B B' = S.eps B * S.eps B' * ∑ i : Fin 4 → I, ∑ m : Fin 4 → Fin (N + 1),
      (β / ((N : ℝ) + 1)) ^ 4 * (S.W4 w i (fun j => β - ((m j : ℕ) : ℝ) * (β / ((N : ℝ) + 1)))
        * disc Matrix.trace (fun i δ => op (S.stepP k i δ)) N (β / ((N : ℝ) + 1)) (fun j => toLex (m j, i j))
          (S.lt4 B B' i)) := by
  unfold Sys.XX
  refine (sum_four _).trans ?_
  rw [mul_sum]; refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
  have hJ : (fun x => op ((S.sliced k hβ N).wd B (toLex (m 0, i 0)) (toLex (m 1, i 1)) x
      * (S.sliced k hβ N).wd B' (toLex (m 2, i 2)) (toLex (m 3, i 3)) x))
      = ins (fun j => toLex (m j, i j)) (S.lt4 B B' i) := by
    funext x
    unfold ins Sys.wd
    rw [map_mul]
    congr 1
    · split_ifs
      · rfl
      · rfl
      · exact map_one _
    · split_ifs
      · rfl
      · rfl
      · exact map_one _
  rw [Tr_sliced, hJ]
  have hg : ∀ j, (S.sliced k hβ N).g (toLex (m j, i j)) = β / ((N : ℝ) + 1) * S.g (i j) := fun j => rfl
  have he : ∀ B, (S.sliced k hβ N).eps B = S.eps B := fun B => rfl
  have hwN : ∀ a b, wN β w N (toLex (m a, i a)) (toLex (m b, i b))
      = w (i a) (i b) (β - ((m a : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) (β - ((m b : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) := fun a b => rfl
  unfold disc Sys.cf W4
  by_cases h1 : toLex (m 0, i 0) < toLex (m 1, i 1) <;> by_cases h2 : toLex (m 2, i 2) < toLex (m 3, i 3)
  · simp only [h1, h2, if_true, and_self, hg, he, hwN]; ring
  · simp only [h1, h2, if_false, and_false, mul_zero, zero_mul]
  · simp only [h1, h2, if_false, false_and, mul_zero, zero_mul]
  · simp only [h1, h2, if_false, false_and, mul_zero, zero_mul]

variable (hw : ∀ i j t t', w i j t t' = - w j i t' t) {c : ℝ} (hc : ∀ i j t t', |w i j t t'| ≤ c)
  (hwc : ∀ i j, ∀ᵐ p : ℝ × ℝ, p ∈ Set.Ioc 0 β ×ˢ Set.Ioc 0 β → ContinuousAt (fun p : ℝ × ℝ => w i j p.1 p.2) p)

include hw hc hwc in
/-- **`𝒯[X_B X_{B'}]` of the slicing converges to the integral over the four times.** -/
theorem XX_limit {κ : Bil A} (hk : ∑ i, k i = κ) (B B' : Bl) :
    Tendsto (fun N => (S.sliced k hβ N).XX (wN β w N) B B') atTop (𝓝 (S.XXc κ β w B B')) := by
  have hWb : ∀ i t, |S.W4 w i t| ≤ S.g (i 0) * S.g (i 1) * c * (S.g (i 2) * S.g (i 3) * c) := by
    intro i t
    have h1 : ∀ a b : Fin 4, |S.g (i a) * S.g (i b) * w (i a) (i b) (t a) (t b)| ≤ S.g (i a) * S.g (i b) * c := fun a b => by
      have h0 := mul_nonneg (S.g_nonneg (i a)) (S.g_nonneg (i b))
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (hc _ _ _ _) h0
    unfold W4
    rw [abs_mul]
    exact mul_le_mul (h1 0 1) (h1 2 3) (abs_nonneg _) ((abs_nonneg _).trans (h1 0 1))
  have hWc : ∀ i, ∀ᵐ t ∂(volume.restrict (cube β 4)), ContinuousAt (S.W4 w i) t := by
    intro i
    filter_upwards [ae_continuousAt_pair (hwc (i 0) (i 1)) (show (0 : Fin 4) ≠ 1 by decide),
      ae_continuousAt_pair (hwc (i 2) (i 3)) (show (2 : Fin 4) ≠ 3 by decide)] with t h1 h2
    exact (continuousAt_const.mul h1).mul (continuousAt_const.mul h2)
  have L := fun i => four_letters (S.curve_step k) hβ (trL (Finset (Bl ×ₗ A))) i (S.lt4 B B' i) (hWb i) (hWc i)
  rw [S.sum_vel k hk] at L
  have hs01 : ∀ (i : Fin 4 → I) (t : Fin 4 → ℝ), S.W4 w (i ∘ Equiv.swap 0 1) (t ∘ Equiv.swap 0 1) = - S.W4 w i t := by
    intro i t
    show S.g (i 1) * S.g (i 0) * w (i 1) (i 0) (t 1) (t 0) * (S.g (i 2) * S.g (i 3) * w (i 2) (i 3) (t 2) (t 3)) = _
    rw [hw (i 1) (i 0)]; unfold W4; ring
  have hs23 : ∀ (i : Fin 4 → I) (t : Fin 4 → ℝ), S.W4 w (i ∘ Equiv.swap 2 3) (t ∘ Equiv.swap 2 3) = - S.W4 w i t := by
    intro i t
    show S.g (i 0) * S.g (i 1) * w (i 0) (i 1) (t 0) (t 1) * (S.g (i 3) * S.g (i 2) * w (i 3) (i 2) (t 3) (t 2)) = _
    rw [hw (i 3) (i 2)]; unfold W4; ring
  have sym := symmetrize (β := β) (fun i t => S.W4 w i t * TO Matrix.trace (op (S.Ham κ)) β t (S.lt4 B B' i))
    (fun i t => by
      have h := TO_perm Matrix.trace (op (S.Ham κ)) β t (S.lt4 B B' i) (Equiv.swap 0 1)
      rw [Equiv.Perm.sign_swap (by decide)] at h
      simp only [hs01, lt4_swap01, h]
      push_cast; ring)
    (fun i t => by
      have h := TO_perm Matrix.trace (op (S.Ham κ)) β t (S.lt4 B B' i) (Equiv.swap 2 3)
      rw [Equiv.Perm.sign_swap (by decide)] at h
      simp only [hs23, lt4_swap23, h]
      push_cast; ring)
    (fun i => (L i).2)
  have lim := (tendsto_finset_sum univ fun i (_ : i ∈ univ) => (L i).1).const_mul (S.eps B * S.eps B')
  have e : S.XXc κ β w B B' = S.eps B * S.eps B' * ((1 / 4 : ℝ) * ∑ i, ∫ t in cube β 4,
      S.W4 w i t * TO Matrix.trace (op (S.Ham κ)) β t (S.lt4 B B' i)) := rfl
  rw [e, ← sym]
  exact lim.congr fun N => (S.XX_sliced k hβ N B B').symm

include hc hwc in
/-- **`|w|²` of the slicing converges to the integral.** -/
theorem wn_limit : Tendsto (fun N => (S.sliced k hβ N).wn (wN β w N)) atTop (𝓝 (S.wnc β w)) := by
  have L : ∀ i j, Tendsto (fun N : ℕ => ∑ m : Fin 2 → Fin (N + 1), (β / ((N : ℝ) + 1)) ^ 2
      * w i j (β - ((m 0 : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) (β - ((m 1 : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) ^ 2) atTop
      (𝓝 (∫ t in cube β 2, w i j (t 0) (t 1) ^ 2)) := by
    intro i j
    refine riemann hβ (fun N m => w i j (β - ((m 0 : ℕ) : ℝ) * (β / ((N : ℝ) + 1)))
      (β - ((m 1 : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) ^ 2) _ (c ^ 2)
      (Eventually.of_forall fun N m => by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hc _ _ _ _) 2) ?_
    filter_upwards [ae_continuousAt_pair (hwc i j) (show (0 : Fin 2) ≠ 1 by decide),
      ae_restrict_mem (measurableSet_cube 2)] with t h1 h2
    exact (h1.tendsto.comp (tendsto_times hβ fun j => h2 j (Set.mem_univ j))).pow 2
  have lim := tendsto_finset_sum univ fun i (_ : i ∈ univ) => tendsto_finset_sum univ fun j (_ : j ∈ univ) =>
    (L i j).const_mul (S.g i * S.g j)
  refine lim.congr fun N => ?_
  unfold Sys.wn
  refine ((sum_two _).trans ?_).symm
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
  show β / ((N : ℝ) + 1) * S.g i * (β / ((N : ℝ) + 1) * S.g j) * w i j (β - ((m 0 : ℕ) : ℝ) * (β / ((N : ℝ) + 1)))
    (β - ((m 1 : ℕ) : ℝ) * (β / ((N : ℝ) + 1))) ^ 2 = _
  ring

end Words

end Sys

end GD
