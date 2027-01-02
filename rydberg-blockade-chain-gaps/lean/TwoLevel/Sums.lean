import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! Sums over a family without its two largest members. -/

namespace TwoLevel

variable {ι : Type*}

/-- The sum of `f` over all labels but `i₀` and `i₁`. -/
noncomputable def rest (i₀ i₁ : ι) (f : ι → ℝ) : ℝ := ∑' i, Set.indicator {i | i ≠ i₀ ∧ i ≠ i₁} f i

/-- `i₀` carries the largest and `i₁` the second largest of the numbers `X i ≥ 0`. -/
structure TopTwo (X : ι → ℝ) (i₀ i₁ : ι) : Prop where
  ne : i₀ ≠ i₁
  nonneg : ∀ i, 0 ≤ X i
  le : X i₁ ≤ X i₀
  others : ∀ i, i ≠ i₀ → i ≠ i₁ → X i ≤ X i₁

variable {i₀ i₁ : ι} {f g X : ι → ℝ}

theorem tsum_split (hf : Summable f) (h : i₀ ≠ i₁) : ∑' i, f i = f i₀ + f i₁ + rest i₀ i₁ f := by
  classical
  have h3 := (hf.indicator {i | i ≠ i₀ ∧ i ≠ i₁}).hasSum
  have h4 := ((hasSum_ite_eq i₀ (f i₀)).add (hasSum_ite_eq i₁ (f i₁))).add h3
  have h5 : (fun i => ((if i = i₀ then f i₀ else 0) + if i = i₁ then f i₁ else 0) +
      Set.indicator {i | i ≠ i₀ ∧ i ≠ i₁} f i) = f := by
    funext i
    by_cases h0 : i = i₀
    · subst h0; simp [Set.indicator, h]
    · by_cases h1 : i = i₁
      · subst h1; simp [Set.indicator, h0]
      · simp [Set.indicator, h0, h1]
  rw [h5] at h4
  exact h4.tsum_eq

theorem rest_mono (hf : Summable f) (hg : Summable g) (h : ∀ i, i ≠ i₀ → i ≠ i₁ → f i ≤ g i) :
    rest i₀ i₁ f ≤ rest i₀ i₁ g := by
  refine Summable.tsum_le_tsum (fun i => ?_) (hf.indicator _) (hg.indicator _)
  by_cases hi : i ∈ {i | i ≠ i₀ ∧ i ≠ i₁}
  · rw [Set.indicator_of_mem hi, Set.indicator_of_mem hi]; exact h i hi.1 hi.2
  · rw [Set.indicator_of_notMem hi, Set.indicator_of_notMem hi]

theorem rest_nonneg (h : ∀ i, i ≠ i₀ → i ≠ i₁ → 0 ≤ f i) : 0 ≤ rest i₀ i₁ f :=
  tsum_nonneg fun i => Set.indicator_nonneg (fun i hi => h i hi.1 hi.2) i

theorem le_rest (hf : Summable f) (h : ∀ i, i ≠ i₀ → i ≠ i₁ → 0 ≤ f i) {i : ι} (h0 : i ≠ i₀) (h1 : i ≠ i₁) :
    f i ≤ rest i₀ i₁ f := by
  have := (hf.indicator {i | i ≠ i₀ ∧ i ≠ i₁}).le_tsum i
    (fun j _ => Set.indicator_nonneg (fun i hi => h i hi.1 hi.2) j)
  rwa [Set.indicator_of_mem (show i ∈ {i | i ≠ i₀ ∧ i ≠ i₁} from ⟨h0, h1⟩)] at this

theorem rest_mul (c : ℝ) : rest i₀ i₁ (fun i => c * f i) = c * rest i₀ i₁ f := by
  unfold rest; rw [← tsum_mul_left]; congr 1; funext i
  simp only [Set.indicator]; split_ifs <;> simp

theorem rest_sub (hf : Summable f) (hg : Summable g) :
    rest i₀ i₁ (fun i => f i - g i) = rest i₀ i₁ f - rest i₀ i₁ g := by
  unfold rest; rw [← Summable.tsum_sub (hf.indicator _) (hg.indicator _)]; congr 1; funext i
  simp only [Set.indicator]; split_ifs <;> simp

theorem rest_nat {f : ℕ → ℝ} (hf : Summable f) : rest 0 1 f = ∑' a, f (a + 2) := by
  have h1 := tsum_split hf (show (0 : ℕ) ≠ 1 by decide)
  have h2 := hf.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h2
  linarith

theorem summable_pow (h0 : ∀ i, 0 ≤ X i) (hX : Summable X) {k : ℕ} (hk : 1 ≤ k) :
    Summable fun i => X i ^ k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine Summable.of_nonneg_of_le (fun i => pow_nonneg (h0 i) _) (fun i => ?_)
    (hX.mul_left ((∑' i, X i) ^ k))
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (hX.le_tsum i fun j _ => h0 j) k) (h0 i)

/-- (F2) The sum of the squares is at most the square of the sum. -/
theorem tsum_sq_le (h0 : ∀ i, 0 ≤ X i) (hX : Summable X) : ∑' i, X i ^ 2 ≤ (∑' i, X i) ^ 2 := by
  rw [sq (∑' i, X i), ← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) (summable_pow h0 hX (by norm_num)) (hX.mul_left _)
  rw [sq]; exact mul_le_mul_of_nonneg_right (hX.le_tsum i fun j _ => h0 j) (h0 i)

theorem tsum_sq_le_mul (h0 : ∀ i, 0 ≤ X i) (hX : Summable X) {M : ℝ} (hM : ∀ i, X i ≤ M) :
    ∑' i, X i ^ 2 ≤ M * ∑' i, X i := by
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun i => ?_) (summable_pow h0 hX (by norm_num)) (hX.mul_left _)
  rw [sq]; exact mul_le_mul_of_nonneg_right (hM i) (h0 i)

theorem rest_pow_le (h0 : ∀ i, 0 ≤ X i) (hX : Summable X) {k : ℕ} (hk : 1 ≤ k) :
    rest i₀ i₁ (fun i => X i ^ k) ≤ rest i₀ i₁ X ^ k := by
  have hp := summable_pow h0 hX hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [pow_succ, ← rest_mul]
  refine rest_mono hp (hX.mul_left _) fun i hi0 hi1 => ?_
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 i) (le_rest hX (fun i _ _ => h0 i) hi0 hi1) k) (h0 i)

theorem TopTwo.pow (h : TopTwo X i₀ i₁) (k : ℕ) : TopTwo (fun i => X i ^ k) i₀ i₁ :=
  ⟨h.ne, fun i => pow_nonneg (h.nonneg i) k, pow_le_pow_left₀ (h.nonneg _) h.le k,
    fun i h0 h1 => pow_le_pow_left₀ (h.nonneg _) (h.others i h0 h1) k⟩

theorem TopTwo.le_top (h : TopTwo X i₀ i₁) (i : ι) : X i ≤ X i₀ := by
  by_cases h0 : i = i₀
  · rw [h0]
  · by_cases h1 : i = i₁
    · rw [h1]; exact h.le
    · exact (h.others i h0 h1).trans h.le

/-- The sum of the squares outside the first two is at most `X i₁` times the sum outside the first two. -/
theorem TopTwo.rest_sq_le (h : TopTwo X i₀ i₁) (hX : Summable X) :
    rest i₀ i₁ (fun i => X i ^ 2) ≤ X i₁ * rest i₀ i₁ X := by
  rw [← rest_mul]
  refine rest_mono (summable_pow h.nonneg hX (by norm_num)) (hX.mul_left _) fun i h0 h1 => ?_
  rw [sq]; exact mul_le_mul_of_nonneg_right (h.others i h0 h1) (h.nonneg i)

/-- Lemma 3 of the paper. -/
theorem lemma_sq (h : TopTwo X i₀ i₁) (hX : Summable X) (h1 : X i₀ ≤ 1) {S₁ S₂ G s : ℝ}
    (hS1 : ∑' i, X i ≤ S₁) (hS2 : S₂ ≤ ∑' i, X i ^ 2) (hG : ∑' i, X i - ∑' i, X i ^ 2 ≤ G)
    (hG4 : G < 1 / 4) (hS : S₁ < 3 - 2 * G) (hs : G ≤ s * (1 - 2 * G)) :
    rest i₀ i₁ X ≤ s ∧ S₂ - s ^ 2 ≤ X i₀ ^ 2 + X i₁ ^ 2 ∧ S₂ - s ^ 2 - 1 ≤ X i₁ ^ 2 := by
  have hX2 := summable_pow h.nonneg hX (k := 2) (by norm_num)
  have e1 := tsum_split hX h.ne
  have e2 := tsum_split hX2 h.ne
  have le1 : ∀ i, X i ≤ 1 := fun i => (h.le_top i).trans h1
  have hx0 := h.nonneg i₀
  have hx1 := h.nonneg i₁
  have h11 := le1 i₁
  have ht0 : 0 ≤ rest i₀ i₁ X := rest_nonneg fun i _ _ => h.nonneg i
  have ht2 : rest i₀ i₁ (fun i => X i ^ 2) ≤ rest i₀ i₁ X ^ 2 := rest_pow_le h.nonneg hX (by norm_num)
  have a0 : 0 ≤ X i₀ * (1 - X i₀) := mul_nonneg hx0 (by linarith)
  have a1 : 0 ≤ X i₁ * (1 - X i₁) := mul_nonneg hx1 (by linarith)
  have main : rest i₀ i₁ X ≤ s := by
    by_cases hc : ∃ i, i ≠ i₀ ∧ i ≠ i₁ ∧ 1 / 2 < X i
    · exfalso
      obtain ⟨i, hi0, hi1, hi⟩ := hc
      have b1 := le_rest hX (fun i _ _ => h.nonneg i) hi0 hi1
      have b2 := le_rest (hX.sub hX2) (i₀ := i₀) (i₁ := i₁)
        (fun i _ _ => by nlinarith [h.nonneg i, le1 i]) hi0 hi1
      rw [rest_sub hX hX2] at b2
      have c1 := h.others i hi0 hi1
      have c0 := h.le
      have c2 := le1 i
      have half : ∀ x : ℝ, 1 / 2 < x → x ≤ 1 → (1 - x) / 2 ≤ x - x ^ 2 := fun x h1 h2 => by
        nlinarith [mul_nonneg (show 0 ≤ x - 1 / 2 by linarith) (show 0 ≤ 1 - x by linarith)]
      have d1 := half _ hi c2
      have d2 := half _ (hi.trans_le c1) h11
      have d3 := half _ ((hi.trans_le c1).trans_le c0) h1
      linarith
    · push Not at hc
      have b1 : rest i₀ i₁ (fun i => X i ^ 2) ≤ 1 / 2 * rest i₀ i₁ X := by
        rw [← rest_mul]
        exact rest_mono hX2 (hX.mul_left _) fun i h0 h1 => by nlinarith [h.nonneg i, hc i h0 h1]
      have b2 : rest i₀ i₁ X ≤ 2 * G := by linarith
      have b3 : rest i₀ i₁ X * (1 - 2 * G) ≤ G := by
        have := mul_nonneg ht0 (show 0 ≤ 2 * G - rest i₀ i₁ X by linarith)
        linarith
      have b4 : 0 < 1 - 2 * G := by linarith
      exact le_of_mul_le_mul_right (b3.trans hs) b4
  have hts : rest i₀ i₁ X ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ ht0 main 2
  have hq0 : X i₀ ^ 2 ≤ 1 := pow_le_one₀ hx0 h1
  exact ⟨main, by linarith, by linarith⟩

theorem exists_max (hpos : ∀ i, 0 < X i) (hX : Summable X) {s : Set ι} (hs : s.Nonempty) :
    ∃ i ∈ s, ∀ j ∈ s, X j ≤ X i := by
  obtain ⟨k, hk⟩ := hs
  have h1 := hX.tendsto_cofinite_zero.eventually (gt_mem_nhds (hpos k))
  rw [Filter.eventually_cofinite] at h1
  obtain ⟨i, hi, hm⟩ := Set.exists_max_image ({j | ¬ X j < X k} ∩ s) X (h1.inter_of_left s) ⟨k, by simp, hk⟩
  refine ⟨i, hi.2, fun j hj => ?_⟩
  by_cases hjk : X j < X k
  · exact hjk.le.trans (hm k ⟨by simp, hk⟩)
  · exact hm j ⟨hjk, hj⟩

theorem exists_topTwo (hpos : ∀ i, 0 < X i) (hX : Summable X) (hne : ∃ i j : ι, i ≠ j) :
    ∃ i₀ i₁, TopTwo X i₀ i₁ := by
  obtain ⟨a, b, hab⟩ := hne
  obtain ⟨i₀, -, h0⟩ := exists_max hpos hX (s := Set.univ) ⟨a, trivial⟩
  have : ({i | i ≠ i₀} : Set ι).Nonempty := by
    by_cases h : a = i₀
    · exact ⟨b, fun h' => hab (h.trans h'.symm)⟩
    · exact ⟨a, h⟩
  obtain ⟨i₁, h1, h2⟩ := exists_max hpos hX this
  exact ⟨i₀, i₁, fun h => h1 h.symm, fun i => (hpos i).le, h0 _ trivial, fun i hi _ => h2 i hi⟩

end TwoLevel
