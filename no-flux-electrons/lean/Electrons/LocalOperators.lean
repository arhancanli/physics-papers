/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.Induction
import Electrons.SlotNorm

/-!
# Local operators, and the size `Bd`

`Loc Z F`: `F` is even and belongs to the points `Z` (written with commutants, so no generators are needed).  `Loc_comm`: disjoint places commute.
`Bd (F, F') c e`: `F = ∑ t_i`, `F' = ∑ t'_i` with `t_i, t'_i` local at `Z_i`, weights `exp |Z_i|`: `c` bounds both sums, `e none` the sum of the
differences, `e (some z)` the part of the sum with `z ∈ Z_i`.  `Bd_ax`: this has the properties used in `Electrons/Induction.lean`.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- `F` is an even operator of the points in `Z`. -/
def Loc (Z : Finset Λ) (F : Mat (Λ ×ₗ A)) : Prop :=
  (∀ G : Mat (Λ ×ₗ A), (∀ x ∈ Z, ∀ α : A, Commute (a (toLex (x, α))) G ∧ Commute (a (toLex (x, α)))ᴴ G) → Commute F G) ∧ Commute F P

theorem Loc.mono {Z Z' : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : Loc Z F) (hZ : Z ⊆ Z') : Loc Z' F := ⟨fun G hG => h.1 G fun x hx => hG x (hZ hx), h.2⟩
theorem Loc.one (Z : Finset Λ) : Loc Z (1 : Mat (Λ ×ₗ A)) := ⟨fun G _ => Commute.one_left G, Commute.one_left _⟩
theorem Loc.mul {Z : Finset Λ} {F F' : Mat (Λ ×ₗ A)} (h : Loc Z F) (h' : Loc Z F') : Loc Z (F * F') :=
  ⟨fun G hG => (h.1 G hG).mul_left (h'.1 G hG), h.2.mul_left h'.2⟩
theorem Loc.neg {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (h : Loc Z F) : Loc Z (-F) := ⟨fun G hG => (h.1 G hG).neg_left, h.2.neg_left⟩
theorem Loc.sub {Z : Finset Λ} {F F' : Mat (Λ ×ₗ A)} (h : Loc Z F) (h' : Loc Z F') : Loc Z (F - F') :=
  ⟨fun G hG => (h.1 G hG).sub_left (h'.1 G hG), h.2.sub_left h'.2⟩
theorem Loc.smul {Z : Finset Λ} {F : Mat (Λ ×ₗ A)} (c : ℂ) (h : Loc Z F) : Loc Z (c • F) := ⟨fun G hG => (h.1 G hG).smul_left c, h.2.smul_left c⟩
theorem Loc.sum {ι : Type} (s : Finset ι) {Z : Finset Λ} {F : ι → Mat (Λ ×ₗ A)} (h : ∀ i, Loc Z (F i)) : Loc Z (∑ i ∈ s, F i) :=
  ⟨fun G hG => Commute.sum_left _ _ _ fun i _ => (h i).1 G hG, Commute.sum_left _ _ _ fun i _ => (h i).2⟩
/-- The inverse of a local operator is local. -/
theorem Loc.inv {Z : Finset Λ} {F R : Mat (Λ ×ₗ A)} (h : Loc Z F) (h1 : R * F = 1) (h2 : F * R = 1) : Loc Z R := by
  have key : ∀ G, Commute F G → Commute R G := fun G hG => by
    show R * G = G * R
    calc R * G = R * (G * (F * R)) := by rw [h2, mul_one]
      _ = R * (F * G) * R := by rw [hG.eq]; simp only [mul_assoc]
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  exact ⟨fun G hG => key G (h.1 G hG), key _ h.2⟩

theorem Loc_comm {Z Z' : Finset Λ} (hZ : Disjoint Z Z') {F G : Mat (Λ ×ₗ A)} (hF : Loc Z F) (hG : Loc Z' G) : Commute F G := by
  have key : ∀ c : Mat (Λ ×ₗ A), P * c = -(c * P) → (∀ x ∈ Z, ∀ α : A, a (toLex (x, α)) * c = -(c * a (toLex (x, α))) ∧ (a (toLex (x, α)))ᴴ * c = -(c * (a (toLex (x, α)))ᴴ)) →
      Commute F c := fun c hc hx => by
    have h1 : Commute F (P * c) := hF.1 _ fun x hxZ α => by
      obtain ⟨h1, h2⟩ := hx x hxZ α
      have p1 := P_a (toLex (x, α) : Λ ×ₗ A)
      have p2 := P_aH (toLex (x, α) : Λ ×ₗ A)
      constructor
      · show a _ * (P * c) = P * c * a _
        calc a (toLex (x, α)) * (P * c) = -(P * a (toLex (x, α))) * c := by rw [p1, neg_neg, mul_assoc]
          _ = -(P * (a (toLex (x, α)) * c)) := by rw [neg_mul, mul_assoc]
          _ = _ := by rw [h1, mul_neg, neg_neg, mul_assoc]
      · show (a _)ᴴ * (P * c) = P * c * (a _)ᴴ
        calc (a (toLex (x, α)))ᴴ * (P * c) = -(P * (a (toLex (x, α)))ᴴ) * c := by rw [p2, neg_neg, mul_assoc]
          _ = -(P * ((a (toLex (x, α)))ᴴ * c)) := by rw [neg_mul, mul_assoc]
          _ = _ := by rw [h2, mul_neg, neg_neg, mul_assoc]
    have h2 := hF.2.mul_right h1
    rwa [← mul_assoc, P_sq, one_mul] at h2
  have hne : ∀ x ∈ Z, ∀ y ∈ Z', ∀ α β : A, (toLex (x, α) : Λ ×ₗ A) ≠ toLex (y, β) := fun x hx y hy α β e =>
    disjoint_left.1 hZ hx ((Prod.mk.inj (toLex.injective e)).1 ▸ hy)
  refine (hG.1 F fun y hy β => ⟨(key _ (P_a _) fun x hx α => ⟨a_a _ _, ?_⟩).symm, (key _ (P_aH _) fun x hx α => ⟨?_, ?_⟩).symm⟩).symm
  · have h := a_aH (toLex (y, β) : Λ ×ₗ A) (toLex (x, α)); rw [ite_eq_right (Ne.symm (hne x hx y hy α β)), zero_sub] at h; rw [h, neg_neg]
  · have h := a_aH (toLex (x, α) : Λ ×ₗ A) (toLex (y, β)); rwa [ite_eq_right (hne x hx y hy α β), zero_sub] at h
  · rw [← conjTranspose_mul, a_a, conjTranspose_neg, conjTranspose_mul]

abbrev ex (Z : Finset Λ) : ℝ := Real.exp (Z.card : ℝ)
theorem ex_one (Z : Finset Λ) : 1 ≤ ex Z := Real.one_le_exp (Nat.cast_nonneg _)
theorem ex_union (Z Z' : Finset Λ) : ex (Z ∪ Z') ≤ ex Z * ex Z' := by
  unfold ex; rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by exact_mod_cast card_union_le Z Z')

/-- The size of a pair of operators, see the header. -/
def Bd (F : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)) (c : ℝ) (e : Option Λ → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Z : ι → Finset Λ) (t t' : ι → Mat (Λ ×ₗ A)) (n : ι → ℝ) (d : Option Λ → ι → ℝ),
    (∀ i, Loc (Z i) (t i) ∧ Loc (Z i) (t' i)) ∧ F = (∑ i, t i, ∑ i, t' i) ∧
    (∀ i, ‖t i‖ * ex (Z i) ≤ n i ∧ ‖t' i‖ * ex (Z i) ≤ n i ∧ ‖t i - t' i‖ * ex (Z i) ≤ d none i) ∧ (∀ i, ∀ z ∈ Z i, n i ≤ d (some z) i) ∧
    (∀ ζ i, 0 ≤ d ζ i) ∧ ∑ i, n i ≤ c ∧ ∀ ζ, ∑ i, d ζ i ≤ e ζ

theorem Bd_mono {F : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)} {c c' : ℝ} {e e' : Option Λ → ℝ} (h : Bd F c e) (hc : c ≤ c') (he : ∀ ζ, e ζ ≤ e' ζ) : Bd F c' e' := by
  obtain ⟨ι, i1, Z, t, t', n, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨ι, i1, Z, t, t', n, d, h1, h2, h3, h4, h5, h6.trans hc, fun ζ => (h7 ζ).trans (he ζ)⟩

theorem Bd_add {F G : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)} {c c' : ℝ} {e e' : Option Λ → ℝ} (h : Bd F c e) (k : Bd G c' e') : Bd (F + G) (c + c') fun ζ => e ζ + e' ζ := by
  obtain ⟨ι, i1, Z, t, t', n, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨ι', i1', Y, s, s', m, b, k1, k2, k3, k4, k5, k6, k7⟩ := k
  refine ⟨ι ⊕ ι', inferInstance, Sum.elim Z Y, Sum.elim t s, Sum.elim t' s', Sum.elim n m, fun ζ => Sum.elim (d ζ) (b ζ), ?_, ?_, ?_, ?_, ?_, ?_, fun ζ => ?_⟩
  · rintro (i | i); exacts [h1 i, k1 i]
  · rw [h2, k2]; simp [Fintype.sum_sum_type]
  · rintro (i | i); exacts [h3 i, k3 i]
  · rintro (i | i); exacts [h4 i, k4 i]
  · rintro ζ (i | i); exacts [h5 ζ i, k5 ζ i]
  · rw [Fintype.sum_sum_type]; exact add_le_add h6 k6
  · rw [Fintype.sum_sum_type]; exact add_le_add (h7 ζ) (k7 ζ)

theorem Bd_neg {F : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)} {c : ℝ} {e : Option Λ → ℝ} (h : Bd F c e) : Bd (-F) c e := by
  obtain ⟨ι, i1, Z, t, t', n, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine ⟨ι, i1, Z, fun i => -t i, fun i => -t' i, n, d, fun i => ⟨(h1 i).1.neg, (h1 i).2.neg⟩, ?_, fun i => ?_, h4, h5, h6, h7⟩
  · rw [h2]; simp
  · rw [norm_neg, norm_neg, neg_sub_neg, norm_sub_rev]; exact h3 i

theorem Bd_mul {F G : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)} {c c' : ℝ} {e e' : Option Λ → ℝ} (h : Bd F c e) (k : Bd G c' e') :
    Bd (F * G) (c * c') fun ζ => c * e' ζ + e ζ * c' := by
  obtain ⟨ι, i1, Z, t, t', n, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  obtain ⟨ι', i1', Y, s, s', m, b, k1, k2, k3, k4, k5, k6, k7⟩ := k
  have n0 : ∀ i, 0 ≤ n i := fun i => le_trans (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (h3 i).1
  have m0 : ∀ i, 0 ≤ m i := fun i => le_trans (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (k3 i).1
  have c0 : 0 ≤ c := (sum_nonneg fun i _ => n0 i).trans h6
  have c0' : 0 ≤ c' := (sum_nonneg fun i _ => m0 i).trans k6
  have key : ∀ (X Y' : Mat (Λ ×ₗ A)) (i : ι) (j : ι') (p q : ℝ), ‖X‖ * ex (Z i) ≤ p → ‖Y'‖ * ex (Y j) ≤ q → ‖X * Y'‖ * ex (Z i ∪ Y j) ≤ p * q := fun X Y' i j p q hp hq => by
    have e1 : 0 < ex (Z i) := Real.exp_pos _
    have e2 : 0 < ex (Y j) := Real.exp_pos _
    calc ‖X * Y'‖ * ex (Z i ∪ Y j) ≤ (‖X‖ * ‖Y'‖) * (ex (Z i) * ex (Y j)) :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) (ex_union _ _) (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖X‖ * ex (Z i)) * (‖Y'‖ * ex (Y j)) := by ring
      _ ≤ _ := mul_le_mul hp hq (mul_nonneg (norm_nonneg _) e2.le) ((mul_nonneg (norm_nonneg _) e1.le).trans hp)
  refine ⟨ι × ι', inferInstance, fun p => Z p.1 ∪ Y p.2, fun p => t p.1 * s p.2, fun p => t' p.1 * s' p.2, fun p => n p.1 * m p.2,
    fun ζ p => n p.1 * b ζ p.2 + d ζ p.1 * m p.2, fun p => ⟨?_, ?_⟩, ?_, fun p => ⟨?_, ?_, ?_⟩, fun p z hz => ?_, fun ζ p => ?_, ?_, fun ζ => ?_⟩
  · exact ((h1 p.1).1.mono subset_union_left).mul ((k1 p.2).1.mono subset_union_right)
  · exact ((h1 p.1).2.mono subset_union_left).mul ((k1 p.2).2.mono subset_union_right)
  · rw [h2, k2]
    show (_, _) = _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    exact Prod.ext (sum_mul_sum _ _ _ _) (sum_mul_sum _ _ _ _)
  · exact key _ _ _ _ _ _ (h3 p.1).1 (k3 p.2).1
  · exact key _ _ _ _ _ _ (h3 p.1).2.1 (k3 p.2).2.1
  · have e1 : t p.1 * s p.2 - t' p.1 * s' p.2 = t p.1 * (s p.2 - s' p.2) + (t p.1 - t' p.1) * s' p.2 := by rw [mul_sub, sub_mul]; abel
    show ‖t p.1 * s p.2 - t' p.1 * s' p.2‖ * _ ≤ _
    rw [e1]
    calc _ ≤ (‖t p.1 * (s p.2 - s' p.2)‖ + ‖(t p.1 - t' p.1) * s' p.2‖) * ex (Z p.1 ∪ Y p.2) := mul_le_mul_of_nonneg_right (norm_add_le _ _) (Real.exp_pos _).le
      _ ≤ _ := by rw [add_mul]; exact add_le_add (key _ _ _ _ _ _ (h3 p.1).1 (k3 p.2).2.2) (key _ _ _ _ _ _ (h3 p.1).2.2 (k3 p.2).2.1)
  · rcases mem_union.1 hz with hz | hz
    · exact (mul_le_mul_of_nonneg_right (h4 p.1 z hz) (m0 _)).trans (le_add_of_nonneg_left (mul_nonneg (n0 _) (k5 _ _)))
    · exact (mul_le_mul_of_nonneg_left (k4 p.2 z hz) (n0 _)).trans (le_add_of_nonneg_right (mul_nonneg (h5 _ _) (m0 _)))
  · exact add_nonneg (mul_nonneg (n0 _) (k5 _ _)) (mul_nonneg (h5 _ _) (m0 _))
  · rw [Fintype.sum_prod_type, ← sum_mul_sum]
    exact mul_le_mul h6 k6 (sum_nonneg fun i _ => m0 i) c0
  · rw [sum_add_distrib, Fintype.sum_prod_type, Fintype.sum_prod_type, ← sum_mul_sum, ← sum_mul_sum]
    exact add_le_add (mul_le_mul h6 (k7 ζ) (sum_nonneg fun i _ => k5 ζ i) c0)
      (mul_le_mul (h7 ζ) k6 (sum_nonneg fun i _ => m0 i) ((sum_nonneg fun i _ => h5 ζ i).trans (h7 ζ)))

theorem Bd_one : Bd (1 : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)) 1 fun _ => 0 := by
  have h1 : ‖(1 : Mat (Λ ×ₗ A))‖ ≤ 1 := norm_le_of_ev zero_le_one fun ψ => by rw [one_mulVec, one_pow, one_mul]
  refine ⟨Unit, inferInstance, fun _ => ∅, fun _ => 1, fun _ => 1, fun _ => 1, fun _ _ => 0, fun _ => ⟨Loc.one _, Loc.one _⟩, ?_, fun _ => ⟨?_, ?_, ?_⟩,
    fun _ z hz => absurd hz (notMem_empty z), fun _ _ => le_refl _, ?_, fun _ => ?_⟩
  · simp only [univ_unique, sum_singleton]; rfl
  · simpa [ex] using h1
  · simpa [ex] using h1
  · simp
  · simp
  · simp

theorem Bd_norm {F : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)} {c : ℝ} {e : Option Λ → ℝ} (h : Bd F c e) : ‖F.1‖ ≤ c ∧ ‖F.2‖ ≤ c := by
  obtain ⟨ι, i1, Z, t, t', n, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have key : ∀ s : ι → Mat (Λ ×ₗ A), (∀ i, ‖s i‖ * ex (Z i) ≤ n i) → ‖∑ i, s i‖ ≤ c := fun s hs =>
    ((norm_sum_le _ _).trans (sum_le_sum fun i _ => (le_mul_of_one_le_right (norm_nonneg _) (ex_one _)).trans (hs i))).trans h6
  rw [h2]; exact ⟨key t fun i => (h3 i).1, key t' fun i => (h3 i).2.1⟩
theorem Bd_loc {F : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)} {c : ℝ} {e : Option Λ → ℝ} (h : Bd F c e) : Loc univ F.1 ∧ Loc univ F.2 := by
  obtain ⟨ι, i1, Z, t, t', n, d, h1, h2, h3, h4, h5, h6, h7⟩ := h
  rw [h2]; exact ⟨Loc.sum _ fun i => (h1 i).1.mono (subset_univ _), Loc.sum _ fun i => (h1 i).2.mono (subset_univ _)⟩

theorem Bd_inv {F : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A)} {c : ℝ} {e : Option Λ → ℝ} (h : Bd F c e) (hc0 : 0 < c) (hc : c ≤ 1 / 4) (he : ∀ ζ, 0 < e ζ) :
    ∃ R, R * (1 + F) = 1 ∧ Bd R 2 fun ζ => 8 * e ζ := by
  obtain ⟨b1, b2⟩ := Bd_norm h
  obtain ⟨l1, l2⟩ := Bd_loc h
  have hinv : ∀ X : Mat (Λ ×ₗ A), ‖X‖ ≤ c → ∃ R, R * (1 + X) = 1 ∧ (1 + X) * R = 1 := fun X hX => by
    have h1 : ‖-X‖ < 1 := by rw [norm_neg]; linarith
    have h2 : (Units.oneSub (-X) h1 : Mat (Λ ×ₗ A)) = 1 + X := by rw [Units.val_oneSub, sub_neg_eq_add]
    exact ⟨↑(Units.oneSub (-X) h1)⁻¹, by rw [← h2]; exact Units.inv_mul _, by rw [← h2]; exact Units.mul_inv _⟩
  obtain ⟨R1, r1, r1'⟩ := hinv F.1 b1
  obtain ⟨R2, r2, r2'⟩ := hinv F.2 b2
  have lo : ∀ X R : Mat (Λ ×ₗ A), Loc univ X → R * (1 + X) = 1 → (1 + X) * R = 1 → Loc univ R := fun X R hX h1 h2 => by
    have h3 : Loc univ (1 + X) := by rw [← sub_neg_eq_add]; exact (Loc.one _).sub hX.neg
    exact h3.inv h1 h2
  set R : Mat (Λ ×ₗ A) × Mat (Λ ×ₗ A) := (R1, R2) with hR
  have hR1 : R * (1 + F) = 1 := Prod.ext r1 r2
  have hR2 : R = 1 + -F * R := by
    have h1 : (1 + F) * R = 1 := Prod.ext r1' r2'
    rw [add_mul, one_mul] at h1
    rw [← h1, neg_mul, add_neg_cancel_right]
  have hn := Bd_neg h
  have step : ∀ r ρ, Bd R r ρ → Bd R (1 + c * r) fun ζ => 0 + (c * ρ ζ + e ζ * r) := fun r ρ hr => by
    have := Bd_add Bd_one (Bd_mul hn hr)
    rwa [← hR2] at this
  set C := (‖R1‖ + ‖R2‖) * ex (univ : Finset Λ) with hC
  have hex : 0 < ex (univ : Finset Λ) := Real.exp_pos _
  have hC0 : 0 ≤ C := mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hex.le
  have start : Bd R C fun _ => C := by
    refine ⟨Unit, inferInstance, fun _ => univ, fun _ => R1, fun _ => R2, fun _ => C, fun _ _ => C, fun _ => ⟨lo _ _ l1 r1 r1', lo _ _ l2 r2 r2'⟩, ?_,
      fun _ => ⟨?_, ?_, ?_⟩, fun _ _ _ => le_refl _, fun _ _ => hC0, ?_, fun _ => ?_⟩
    · simp [hR]
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (norm_nonneg _)) hex.le
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (norm_nonneg _)) hex.le
    · exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) hex.le
    · simp
    · simp
  have it1 : ∀ m : ℕ, ∃ ρ, Bd R (4 / 3 + (1 / 4) ^ m * C) ρ := fun m => by
    induction m with
    | zero => exact ⟨_, Bd_mono start (by rw [pow_zero, one_mul]; linarith) fun _ => le_refl _⟩
    | succ m ih =>
      obtain ⟨ρ, hρ⟩ := ih
      refine ⟨_, Bd_mono (step _ _ hρ) ?_ fun _ => le_refl _⟩
      have h1 : 0 ≤ (1 / 4 : ℝ) ^ m * C := by positivity
      rw [pow_succ]; nlinarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < (2 / 3) / (C + 1) by positivity) (show (1 / 4 : ℝ) < 1 by norm_num)
  obtain ⟨ρ, hρ⟩ := it1 m
  have h2 : Bd R 2 ρ := Bd_mono hρ (by
    rw [lt_div_iff₀ (by positivity)] at hm
    have : (1 / 4 : ℝ) ^ m * C ≤ (1 / 4) ^ m * (C + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith) fun _ => le_refl _
  have it2 : ∀ k : ℕ, Bd R 2 fun ζ => (1 / 4) ^ k * |ρ ζ| + 4 * e ζ := fun k => by
    induction k with
    | zero => exact Bd_mono h2 (le_refl _) fun ζ => by rw [pow_zero, one_mul]; linarith [le_abs_self (ρ ζ), he ζ]
    | succ k ih =>
      refine Bd_mono (step _ _ ih) (by linarith) fun ζ => ?_
      have h1 : 0 ≤ (1 / 4 : ℝ) ^ k * |ρ ζ| := by positivity
      have h3 := he ζ
      rw [pow_succ]; nlinarith
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 4 / (∑ ζ, |ρ ζ| / e ζ + 1) by
    have : 0 ≤ ∑ ζ, |ρ ζ| / e ζ := sum_nonneg fun ζ _ => div_nonneg (abs_nonneg _) (he ζ).le
    positivity) (show (1 / 4 : ℝ) < 1 by norm_num)
  refine ⟨R, hR1, Bd_mono (it2 k) (le_refl _) fun ζ => ?_⟩
  have h3 : |ρ ζ| / e ζ ≤ ∑ ζ, |ρ ζ| / e ζ := single_le_sum (f := fun ζ => |ρ ζ| / e ζ) (fun ζ _ => div_nonneg (abs_nonneg _) (he ζ).le) (mem_univ ζ)
  have h4 : 0 ≤ |ρ ζ| / e ζ := div_nonneg (abs_nonneg _) (he ζ).le
  rw [lt_div_iff₀ (by linarith)] at hk
  have h5 : (1 / 4 : ℝ) ^ k * (|ρ ζ| / e ζ) ≤ 4 := by
    have : (1 / 4 : ℝ) ^ k * (|ρ ζ| / e ζ) ≤ (1 / 4) ^ k * (∑ ζ, |ρ ζ| / e ζ + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have h6 : (1 / 4 : ℝ) ^ k * |ρ ζ| = (1 / 4) ^ k * (|ρ ζ| / e ζ) * e ζ := by rw [mul_assoc, div_mul_cancel₀ _ (he ζ).ne']
  rw [h6]; nlinarith [he ζ]

/-- **The size `Bd` has the properties that the induction in `Electrons/Induction.lean` needs.** -/
theorem Bd_ax : BdAx (Bd (Λ := Λ) (A := A)) := ⟨Bd_add, Bd_mul, Bd_mono, Bd_inv⟩
end EF
