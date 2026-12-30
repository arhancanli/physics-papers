/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoChargedOrder.Local

/-!
# No charged order without order of on-site pairs

`local_operators`: Theorem 2.3 of the paper for every local operator.  `order_finite`: the inequality for the volume averages.
`no_order_general`: if the volume average of `⟨b*_y b_x⟩` tends to zero, then the volume average of `|⟨O_y* O_x⟩|` tends to zero for all bounded
local operators `O_x` that change the number of up or of down electrons.
The norm of an operator is the operator norm on the Hilbert space (`Matrix.Norms.L2Operator`).
-/

open Matrix Finset Filter Topology
open scoped ComplexConjugate Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace NoChargedOrder

variable {Λ : Type} [LinearOrder Λ] [Fintype Λ]

/-! ### Particle numbers -/

/-- `N_σ = ∑_x n_{xσ}`, the number of electrons with spin `σ`. -/
def Nop (s : Spin) : Matrix (Conf Λ) (Conf Λ) ℂ := ∑ x, num x s

theorem fc_fa_diag (x : Λ) : fc x * fa x = diagonal fun S : Finset Λ => if x ∈ S then (1 : ℂ) else 0 := by
  ext S T
  rw [fc_mul, fa_entry]
  by_cases hx : x ∈ S
  · rw [if_pos hx, if_neg (notMem_erase x S), sg_erase hx, if_neg (lt_irrefl x), ← mul_assoc, sg_sq, one_mul, insert_erase hx, dl, one_apply,
      diagonal_apply]
    simp [hx]
  · rw [if_neg hx, diagonal_apply]; simp [hx]

theorem Nop_eq (s : Spin) : (Nop s : Matrix (Conf Λ) (Conf Λ) ℂ) = diagonal fun S => match s with
    | .up => (S.1.card : ℂ)
    | .dn => (S.2.card : ℂ) := by
  have c : ∀ S : Finset Λ, ∑ x, (if x ∈ S then (1 : ℂ) else 0) = S.card := fun S => by simp
  cases s
  · have h1 : ∀ x : Λ, num x .up = diagonal fun S : Conf Λ => if x ∈ S.1 then (1 : ℂ) else 0 := fun x => by
      rw [num, ← dE, dE_up, cE, ← mul_kronecker_mul, one_mul, fc_fa_diag, ← diagonal_one, diagonal_kronecker_diagonal]; simp
    simp only [Nop, h1]
    ext S T
    rw [Matrix.sum_apply, diagonal_apply]
    split_ifs with h2
    · subst h2; simp only [diagonal_apply_eq]; exact c S.1
    · simp [diagonal_apply_ne _ h2]
  · have h1 : ∀ x : Λ, num x .dn = diagonal fun S : Conf Λ => if x ∈ S.2 then (1 : ℂ) else 0 := fun x => by
      rw [num, ← dE, dE_dn, cE, ← mul_kronecker_mul, par_sq, fc_fa_diag, ← diagonal_one, diagonal_kronecker_diagonal]; simp
    simp only [Nop, h1]
    ext S T
    rw [Matrix.sum_apply, diagonal_apply]
    split_ifs with h2
    · subst h2; simp only [diagonal_apply_eq]; exact c S.2
    · simp [diagonal_apply_ne _ h2]

theorem Nop_hop (s : Spin) : (Nop s : Matrix (Conf Λ) (Conf Λ) ℂ) = hop cE dE s 1 := by
  rw [Nop, hop]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single x]
  · simp [num, dE]
  · intro y _ hy; simp [one_apply_ne hy.symm]
  · simp

/-- `O` removes `p` up and `q` down electrons: `[N↑, O] = -p O`, `[N↓, O] = -q O`; `p` and `q` may be negative. -/
def HasType (O : Matrix (Conf Λ) (Conf Λ) ℂ) (p q : ℤ) : Prop :=
  Nop .up * O - O * Nop .up = -(p : ℂ) • O ∧ Nop .dn * O - O * Nop .dn = -(q : ℂ) • O

theorem type_entry {O : Matrix (Conf Λ) (Conf Λ) ℂ} {p q : ℤ} (hO : HasType O p q) (S T : Conf Λ) (h : O S T ≠ 0) :
    (T.1.card : ℤ) = S.1.card + p ∧ (T.2.card : ℤ) = S.2.card + q := by
  obtain ⟨h1, h2⟩ := hO
  rw [Nop_eq] at h1 h2
  have e1 := congrFun (congrFun h1 S) T
  have e2 := congrFun (congrFun h2 S) T
  simp only [Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul] at e1 e2
  have f1 : ((T.1.card : ℂ) - S.1.card - p) * O S T = 0 := by linear_combination -e1
  have f2 : ((T.2.card : ℂ) - S.2.card - q) * O S T = 0 := by linear_combination -e2
  have g1 := (mul_eq_zero.1 f1).resolve_right h
  have g2 := (mul_eq_zero.1 f2).resolve_right h
  constructor
  · have : ((T.1.card : ℤ) : ℂ) = ((S.1.card + p : ℤ) : ℂ) := by push_cast; linear_combination g1
    exact_mod_cast this
  · have : ((T.2.card : ℤ) : ℂ) = ((S.2.card + q : ℤ) : ℂ) := by push_cast; linear_combination g2
    exact_mod_cast this

theorem mm_card (W X S T : Finset Λ) (h : mm W X S T ≠ 0) : (T.card : ℤ) = S.card + X.card - W.card := by
  obtain ⟨e, he, h1⟩ := mm_entry W X S T
  rw [h1] at h
  split_ifs at h with h2
  · obtain ⟨h3, h4, h5⟩ := h2
    have h6 : T.card = (S \ W).card + X.card := by rw [← h5, card_union_of_disjoint h4.symm]
    have h7 := card_sdiff_add_card_eq_card h3
    omega
  · exact absurd rfl h

theorem MM_card (W X S T : Conf Λ) (h : MM W X S T ≠ 0) :
    (T.1.card : ℤ) = S.1.card + X.1.card - W.1.card ∧ (T.2.card : ℤ) = S.2.card + X.2.card - W.2.card := by
  rw [MM_kron, kroneckerMap_apply] at h
  refine ⟨mm_card _ _ _ _ fun h0 => h ?_, mm_card _ _ _ _ (right_ne_zero_of_mul h)⟩
  rw [par, diagonal_pow, mul_diagonal, h0]; simp

/-- The expansion of a local operator that removes `p` up and `q` down electrons contains only products that do the same. -/
theorem local_typed (R : Finset Λ) (O : Matrix (Conf Λ) (Conf Λ) ℂ) (hO : O ∈ LocalAlg R) {p q : ℤ} (hT : HasType O p q) :
    ∃ α : Conf Λ → Conf Λ → ℂ, O = ∑ W ∈ inR R, ∑ X ∈ inR R, α W X • MM W X ∧
      ∀ W X, α W X ≠ 0 → (X.1.card : ℤ) = W.1.card + p ∧ (X.2.card : ℤ) = W.2.card + q := by
  classical
  obtain ⟨α, hα⟩ := local_span R O hO
  refine ⟨fun W X => if (X.1.card : ℤ) = W.1.card + p ∧ (X.2.card : ℤ) = W.2.card + q then α W X else 0, ?_, ?_⟩
  · ext S T
    have e1 := congrFun (congrFun hα S) T
    have ent : ∀ γ : Conf Λ → Conf Λ → ℂ, (∑ W ∈ inR R, ∑ X ∈ inR R, γ W X • MM W X) S T = ∑ W ∈ inR R, ∑ X ∈ inR R, γ W X * MM W X S T := by
      intro γ
      rw [Matrix.sum_apply]
      refine sum_congr rfl fun W _ => ?_
      rw [Matrix.sum_apply]; rfl
    rw [ent]
    by_cases hST : (T.1.card : ℤ) = S.1.card + p ∧ (T.2.card : ℤ) = S.2.card + q
    · rw [e1, ent]
      refine sum_congr rfl fun W _ => sum_congr rfl fun X _ => ?_
      by_cases h0 : MM W X S T = 0
      · rw [h0, mul_zero, mul_zero]
      · have := MM_card W X S T h0
        rw [if_pos (by omega)]
    · have h1 : O S T = 0 := by by_contra h0; exact hST (type_entry hT S T h0)
      rw [h1]
      symm
      refine sum_eq_zero fun W _ => sum_eq_zero fun X _ => ?_
      by_cases h0 : MM W X S T = 0
      · rw [h0, mul_zero]
      · have := MM_card W X S T h0
        rw [if_neg (by omega), zero_mul]
  · intro W X h; by_contra hc; exact h (if_neg hc)

/-! ### Norms -/

section Norm
variable {n : Type} [Fintype n] [DecidableEq n]

theorem form_bound (Z : Matrix n n ℂ) (u w : n → ℂ) : ‖star u ⬝ᵥ (Z *ᵥ w)‖ ≤ ‖Z‖ * ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 w‖ := by
  have h1 : star u ⬝ᵥ (Z *ᵥ w) = inner ℂ (WithLp.toLp 2 u) (WithLp.toLp 2 (Z *ᵥ w)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rw [h1]
  refine (norm_inner_le_norm _ _).trans ?_
  have h2 := l2_opNorm_mulVec Z (WithLp.toLp 2 w)
  calc _ ≤ ‖WithLp.toLp 2 u‖ * (‖Z‖ * ‖WithLp.toLp 2 w‖) := by gcongr; exact h2
    _ = _ := by ring

theorem entry_le (Z : Matrix n n ℂ) (i j : n) : ‖Z i j‖ ≤ ‖Z‖ := by
  have := form_bound Z (Pi.single i 1) (Pi.single j 1)
  simpa [Pi.star_single] using this

end Norm

section
variable {ρ : Matrix (Conf Λ) (Conf Λ) ℂ} (h : PairState ρ)
include h

/-- `|⟨Z⟩| ≤ ‖Z‖`. -/
theorem avg_le_norm (Z : Matrix (Conf Λ) (Conf Λ) ℂ) : ‖avg ρ Z‖ ≤ ‖Z‖ := by
  obtain ⟨E, e⟩ := h.root
  obtain ⟨z1, z2⟩ := trace_rho_real h
  have t : ∀ Y : Matrix (Conf Λ) (Conf Λ) ℂ, trace (ρ * Y) = ∑ j, star (fun i => E i j) ⬝ᵥ (Y *ᵥ fun i => E i j) := by
    intro Y
    rw [e, mul_assoc, trace_mul_comm, trace]
    refine sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_assoc, mul_apply, dotProduct]
    exact sum_congr rfl fun i _ => by rw [conjTranspose_apply]; rfl
  have t1 : (trace (ρ)).re = ∑ j, ‖WithLp.toLp 2 (fun i => E i j)‖ ^ 2 := by
    have := t 1
    rw [mul_one] at this
    rw [this, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [one_mulVec, EuclideanSpace.norm_sq_eq, dotProduct, Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp
  rw [avg, norm_div, z1, Complex.norm_real, Real.norm_of_nonneg z2.le, div_le_iff₀ z2, t, t1, mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  refine (form_bound Z _ _).trans (le_of_eq ?_)
  ring

/-- The constant of `local_operators` for regions of at most `r` sites. -/
def Cst (r : ℕ) : ℝ := (16 ^ r * (1 + 16 ^ r) ^ (2 * r)) ^ 2 * (2 * r : ℕ) ^ (2 * r)

omit [LinearOrder Λ] [Fintype Λ] h in
theorem pow_self_le (K N : ℕ) (hK : K ≤ N) : ((K : ℕ) : ℝ) ^ K ≤ ((N : ℕ) : ℝ) ^ N := by
  rcases Nat.eq_zero_or_pos N with h0 | h0
  · have : K = 0 := by omega
    rw [this, h0]
  · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h0
    calc ((K : ℕ) : ℝ) ^ K ≤ (N : ℝ) ^ K := by gcongr
      _ ≤ _ := pow_le_pow_right₀ h1 hK

/-- Two normal ordered products of the same type in two disjoint regions. -/
theorem MM_bound (r : ℕ) (R₁ R₂ : Finset Λ) (hR : Disjoint R₁ R₂) (r₁ : R₁.card ≤ r) (r₂ : R₂.card ≤ r) (p q : ℤ) (W₁ X₁ W₂ X₂ : Conf Λ)
    (hW₁ : W₁ ∈ inR R₁) (hX₁ : X₁ ∈ inR R₁) (hW₂ : W₂ ∈ inR R₂) (hX₂ : X₂ ∈ inR R₂)
    (t₁ : (X₁.1.card : ℤ) = W₁.1.card + p ∧ (X₁.2.card : ℤ) = W₁.2.card + q)
    (t₂ : (X₂.1.card : ℤ) = W₂.1.card + p ∧ (X₂.2.card : ℤ) = W₂.2.card + q)
    (ε : ℝ) (hε : 0 ≤ ε) (hG : ∀ x ∈ R₁, ∀ y ∈ R₂, G ρ y x ≤ ε) :
    ‖avg ρ ((MM W₂ X₂)ᴴ * MM W₁ X₁)‖ ≤ (2 * r : ℕ) ^ (2 * r) * Real.sqrt ε ^ (p.natAbs + q.natAbs) := by
  have a1 := mem_inR.1 hW₁
  have a2 := mem_inR.1 hX₁
  have a3 := mem_inR.1 hW₂
  have a4 := mem_inR.1 hX₂
  have c : ∀ {Z R : Finset Λ}, Z ⊆ R → R.card ≤ r → Z.card ≤ r := fun hZ hR => (card_le_card hZ).trans hR
  have key := monomials h W₂.1.toList X₂.1.toList W₂.2.toList X₂.2.toList W₁.1.toList X₁.1.toList W₁.2.toList X₁.2.toList
    (nodup_toList _) (nodup_toList _) (nodup_toList _) (nodup_toList _) (nodup_toList _) (nodup_toList _) (nodup_toList _) (nodup_toList _)
    R₁ R₂ hR (fun x hx => by simp only [mem_toList] at hx; rcases hx with hx | hx | hx | hx
                             exacts [a1.1 hx, a2.1 hx, a1.2 hx, a2.2 hx])
    (fun x hx => by simp only [mem_toList] at hx; rcases hx with hx | hx | hx | hx
                    exacts [a3.1 hx, a4.1 hx, a3.2 hx, a4.2 hx])
    (by simp only [length_toList]; omega) (by simp only [length_toList]; omega) ε hε hG
  simp only [length_toList] at key
  have k1 := pow_self_le (W₂.1.card + X₁.1.card) (2 * r) (by have := c a3.1 r₂; have := c a2.1 r₁; omega)
  have k2 := pow_self_le (W₂.2.card + X₁.2.card) (2 * r) (by have := c a3.2 r₂; have := c a2.2 r₁; omega)
  have n1 : X₁.1.card - W₁.1.card + (W₁.1.card - X₁.1.card) = p.natAbs := by omega
  have n2 : X₁.2.card - W₁.2.card + (W₁.2.card - X₁.2.card) = q.natAbs := by omega
  rw [n1, n2] at key
  have fin : ‖avg ρ ((MM W₂ X₂)ᴴ * MM W₁ X₁)‖ ^ 2 ≤ ((2 * r : ℕ) ^ (2 * r) * Real.sqrt ε ^ (p.natAbs + q.natAbs)) ^ 2 := by
    refine key.trans ?_
    calc _ ≤ (((2 * r : ℕ) : ℝ) ^ (2 * r) * ε ^ p.natAbs) * (((2 * r : ℕ) : ℝ) ^ (2 * r) * ε ^ q.natAbs) := by gcongr
      _ = (((2 * r : ℕ) : ℝ) ^ (2 * r)) ^ 2 * ε ^ (p.natAbs + q.natAbs) := by rw [pow_add]; ring
      _ = _ := by rw [mul_pow, ← pow_mul, ← pow_mul (Real.sqrt ε), mul_comm (p.natAbs + q.natAbs) 2, pow_mul (Real.sqrt ε), Real.sq_sqrt hε]
  exact le_of_sq_le_sq fin (by positivity)

/-- **Every local operator that changes the number of up or of down electrons** (Theorem 2.3 of the paper).  Let `O₁, O₂` be operators of two disjoint regions
with at most `r` sites that remove `p` up and `q` down electrons.  If the correlation of on-site pairs between the regions is at most `ε`, then
`|⟨O₂* O₁⟩| ≤ C(r) ‖O₁‖ ‖O₂‖ ε^((|p| + |q|)/2)`. -/
theorem local_operators (r : ℕ) (R₁ R₂ : Finset Λ) (hR : Disjoint R₁ R₂) (r₁ : R₁.card ≤ r) (r₂ : R₂.card ≤ r) (p q : ℤ)
    (O₁ O₂ : Matrix (Conf Λ) (Conf Λ) ℂ) (h₁ : O₁ ∈ LocalAlg R₁) (h₂ : O₂ ∈ LocalAlg R₂) (t₁ : HasType O₁ p q) (t₂ : HasType O₂ p q)
    (ε : ℝ) (hε : 0 ≤ ε) (hG : ∀ x ∈ R₁, ∀ y ∈ R₂, G ρ y x ≤ ε) :
    ‖avg ρ (O₂ᴴ * O₁)‖ ≤ Cst r * ‖O₁‖ * ‖O₂‖ * Real.sqrt ε ^ (p.natAbs + q.natAbs) := by
  obtain ⟨α, hα, tα⟩ := local_typed R₁ O₁ h₁ t₁
  obtain ⟨γ, hγ, tγ⟩ := local_typed R₂ O₂ h₂ t₂
  set B : ℝ := 1 + (16 : ℝ) ^ r with hB
  have hB1 : 1 ≤ B := by have : (0 : ℝ) ≤ 16 ^ r := by positivity
                         linarith
  -- the coefficients
  have co : ∀ (R : Finset Λ) (O : Matrix (Conf Λ) (Conf Λ) ℂ) (δ : Conf Λ → Conf Λ → ℂ), R.card ≤ r → O = ∑ W ∈ inR R, ∑ X ∈ inR R, δ W X • MM W X →
      ∀ W ∈ inR R, ∀ X ∈ inR R, ‖δ W X‖ ≤ B ^ (2 * r) * ‖O‖ := by
    intro R O δ hr hO W hW X hX
    have h1 := coef_bound R δ ‖O‖ (fun S T => by rw [← hO]; exact entry_le O S T) _ W hW X hX rfl
    refine h1.trans ?_
    have h2 := mem_inR.1 hX
    have h3 : X.1.card + X.2.card ≤ 2 * r := by have := card_le_card h2.1; have := card_le_card h2.2; omega
    have h4 : 1 + (16 : ℝ) ^ R.card ≤ B := by rw [hB]; gcongr; norm_num
    gcongr
    calc (1 + (16 : ℝ) ^ R.card) ^ (X.1.card + X.2.card) ≤ B ^ (X.1.card + X.2.card) := by gcongr
      _ ≤ _ := pow_le_pow_right₀ hB1 h3
  have cd : ∀ R : Finset Λ, R.card ≤ r → ((inR R ×ˢ inR R).card : ℝ) ≤ 16 ^ r := by
    intro R hr
    have : (inR R ×ˢ inR R).card = 16 ^ R.card := by
      rw [card_product, inR, card_product, card_powerset, ← pow_add, ← pow_add, show 16 = 2 ^ 4 by norm_num, ← pow_mul]
      congr 1; ring
    rw [this]; push_cast; gcongr; norm_num
  set D : ℝ := (2 * r : ℕ) ^ (2 * r) * Real.sqrt ε ^ (p.natAbs + q.natAbs) with hD
  have hD0 : 0 ≤ D := by positivity
  have ex : avg ρ (O₂ᴴ * O₁) = ∑ s ∈ inR R₂ ×ˢ inR R₂, ∑ t ∈ inR R₁ ×ˢ inR R₁, (star (γ s.1 s.2) * α t.1 t.2)
      * avg ρ ((MM s.1 s.2)ᴴ * MM t.1 t.2) := by
    have e1 : O₁ = ∑ t ∈ inR R₁ ×ˢ inR R₁, α t.1 t.2 • MM t.1 t.2 := by rw [sum_product]; exact hα
    have e2 : O₂ = ∑ t ∈ inR R₂ ×ˢ inR R₂, γ t.1 t.2 • MM t.1 t.2 := by rw [sum_product]; exact hγ
    rw [e1, e2, conjTranspose_sum, sum_mul_sum, avg_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [avg_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [conjTranspose_smul, smul_mul_smul_comm, avg_smul]
  have tm : ∀ s ∈ inR R₂ ×ˢ inR R₂, ∀ t ∈ inR R₁ ×ˢ inR R₁, ‖(star (γ s.1 s.2) * α t.1 t.2) * avg ρ ((MM s.1 s.2)ᴴ * MM t.1 t.2)‖
      ≤ (B ^ (2 * r) * ‖O₂‖) * (B ^ (2 * r) * ‖O₁‖) * D := by
    intro s hs t ht
    obtain ⟨s1, s2⟩ := mem_product.1 hs
    obtain ⟨t1, t2⟩ := mem_product.1 ht
    have b1 := co R₂ O₂ γ r₂ hγ s.1 s1 s.2 s2
    have b2 := co R₁ O₁ α r₁ hα t.1 t1 t.2 t2
    by_cases z1 : γ s.1 s.2 = 0
    · rw [z1]; simp; positivity
    by_cases z2 : α t.1 t.2 = 0
    · rw [z2]; simp; positivity
    have b3 := MM_bound h r R₁ R₂ hR r₁ r₂ p q t.1 t.2 s.1 s.2 t1 t2 s1 s2 (tα _ _ z2) (tγ _ _ z1) ε hε hG
    rw [norm_mul, norm_mul, norm_star]
    gcongr
  rw [ex]
  calc _ ≤ ∑ s ∈ inR R₂ ×ˢ inR R₂, ∑ t ∈ inR R₁ ×ˢ inR R₁, (B ^ (2 * r) * ‖O₂‖) * (B ^ (2 * r) * ‖O₁‖) * D :=
        (norm_sum_le _ _).trans (sum_le_sum fun s hs => (norm_sum_le _ _).trans (sum_le_sum fun t ht => tm s hs t ht))
    _ = ((inR R₂ ×ˢ inR R₂).card : ℝ) * (((inR R₁ ×ˢ inR R₁).card : ℝ) * ((B ^ (2 * r) * ‖O₂‖) * (B ^ (2 * r) * ‖O₁‖) * D)) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ 16 ^ r * (16 ^ r * ((B ^ (2 * r) * ‖O₂‖) * (B ^ (2 * r) * ‖O₁‖) * D)) := by gcongr; exacts [cd R₂ r₂, cd R₁ r₁]
    _ = _ := by rw [hD, Cst, hB]; ring

/-- **The inequality for the volume averages** (Corollary 2.4 of the paper), for a finite system.  `O_x` is an operator of a region `Reg x` with at most `r` sites, with norm at
most one, and removes `p` up and `q` down electrons; no site belongs to more than `r` of the regions.  Then with `V = |Λ|`:
`∑_{x,y} |⟨O_y* O_x⟩| ≤ C(r) r V (∑_{x,y} G(y,x))^(1/2) + r² V` if `|p| + |q| ≥ 1`, and
`∑_{x,y} |⟨O_y* O_x⟩| ≤ C(r) r² ∑_{x,y} G(y,x) + r² V` if `|p| + |q| ≥ 2`. -/
theorem order_finite (r : ℕ) (p q : ℤ) (Reg : Λ → Finset Λ) (hr : ∀ x, (Reg x).card ≤ r) (hr' : ∀ z, (univ.filter fun x => z ∈ Reg x).card ≤ r)
    (O : Λ → Matrix (Conf Λ) (Conf Λ) ℂ) (hO : ∀ x, O x ∈ LocalAlg (Reg x)) (hT : ∀ x, HasType (O x) p q) (hn : ∀ x, ‖O x‖ ≤ 1) :
    (1 ≤ p.natAbs + q.natAbs → ∑ x, ∑ y, ‖avg ρ ((O y)ᴴ * O x)‖
      ≤ Cst r * r * Fintype.card Λ * Real.sqrt (∑ x, ∑ y, G ρ y x) + r ^ 2 * Fintype.card Λ) ∧
    (2 ≤ p.natAbs + q.natAbs → ∑ x, ∑ y, ‖avg ρ ((O y)ᴴ * O x)‖
      ≤ Cst r * r ^ 2 * (∑ x, ∑ y, G ρ y x) + r ^ 2 * Fintype.card Λ) := by
  classical
  have g0 := G_nonneg h
  have hC : 0 ≤ Cst r := by unfold Cst; positivity
  set e : Λ → Λ → ℝ := fun x y => ∑ x' ∈ Reg x, ∑ y' ∈ Reg y, G ρ y' x' with he
  have e0 : ∀ x y, 0 ≤ e x y := fun x y => sum_nonneg fun _ _ => sum_nonneg fun _ _ => g0 _ _
  -- one pair
  have one : ∀ x y, 1 ≤ p.natAbs + q.natAbs → ‖avg ρ ((O y)ᴴ * O x)‖ ≤ Cst r * Real.sqrt (min (e x y) 1) ^ (p.natAbs + q.natAbs)
      + if Disjoint (Reg x) (Reg y) then 0 else 1 := by
    intro x y _
    by_cases hd : Disjoint (Reg x) (Reg y)
    · rw [if_pos hd, add_zero]
      have h1 := local_operators h r (Reg x) (Reg y) hd (hr x) (hr y) p q (O x) (O y) (hO x) (hO y) (hT x) (hT y) (min (e x y) 1)
        (le_min (e0 x y) zero_le_one) (fun x' hx' y' hy' => le_min
          ((single_le_sum (f := fun y' => G ρ y' x') (fun y' _ => g0 y' x') hy').trans
            (single_le_sum (f := fun x' => ∑ y' ∈ Reg y, G ρ y' x') (fun x' _ => sum_nonneg fun y' _ => g0 y' x') hx')) (G_le_one h y' x'))
      refine h1.trans ?_
      have h2 : Cst r * ‖O x‖ * ‖O y‖ ≤ Cst r := by
        calc _ ≤ Cst r * 1 * 1 := by gcongr; exacts [hn x, hn y]
          _ = _ := by ring
      gcongr
    · rw [if_neg hd]
      have h1 := avg_le_norm h ((O y)ᴴ * O x)
      have h2 : ‖(O y)ᴴ * O x‖ ≤ 1 := by
        refine (l2_opNorm_mul _ _).trans ?_
        rw [l2_opNorm_conjTranspose]
        exact mul_le_one₀ (hn y) (norm_nonneg _) (hn x)
      have h3 : 0 ≤ Cst r * Real.sqrt (min (e x y) 1) ^ (p.natAbs + q.natAbs) := by positivity
      linarith
  -- overlapping regions
  have ov : ∑ x, ∑ y, (if Disjoint (Reg x) (Reg y) then (0 : ℝ) else 1) ≤ r ^ 2 * Fintype.card Λ := by
    have h1 : ∀ x, ∑ y, (if Disjoint (Reg x) (Reg y) then (0 : ℝ) else 1) ≤ r ^ 2 := by
      intro x
      have h2 : ∀ y, (if Disjoint (Reg x) (Reg y) then (0 : ℝ) else 1) ≤ ∑ z ∈ Reg x, if z ∈ Reg y then 1 else 0 := by
        intro y
        split_ifs with hd
        · exact sum_nonneg fun z _ => by split_ifs <;> norm_num
        · obtain ⟨z, hz1, hz2⟩ := not_disjoint_iff.1 hd
          have := single_le_sum (f := fun z => if z ∈ Reg y then (1 : ℝ) else 0) (fun z _ => by split_ifs <;> norm_num) hz1
          simpa [hz2] using this
      calc _ ≤ ∑ y, ∑ z ∈ Reg x, (if z ∈ Reg y then (1 : ℝ) else 0) := sum_le_sum fun y _ => h2 y
        _ = ∑ z ∈ Reg x, ((univ.filter fun y => z ∈ Reg y).card : ℝ) := by rw [sum_comm]; exact sum_congr rfl fun z _ => by simp
        _ ≤ ∑ z ∈ Reg x, (r : ℝ) := sum_le_sum fun z _ => by exact_mod_cast hr' z
        _ ≤ _ := by rw [sum_const, nsmul_eq_mul, sq]; gcongr; exact_mod_cast hr x
    calc _ ≤ ∑ _x : Λ, (r : ℝ) ^ 2 := sum_le_sum fun x _ => h1 x
      _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring
  -- the sum of `e`
  have se : ∑ x, ∑ y, e x y ≤ r ^ 2 * ∑ x, ∑ y, G ρ y x := by
    have m : ∀ (F : Λ → ℝ), (∀ z, 0 ≤ F z) → ∑ x, ∑ z ∈ Reg x, F z ≤ r * ∑ z, F z := by
      intro F hF
      have : ∑ x, ∑ z ∈ Reg x, F z = ∑ z, ((univ.filter fun x => z ∈ Reg x).card : ℝ) * F z := by
        calc _ = ∑ x, ∑ z, if z ∈ Reg x then F z else 0 := sum_congr rfl fun x _ => by simp
          _ = _ := by rw [sum_comm]; exact sum_congr rfl fun z _ => by rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [this, mul_sum]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_right (by exact_mod_cast hr' z) (hF z)
    calc ∑ x, ∑ y, e x y = ∑ x, ∑ x' ∈ Reg x, ∑ y, ∑ y' ∈ Reg y, G ρ y' x' := sum_congr rfl fun x _ => by rw [he]; exact sum_comm
      _ ≤ ∑ x, ∑ x' ∈ Reg x, r * ∑ y, G ρ y x' := sum_le_sum fun x _ => sum_le_sum fun x' _ => m _ fun y => g0 y x'
      _ ≤ r * ∑ x, r * ∑ y, G ρ y x := m _ fun x' => mul_nonneg (by positivity) (sum_nonneg fun y _ => g0 y x')
      _ = _ := by rw [← mul_sum]; ring
  have tot : 1 ≤ p.natAbs + q.natAbs → ∀ F : Λ → Λ → ℝ, (∀ x y, Real.sqrt (min (e x y) 1) ^ (p.natAbs + q.natAbs) ≤ F x y) →
      ∑ x, ∑ y, ‖avg ρ ((O y)ᴴ * O x)‖ ≤ Cst r * (∑ x, ∑ y, F x y) + r ^ 2 * Fintype.card Λ := by
    intro h1 F hF
    calc _ ≤ ∑ x, ∑ y, (Cst r * F x y + if Disjoint (Reg x) (Reg y) then 0 else 1) := sum_le_sum fun x _ => sum_le_sum fun y _ =>
          (one x y h1).trans (add_le_add (mul_le_mul_of_nonneg_left (hF x y) hC) le_rfl)
      _ = Cst r * (∑ x, ∑ y, F x y) + ∑ x, ∑ y, (if Disjoint (Reg x) (Reg y) then (0 : ℝ) else 1) := by
          simp only [sum_add_distrib, mul_sum]
      _ ≤ _ := by gcongr
  have s1 : ∀ x y, Real.sqrt (min (e x y) 1) ≤ 1 := fun x y => by rw [Real.sqrt_le_one]; exact min_le_right _ _
  refine ⟨fun h1 => ?_, fun h1 => ?_⟩
  · refine (tot h1 (fun x y => Real.sqrt (e x y)) fun x y => ?_).trans ?_
    · calc _ ≤ Real.sqrt (min (e x y) 1) ^ 1 := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (s1 x y) h1
        _ ≤ _ := by rw [pow_one]; exact Real.sqrt_le_sqrt (min_le_left _ _)
    · have h2 : ∑ x, ∑ y, Real.sqrt (e x y) ≤ r * Fintype.card Λ * Real.sqrt (∑ x, ∑ y, G ρ y x) := by
        have h3 : (∑ x, ∑ y, Real.sqrt (e x y)) ^ 2 ≤ (Fintype.card Λ : ℝ) ^ 2 * ∑ x, ∑ y, e x y := by
          rw [← sum_product' (s := univ) (t := univ) (f := fun x y => Real.sqrt (e x y)), ← sum_product' (s := univ) (t := univ) (f := e)]
          have := sq_sum_le_card_mul_sum_sq (s := (univ : Finset Λ) ×ˢ (univ : Finset Λ)) (f := fun x => Real.sqrt (e x.1 x.2))
          refine this.trans (le_of_eq ?_)
          rw [card_product, card_univ]
          push_cast
          rw [← sq]
          congr 1
          exact sum_congr rfl fun x _ => Real.sq_sqrt (e0 _ _)
        have h4 : (r * Fintype.card Λ * Real.sqrt (∑ x, ∑ y, G ρ y x)) ^ 2 = (Fintype.card Λ : ℝ) ^ 2 * (r ^ 2 * ∑ x, ∑ y, G ρ y x) := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (sum_nonneg fun x _ => sum_nonneg fun y _ => g0 y x)]; ring
        refine le_of_sq_le_sq ?_ (by positivity)
        rw [h4]
        exact h3.trans (mul_le_mul_of_nonneg_left se (by positivity))
      calc _ ≤ Cst r * (r * Fintype.card Λ * Real.sqrt (∑ x, ∑ y, G ρ y x)) + r ^ 2 * Fintype.card Λ := by gcongr
        _ = _ := by ring
  · refine (tot (by omega) e fun x y => ?_).trans ?_
    · calc _ ≤ Real.sqrt (min (e x y) 1) ^ 2 := pow_le_pow_of_le_one (Real.sqrt_nonneg _) (s1 x y) h1
        _ ≤ _ := by rw [Real.sq_sqrt (le_min (e0 x y) zero_le_one)]; exact min_le_left _ _
    · calc _ ≤ Cst r * (r ^ 2 * ∑ x, ∑ y, G ρ y x) + r ^ 2 * Fintype.card Λ := by gcongr
        _ = _ := by ring

end

/-- **No charged order without order of on-site pairs**, for sequences of states with the properties `PairState`.  Let `|Λ_n| → ∞`.  For every site `x` let `O_x` be an
operator of norm at most one on a region with at most `r` sites, such that no site belongs to more than `r` regions, and let all `O_x` remove `p` up and `q` down
electrons, `(p, q) ≠ (0, 0)`.  If `|Λ|⁻² ∑_{x,y} ⟨b*_y b_x⟩ → 0`, then `|Λ|⁻² ∑_{x,y} |⟨O_y* O_x⟩| → 0`.  The file `Main` states this for the states of the
attractive Hubbard model. -/
theorem no_order_general (Λ : ℕ → Type) [∀ n, LinearOrder (Λ n)] [∀ n, Fintype (Λ n)] (ρ : ∀ n, Matrix (Conf (Λ n)) (Conf (Λ n)) ℂ)
    (h : ∀ n, PairState (ρ n)) (hV : Tendsto (fun n => Fintype.card (Λ n)) atTop atTop) (r : ℕ) (p q : ℤ) (hpq : (p, q) ≠ (0, 0))
    (Reg : ∀ n, Λ n → Finset (Λ n)) (hr : ∀ n x, (Reg n x).card ≤ r) (hr' : ∀ n z, (univ.filter fun x => z ∈ Reg n x).card ≤ r)
    (O : ∀ n, Λ n → Matrix (Conf (Λ n)) (Conf (Λ n)) ℂ) (hO : ∀ n x, O n x ∈ LocalAlg (Reg n x)) (hT : ∀ n x, HasType (O n x) p q) (hn : ∀ n x, ‖O n x‖ ≤ 1)
    (hpair : Tendsto (fun n => (∑ x, ∑ y, G (ρ n) y x) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => (∑ x, ∑ y, ‖avg (ρ n) ((O n y)ᴴ * O n x)‖) / (Fintype.card (Λ n) : ℝ) ^ 2) atTop (𝓝 0) := by
  have h1 : 1 ≤ p.natAbs + q.natAbs := by
    by_contra hc
    exact hpq (Prod.ext (by simp; omega) (by simp; omega))
  have hV' : Tendsto (fun n => (Fintype.card (Λ n) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hV
  have l1 : Tendsto (fun n => Cst r * r * Real.sqrt ((∑ x, ∑ y, G (ρ n) y x) / (Fintype.card (Λ n) : ℝ) ^ 2)
      + r ^ 2 * ((Fintype.card (Λ n) : ℝ))⁻¹) atTop (𝓝 0) := by
    have := ((Real.continuous_sqrt.tendsto 0).comp hpair).const_mul (Cst r * r)
    have h2 := this.add ((tendsto_inv_atTop_zero.comp hV').const_mul ((r : ℝ) ^ 2))
    simpa using h2
  refine squeeze_zero' (Eventually.of_forall fun n => by positivity) ?_ l1
  filter_upwards [hV'.eventually_gt_atTop 0] with n hn0
  have h2 := (order_finite (h n) r p q (Reg n) (hr n) (hr' n) (O n) (hO n) (hT n) (hn n)).1 h1
  rw [div_le_iff₀ (by positivity), Real.sqrt_div' _ (by positivity), Real.sqrt_sq hn0.le]
  refine h2.trans (le_of_eq ?_)
  field_simp

end NoChargedOrder
