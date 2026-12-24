/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Measurement.Destroyed

/-!
# The energy that the measurement destroys: the sum over the lattice

`H = K₀ + lam ∑_b (1 - P_b) T_b (1 - P_b) + lam² ∑_{b,b'} V_{bb'} + lam³ ∑_i t_i` with local terms of bounded norm, `V_{bb'} = 0` if the bonds do not meet, `V_{bb'}` without a part
between the kernels for `b ≠ b'`, and `P_b V_{bb} P_b` = the magnet of the pairs `+ c₀ P_b`.
**`rate_all`**: if broken blocks are rare, `⟨1 - P_x⟩ ≤ r²`, the rate is at most `(lam² J₀ (α + 7/2)/4 + 96 N lam r² + 4608 N' lam² r + 2 C lam³) ∑ γ_x`.
-/

open Matrix Finset
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

noncomputable section

namespace EM
open EF (ev ev_add ev_sub ev_smul ev_sum ev_one_nonneg ev_sq_nonneg rsm)
open XYT (Bond Site tip)

section count
variable {L : ℕ} [NeZero L]
/-- Every block is an end of six bonds. -/
theorem sum_ends (l : Site 3 L → ℝ) : ∑ b : Bond 3 L, (l b.1 + l (tip b)) = 6 * ∑ x, l x := by
  have h1 : ∑ b : Bond 3 L, l b.1 = 3 * ∑ x, l x := by
    rw [Fintype.sum_prod_type]; simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]; norm_num
  have h2 : ∑ b : Bond 3 L, l (tip b) = 3 * ∑ x, l x := by
    rw [Fintype.sum_prod_type, sum_comm]
    have h : ∀ μ : Fin 3, ∑ x : Site 3 L, l (tip (x, μ)) = ∑ x, l x := fun μ => Equiv.sum_comp (Equiv.addRight (Pi.single μ (1 : ZMod L) : Site 3 L)) l
    rw [sum_congr rfl fun μ _ => h μ, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  rw [sum_add_distrib, h1, h2]; ring
/-- How often two bonds meet. -/
def meet (b b' : Bond 3 L) : ℝ := (if b'.1 = b.1 then 1 else 0) + (if tip b' = b.1 then 1 else 0) + ((if b'.1 = tip b then 1 else 0) + (if tip b' = tip b then 1 else 0))
theorem meet_nonneg (b b' : Bond 3 L) : 0 ≤ meet b b' := by unfold meet; split_ifs <;> norm_num
theorem meet_one (b b' : Bond 3 L) : meet b b' ≠ 0 → 1 ≤ meet b b' := by unfold meet; split_ifs <;> norm_num
theorem meet_symm (b b' : Bond 3 L) : meet b b' = meet b' b := by unfold meet; simp only [eq_comm]; ring
theorem meet_sum (b : Bond 3 L) : ∑ b', meet b b' = 12 := by
  have h : ∀ x : Site 3 L, ∑ b' : Bond 3 L, ((if b'.1 = x then (1 : ℝ) else 0) + (if tip b' = x then 1 else 0)) = 6 := fun x => by
    rw [sum_ends fun z => if z = x then (1 : ℝ) else 0, sum_ite_eq', if_pos (mem_univ _)]; norm_num
  unfold meet; rw [sum_add_distrib, h, h]; norm_num
theorem meet_ends (l : Site 3 L → ℝ) : ∑ b, ∑ b', meet b b' * ((l b.1 + l (tip b)) + (l b'.1 + l (tip b'))) = 144 * ∑ x, l x := by
  have h1 : ∑ b, ∑ b' : Bond 3 L, meet b b' * (l b.1 + l (tip b)) = 72 * ∑ x, l x := by
    simp only [← sum_mul, meet_sum]; rw [← mul_sum, sum_ends]; ring
  have h2 : ∑ b, ∑ b' : Bond 3 L, meet b b' * (l b'.1 + l (tip b')) = 72 * ∑ x, l x := by
    rw [sum_comm, ← h1]; exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by rw [meet_symm]
  simp only [mul_add (meet _ _) (l _ + l _), sum_add_distrib, h1, h2]; ring
end count

variable {n U : Type} [Fintype n] [DecidableEq n] [Nonempty n] [Fintype U] {L : ℕ} [NeZero L] {a t : U → Site 3 L → ℂ} {S P : Site 3 L → Matrix n n ℂ}

/-- The projection onto both ends in the kernel. -/
def PP2 (P : Site 3 L → Matrix n n ℂ) (b : Bond 3 L) : Matrix n n ℂ := P b.1 * P (tip b)

theorem rate_all (hS : Spin S P) (h3 : 3 ≤ L) (hb : Bi a t) (hb' : ∀ x, ∑ m, t m x * a m x = 1 / 2) (hΓ : ∀ b : Bond 3 L, Gam a b.1 (tip b) = 0 ∧ Gam a (tip b) b.1 = 0)
    {τ : ℝ} (hτ : 0 ≤ τ) {ψ : n → ℂ} (h1 : (ev ψ 1).re = 1) {r : ℝ} (hr : 0 < r) (hq : ∀ x, (ev ψ (1 - P x)).re ≤ r ^ 2)
    {H K₀ : Matrix n n ℂ} {T : Bond 3 L → Matrix n n ℂ} {V : Bond 3 L → Bond 3 L → Matrix n n ℂ} {ι : Type} [Fintype ι] {Z : ι → Finset (Site 3 L)} {R : ι → Matrix n n ℂ}
    {lam N N' C J₀ α c₀ : ℝ} (l0 : 0 ≤ lam) (hN : 0 ≤ N) (hN' : 0 ≤ N') (hJ : 0 ≤ J₀) (hα : 0 ≤ α) (hα' : α ≤ 1 / 2) (A : Bond 3 L → ℝ)
    (hH : H = K₀ + (lam : ℂ) • ∑ b, (1 - PP2 P b) * T b * (1 - PP2 P b) + ((lam ^ 2 : ℝ) : ℂ) • ∑ b, ∑ b', V b b' + ((lam ^ 3 : ℝ) : ℂ) • ∑ i, R i)
    (hK : ∀ x, Commute K₀ (S x) ∧ Commute K₀ (S x)ᴴ) (hT : ∀ b, Lc S {b.1, tip b} (T b)) (nT : ∀ b, ‖T b‖ ≤ N)
    (hV : ∀ b b', Lc S ({b.1, tip b} ∪ {b'.1, tip b'}) (V b b')) (nV : ∀ b b', ‖V b b'‖ ≤ N') (hV0 : ∀ b b', meet b b' = 0 → V b b' = 0)
    (hVo : ∀ b b', b ≠ b' → ∃ z, P z * V b b' * P z = 0)
    (hVd : ∀ b, PP2 P b * V b b * PP2 P b = ((-(J₀ / 2) : ℝ) : ℂ) • (Complex.exp (Complex.I * A b) • ((S b.1)ᴴ * S (tip b)) + conj (Complex.exp (Complex.I * A b)) • ((S (tip b))ᴴ * S b.1))
      + ((J₀ * α : ℝ) : ℂ) • (s3 S b.1 * s3 S (tip b)) + (c₀ : ℂ) • PP2 P b)
    (hR : ∀ i, Lc S (Z i) (R i)) (nR : ∀ x, ∑ i, (if x ∈ Z i then (Z i).card * ‖R i‖ else 0) ≤ C) :
    (ev ψ (fl (Gen a S) τ (Gen a S H))).re ≤ (lam ^ 2 * (J₀ * (α + 7 / 2) / 4) + 96 * N * lam * r ^ 2 + 4608 * N' * lam ^ 2 * r + 2 * C * lam ^ 3) * ∑ x, (Gam a x x).re := by
  haveI : Fact (1 < L) := ⟨by omega⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Site 3 L → ℝ, ∀ x, γ x = (Gam a x x).re := ⟨_, fun _ => rfl⟩
  have γ0 : ∀ x, 0 ≤ γ x := fun x => by rw [hγ]; exact Gam_nonneg a x
  have hne : ∀ b : Bond 3 L, b.1 ≠ tip b := fun b h => by
    unfold tip at h
    rw [left_eq_add] at h
    have := congrFun h b.2
    rw [Pi.single_eq_same] at this; exact one_ne_zero this
  -- operators that commute with all spins do not change
  have gen0 : ∀ {X : Matrix n n ℂ}, (∀ x, Commute X (S x)) → (∀ x, Commute X (S x)ᴴ) → Gen a S X = 0 := fun {X} h h' => by
    have := Gen_mulL a h h' 1; rwa [mul_one, Gen_one, mul_zero] at this
  have flc : ∀ {X : Matrix n n ℂ}, (∀ x, Commute X (S x)) → (∀ x, Commute X (S x)ᴴ) → fl (Gen a S) τ X = X := fun {X} h h' => by
    have := fl_mulL (a := a) τ h h' 1; rwa [mul_one, fl_one, mul_one] at this
  have Pc : ∀ x y, Commute (P x) (P y) := fun x y => by
    rw [← hS.anti y]; exact ((hS.PS x y).mul_right (hS.PSH x y)).add_right ((hS.PSH x y).mul_right (hS.PS x y))
  -- the projections `Q_b = 1 - P_b`
  have PPc : ∀ b x, Commute (PP2 P b) (S x) := fun b x => (hS.PS _ x).mul_left (hS.PS _ x)
  have PPc' : ∀ b x, Commute (PP2 P b) (S x)ᴴ := fun b x => (hS.PSH _ x).mul_left (hS.PSH _ x)
  have PPH : ∀ b, (PP2 P b)ᴴ = PP2 P b := fun b => by unfold PP2; rw [conjTranspose_mul, hS.PH, hS.PH, (Pc _ _).eq]
  have PPP : ∀ b, PP2 P b * PP2 P b = PP2 P b := fun b => by unfold PP2; rw [(Pc _ _).symm.mul_mul_mul_comm, hS.PP, hS.PP]
  have QbH : ∀ b, (1 - PP2 P b)ᴴ = 1 - PP2 P b := fun b => by rw [conjTranspose_sub, conjTranspose_one, PPH]
  have QbQ : ∀ b, (1 - PP2 P b) * (1 - PP2 P b) = 1 - PP2 P b := fun b => by rw [mul_sub, mul_one, sub_mul, one_mul, PPP, sub_self, sub_zero]
  have Qc : ∀ b x, Commute (1 - PP2 P b) (S x) := fun b x => (Commute.one_left _).sub_left (PPc b x)
  have Qc' : ∀ b x, Commute (1 - PP2 P b) (S x)ᴴ := fun b x => (Commute.one_left _).sub_left (PPc' b x)
  have qb : ∀ b, (ev ψ (fl (Gen a S) τ (1 - PP2 P b))).re ≤ (2 * r) ^ 2 := fun b => by
    rw [flc (Qc b) (Qc' b)]
    have e : (1 : Matrix n n ℂ) - PP2 P b = (1 - P b.1) + ((1 - P (tip b)) - (1 - P b.1) * (1 - P (tip b))) := by unfold PP2; noncomm_ring
    have e2 : (1 - P b.1) * (1 - P (tip b)) = ((1 - P b.1) * (1 - P (tip b)))ᴴ * ((1 - P b.1) * (1 - P (tip b))) := by
      have c : Commute (1 - P b.1) (1 - P (tip b)) := (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (Pc _ _))
      rw [conjTranspose_mul, hS.QH, hS.QH, ← c.eq, c.symm.mul_mul_mul_comm, hS.QQ, hS.QQ]
    have h2 := ev_sq_nonneg ψ ((1 - P b.1) * (1 - P (tip b)))
    rw [← e2] at h2
    rw [e, ev_add, ev_sub ψ (1 - P (tip b)) _, Complex.add_re, Complex.sub_re]
    have i1 := hq b.1
    have i2 := hq (tip b)
    have i3 : (2 * r) ^ 2 = 4 * r ^ 2 := by ring
    have i4 := sq_nonneg r
    rw [i3]; linarith
  have qx : ∀ x, (ev ψ (fl (Gen a S) τ (1 - P x))).re ≤ r ^ 2 := fun x => by rw [hS.fl_Q]; exact hq x
  have gz2 : ∀ b : Bond 3 L, gz a {b.1, tip b} = γ b.1 + γ (tip b) := fun b => by unfold gz; rw [sum_pair (hne b), hγ, hγ]
  have cd2 : ∀ b : Bond 3 L, (({b.1, tip b} : Finset (Site 3 L)).card : ℝ) ≤ 2 := fun b => by exact_mod_cast card_le_two
  -- first order: two rare factors
  have t1 : ∀ b, (ev ψ (fl (Gen a S) τ (Gen a S ((1 - PP2 P b) * T b * (1 - PP2 P b))))).re ≤ (γ b.1 + γ (tip b)) * (16 * N * r ^ 2) := fun b => by
    refine (rate_two hb hb' hτ h1 hS (QbH b) (QbQ b) (Qc b) (Qc' b) (qb b) (hT b)).trans ?_
    rw [gz2]
    have g0 : 0 ≤ γ b.1 + γ (tip b) := add_nonneg (γ0 _) (γ0 _)
    calc _ ≤ 2 * 2 * (γ b.1 + γ (tip b)) * N * (2 * r) ^ 2 := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (cd2 b) (by norm_num)) g0) (nT b) (norm_nonneg _) (by positivity)) (by positivity)
      _ = _ := by ring
  -- second order: one rare factor, or the magnet
  have t2o : ∀ b b', ∀ {Q : Matrix n n ℂ}, Qᴴ = Q → Q * Q = Q → (∀ x, Commute Q (S x)) → (∀ x, Commute Q (S x)ᴴ) → (ev ψ (fl (Gen a S) τ Q)).re ≤ (2 * r) ^ 2 →
      (ev ψ (fl (Gen a S) τ (Gen a S (V b b')))).re ≤ (ev ψ (fl (Gen a S) τ (Gen a S ((1 - Q) * V b b' * (1 - Q))))).re
        + meet b b' * ((γ b.1 + γ (tip b)) + (γ b'.1 + γ (tip b'))) * (32 * N' * r) := fun b b' {Q} q1 q2 q3 q4 q5 => by
    by_cases hm : meet b b' = 0
    · rw [hV0 b b' hm, hm]; simp
    have m1 : 1 ≤ meet b b' := meet_one b b' hm
    have g0 : 0 ≤ (γ b.1 + γ (tip b)) + (γ b'.1 + γ (tip b')) := add_nonneg (add_nonneg (γ0 _) (γ0 _)) (add_nonneg (γ0 _) (γ0 _))
    refine (rate_off hb hb' hτ h1 hS q1 q2 q3 q4 (show 0 < 2 * r by linarith) q5 (hV b b')).trans (add_le_add (le_refl _) ?_)
    have g4 : gz a ({b.1, tip b} ∪ {b'.1, tip b'}) ≤ (γ b.1 + γ (tip b)) + (γ b'.1 + γ (tip b')) := by
      rw [← gz2, ← gz2]; unfold gz
      rw [← sum_union_inter]; exact le_add_of_nonneg_right (sum_nonneg fun x _ => Gam_nonneg a x)
    have c4 : ((({b.1, tip b} : Finset (Site 3 L)) ∪ {b'.1, tip b'}).card : ℝ) ≤ 4 := by
      have h := (card_union_le ({b.1, tip b} : Finset (Site 3 L)) {b'.1, tip b'}).trans (add_le_add card_le_two card_le_two)
      exact_mod_cast h
    calc _ ≤ 2 * (2 * 4 * ((γ b.1 + γ (tip b)) + (γ b'.1 + γ (tip b'))) * N' * (2 * r)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left c4 (by norm_num)) g4 (gz_nonneg a _) (by norm_num)) (nV b b') (norm_nonneg _)
            (by positivity)) (by linarith)) (by norm_num)
      _ = 1 * ((γ b.1 + γ (tip b)) + (γ b'.1 + γ (tip b'))) * (32 * N' * r) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 g0) (by positivity)
  have t2 : ∀ b b', (ev ψ (fl (Gen a S) τ (Gen a S (V b b')))).re ≤ (if b = b' then (ev ψ (fl (Gen a S) τ ((((γ b.1 + γ (tip b)) * (J₀ / 4) : ℝ) : ℂ) • bd S α (Complex.exp (Complex.I * A b)) b.1 (tip b)))).re else 0)
        + meet b b' * ((γ b.1 + γ (tip b)) + (γ b'.1 + γ (tip b'))) * (32 * N' * r) := fun b b' => by
    by_cases h : b = b'
    · subst h
      rw [if_pos rfl]
      refine (t2o b b (QbH b) (QbQ b) (Qc b) (Qc' b) (qb b)).trans (add_le_add (le_of_eq ?_) (le_refl _))
      rw [sub_sub_cancel, hVd, map_add, Gen_mag hS (hne b) (hΓ b).1 (hΓ b).2, Gen_smul, gen0 (PPc b) (PPc' b), smul_zero, add_zero, hγ, hγ]
    · rw [if_neg h]
      obtain ⟨z, hz⟩ := hVo b b' h
      refine (t2o b b' (hS.QH z) (hS.QQ z) (hS.QS z) (hS.QSH z) ((qx z).trans (by nlinarith [sq_nonneg r]))).trans (add_le_add (le_of_eq ?_) (le_refl _))
      rw [sub_sub_cancel, hz, map_zero, map_zero]; simp [ev]
  -- the remainder
  have t3 : ∑ i, (ev ψ (fl (Gen a S) τ (Gen a S (R i)))).re ≤ 2 * C * ∑ x, γ x := by
    calc _ ≤ ∑ i, 2 * (∑ x, γ x * (if x ∈ Z i then (Z i).card * ‖R i‖ else 0)) := sum_le_sum fun i _ => by
          refine (rate_loc hb hb' hτ h1 hS (hR i)).trans (le_of_eq ?_)
          have e : gz a (Z i) = ∑ x, if x ∈ Z i then γ x else 0 := by unfold gz; rw [sum_ite_mem, univ_inter]; exact sum_congr rfl fun x _ => (hγ x).symm
          rw [e, mul_assoc 2, mul_assoc 2, mul_sum, sum_mul]; congr 1
          exact sum_congr rfl fun x _ => by split_ifs <;> ring
      _ = 2 * ∑ x, γ x * ∑ i, (if x ∈ Z i then (Z i).card * ‖R i‖ else 0) := by
          rw [← mul_sum, sum_comm]; congr 1; exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
      _ ≤ 2 * ∑ x, γ x * C := mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (nR x) (γ0 x)) (by norm_num)
      _ = _ := by rw [← sum_mul]; ring
  -- the magnet
  have t4 : ∑ b, (ev ψ (fl (Gen a S) τ ((((γ b.1 + γ (tip b)) * (J₀ / 4) : ℝ) : ℂ) • bd S α (Complex.exp (Complex.I * A b)) b.1 (tip b)))).re ≤ J₀ * (α + 7 / 2) / 4 * ∑ x, γ x := by
    have h2 := Gen_pos (S := S) hb hb' hτ (X := (((α + 7 / 2) * ∑ x, γ x : ℝ) : ℂ) • (1 : Matrix n n ℂ) - ∑ b : Bond 3 L, ((γ b.1 + γ (tip b) : ℝ) : ℂ) • bd S α (Complex.exp (Complex.I * A b)) b.1 (tip b)) (fun φ => by
      have h5 := star_torus hS h3 A hα hα' φ γ γ0
      rw [ev_sub, ev_smul, ev_sum, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, sub_nonneg]
      simp only [ev_smul, Complex.re_ofReal_mul]; exact h5) ψ
    rw [map_sub, fl_smul, fl_one, map_sum, ev_sub, ev_smul, ev_sum, Complex.sub_re, Complex.re_ofReal_mul, Complex.re_sum, h1, mul_one, sub_nonneg] at h2
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ J₀ / 4 by positivity)
    rw [mul_sum] at h3
    refine le_trans (le_of_eq (sum_congr rfl fun b _ => ?_)) (h3.trans (le_of_eq (by ring)))
    rw [fl_smul, fl_smul, ev_smul, ev_smul, Complex.re_ofReal_mul, Complex.re_ofReal_mul]; ring
  -- the sum
  have s1 := sum_le_sum fun b (_ : b ∈ univ) => t1 b
  rw [← sum_mul, sum_ends] at s1
  have s2 := sum_le_sum fun b (_ : b ∈ univ) => sum_le_sum fun b' (_ : b' ∈ univ) => t2 b b'
  simp only [sum_add_distrib, ← sum_mul, meet_ends, sum_ite_eq, mem_univ, if_true] at s2
  have e : (ev ψ (fl (Gen a S) τ (Gen a S H))).re = lam * ∑ b, (ev ψ (fl (Gen a S) τ (Gen a S ((1 - PP2 P b) * T b * (1 - PP2 P b))))).re
      + lam ^ 2 * ∑ b, ∑ b', (ev ψ (fl (Gen a S) τ (Gen a S (V b b')))).re + lam ^ 3 * ∑ i, (ev ψ (fl (Gen a S) τ (Gen a S (R i)))).re := by
    rw [hH]
    simp only [map_add, Gen_smul, fl_smul, map_sum, ev_add, ev_smul, ev_sum, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, gen0 (fun x => (hK x).1) (fun x => (hK x).2), map_zero]
    simp [ev]
  have s3 := mul_le_mul_of_nonneg_left s1 l0
  have s4 := mul_le_mul_of_nonneg_left (s2.trans (add_le_add t4 (le_refl _))) (sq_nonneg lam)
  have s5 := mul_le_mul_of_nonneg_left t3 (pow_nonneg l0 3)
  rw [e]
  simp only [← hγ]
  refine (add_le_add (add_le_add s3 s4) s5).trans (le_of_eq ?_)
  ring
end EM

#print axioms EM.rate_all
