import Heat.Torus
import Heat.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The infrared bound in discrete time

`vw` is the weight of a vertex: a sum over good and broken, a product over the two groups. `NN κ` is the sum over all words with the kernels `κ b` on the bonds,
`TT g κ` the same for one group at a fixed choice `g` of the good vertices. `disc`: the inequality of second order for any number of time steps, written
with the one-group functional; it is exact, and no limit has been taken.
-/

open Finset Matrix
open scoped Kronecker

namespace Heat

variable {d L : ℕ} [NeZero L] {s : Type} [Fintype s] [DecidableEq s] {n : ℕ} (T₁ T₂ : Bool → Matrix s s ℂ) (w : Bool → ℝ)

/-- Pairs of words. -/
abbrev Wt (n : ℕ) := Wd (Let n) × Wd (Let n)

/-- The real trace of a vertex in one group. -/
noncomputable def rv (a : Bool) (σ : Dir d → Wd (Let n)) : ℝ := (vert (T₁ a) (T₂ a) (cnt σ)).re
/-- The weight of a vertex. -/
noncomputable def vw (ω : Dir d → Wt n) : ℝ := ∑ a, w a * (rv T₁ T₂ a (fun c => (ω c).1) * rv T₁ T₂ a (fun c => (ω c).2))
/-- The sum over words with two groups. -/
noncomputable def NN (κ : Bond d L → Matrix (Wt n) (Wt n) ℝ) : ℝ :=
  ∑ ω : Site d L → Dir d → Wt n, (∏ x, vw T₁ T₂ w (ω x)) * ∏ b : Bond d L, κ b (ω b.1 (b.2, true)) (ω (head b) (b.2, false))
/-- The sum over words with one group. -/
noncomputable def TT (g : Site d L → Bool) (κ : Bond d L → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) : ℝ :=
  ∑ σ : Site d L → Dir d → Wd (Let n), (∏ x, rv T₁ T₂ (g x) (σ x)) * ∏ b : Bond d L, κ b (σ b.1 (b.2, true)) (σ (head b) (b.2, false))

/-- Two words instead of a pair. -/
def unpair (X : Type) : (Site d L → Dir d → X) × (Site d L → Dir d → X) ≃ (Site d L → Dir d → X × X) where
  toFun σ x c := (σ.1 x c, σ.2 x c)
  invFun ω := (fun x c => (ω x c).1, fun x c => (ω x c).2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two groups are independent at fixed `(g, c)`. -/
theorem NN_split (A B : Bond d L → SignType → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) :
    NN T₁ T₂ w (fun b => ∑ a : SignType, signProb a • (A b a ⊗ₖ B b a))
      = ∑ g : Site d L → Bool, ∑ c : Bond d L → SignType, ((∏ x, w (g x)) * ∏ b, signProb (c b)) *
        (TT T₁ T₂ g (fun b => A b (c b)) * TT T₁ T₂ g (fun b => B b (c b))) := by
  unfold NN TT
  letI i1 : Fintype (Site d L → Dir d → Wd (Let n)) := inferInstance
  letI i2 : Fintype ((Site d L → Dir d → Wd (Let n)) × (Site d L → Dir d → Wd (Let n))) := @instFintypeProd _ _ i1 i1
  rw [← (unpair (Wd (Let n))).sum_comp]
  have e : ∀ σ : (Site d L → Dir d → Wd (Let n)) × (Site d L → Dir d → Wd (Let n)),
      (∏ x, vw T₁ T₂ w (unpair _ σ x)) * ∏ b : Bond d L, (∑ a : SignType, signProb a • (A b a ⊗ₖ B b a)) (unpair _ σ b.1 (b.2, true)) (unpair _ σ (head b) (b.2, false))
      = ∑ g : Site d L → Bool, ∑ c : Bond d L → SignType, ((∏ x, w (g x)) * ∏ b, signProb (c b)) *
        (((∏ x, rv T₁ T₂ (g x) (σ.1 x)) * ∏ b : Bond d L, A b (c b) (σ.1 b.1 (b.2, true)) (σ.1 (head b) (b.2, false)))
          * ((∏ x, rv T₁ T₂ (g x) (σ.2 x)) * ∏ b : Bond d L, B b (c b) (σ.2 b.1 (b.2, true)) (σ.2 (head b) (b.2, false)))) := by
    intro σ
    unfold vw
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
    have h2 : ∏ b : Bond d L, (∑ a : SignType, signProb a • (A b a ⊗ₖ B b a)) (unpair _ σ b.1 (b.2, true)) (unpair _ σ (head b) (b.2, false))
        = ∑ c : Bond d L → SignType, ∏ b : Bond d L, signProb (c b) * (A b (c b) (σ.1 b.1 (b.2, true)) (σ.1 (head b) (b.2, false))
          * B b (c b) (σ.2 b.1 (b.2, true)) (σ.2 (head b) (b.2, false))) := by
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kroneckerMap_apply]
      rw [Finset.prod_univ_sum, Fintype.piFinset_univ]; rfl
    rw [h2, sum_mul_sum]
    refine sum_congr rfl fun g _ => sum_congr rfl fun c _ => ?_
    simp only [prod_mul_distrib]
    change (∏ x, w (g x)) * ((∏ x, rv T₁ T₂ (g x) (σ.1 x)) * ∏ x, rv T₁ T₂ (g x) (σ.2 x)) * _ = _
    ring
  rw [sum_congr rfl fun σ _ => e σ, sum_comm]
  refine sum_congr rfl fun g _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum, Fintype.sum_prod_type, sum_mul_sum]

/-- The kernels `κ`, with `X` at the bond `b`. -/
def put {W : Type} (κ : Bond d L → Matrix W W ℝ) (b : Bond d L) (X : Matrix W W ℝ) (b' : Bond d L) : Matrix W W ℝ := if b' = b then X else κ b'

theorem NN_put (κ : Bond d L → Matrix (Wt n) (Wt n) ℝ) (b : Bond d L) (X : Matrix (Wt n) (Wt n) ℝ) : NN T₁ T₂ w (put κ b X)
    = ∑ ω : Site d L → Dir d → Wt n, (∏ x, vw T₁ T₂ w (ω x)) * (X (ω b.1 (b.2, true)) (ω (head b) (b.2, false))
      * ∏ k ∈ univ.erase b, κ k (ω k.1 (k.2, true)) (ω (head k) (k.2, false))) := by
  unfold NN; refine sum_congr rfl fun ω _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ b)]; unfold put; rw [if_pos rfl]; congr 2
  exact prod_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk)]

theorem NN_put_add (κ : Bond d L → Matrix (Wt n) (Wt n) ℝ) (b : Bond d L) (X Y : Matrix (Wt n) (Wt n) ℝ) :
    NN T₁ T₂ w (put κ b (X + Y)) = NN T₁ T₂ w (put κ b X) + NN T₁ T₂ w (put κ b Y) := by
  rw [NN_put, NN_put, NN_put, ← sum_add_distrib]; exact sum_congr rfl fun ω _ => by rw [Matrix.add_apply]; ring
theorem NN_put_sub (κ : Bond d L → Matrix (Wt n) (Wt n) ℝ) (b : Bond d L) (X Y : Matrix (Wt n) (Wt n) ℝ) :
    NN T₁ T₂ w (put κ b (X - Y)) = NN T₁ T₂ w (put κ b X) - NN T₁ T₂ w (put κ b Y) := by
  rw [NN_put, NN_put, NN_put, ← sum_sub_distrib]; exact sum_congr rfl fun ω _ => by rw [Matrix.sub_apply]; ring

theorem put_comm {W : Type} (κ : Bond d L → Matrix W W ℝ) {b b' : Bond d L} (h : b' ≠ b) (X Y : Matrix W W ℝ) : put (put κ b X) b' Y = put (put κ b' Y) b X := by
  funext k; unfold put; by_cases h1 : k = b
  · subst h1; rw [if_pos rfl, if_neg (Ne.symm h), if_pos rfl]
  · rw [if_neg h1, if_neg h1]

section Ineq
variable {r : ℕ} [NeZero r]

/-- The vertex weight does not change if two half-edges are exchanged. -/
theorem vw_perm (π : Equiv.Perm (Dir d)) (ω : Dir d → Wt n) : vw T₁ T₂ w (fun c => ω (π c)) = vw T₁ T₂ w ω := by
  have : ∀ σ : Dir d → Wd (Let n), cnt (fun c => σ (π c)) = cnt σ := fun σ => funext fun i => by
    unfold cnt; exact Equiv.sum_comp π fun c => if σ c i = true then 1 else 0
  unfold vw rv; simp only [this fun c => (ω c).1, this fun c => (ω c).2]

/-- The inequality with the kernels of two groups. -/
theorem disc0 {lam : ℝ} (hl : 0 < lam) (φ ψ : Let n → ℝ) (h : Bond d (2 * r) → ℝ) :
    ∑ b, h b ^ 2 * NN T₁ T₂ w (put (fun _ => diagonal (wt lam)) b (bond0 lam φ ψ * diagonal (fun m => (wt lam m)⁻¹) * bond0 lam φ ψ))
      + ∑ b, ∑ b' ∈ univ.erase b, h b * h b' * NN T₁ T₂ w (put (put (fun _ => diagonal (wt lam)) b (bond0 lam φ ψ)) b' (bond0 lam φ ψ)) ≤ 0 := by
  set v : Wt n → ℝ := wt lam with hv
  have hv0 : ∀ m, 0 ≤ v m := wt_nonneg hl
  set Z := bond0 (I := Let n) lam φ ψ with hZ
  set q : Wt n → ℝ := fun m => Real.sqrt (v m) with hq
  have hqq : ∀ m, q m * q m = v m := fun m => Real.mul_self_sqrt (hv0 m)
  have hqz : ∀ m, q m = 0 → v m = 0 := fun m hm => by rw [← hqq, hm, mul_zero]
  set D := diagonal (fun m => (q m)⁻¹) with hD
  set R : Matrix (Wt n) (Wt n) ℝ := D * Z * D with hR
  have hA : Rᵀ = -R := by
    rw [hR, transpose_mul, transpose_mul, hD, diagonal_transpose, hZ, bond0_anti, neg_mul, mul_neg, ← mul_assoc]
  set F : (Dir d → Wt n) → ℝ := fun ω => vw T₁ T₂ w ω * ∏ c, q (ω c) with hF
  have hFi : ∀ μ ω, F (mirΘ (fun _ => id) μ ω) = F ω := by
    intro μ ω
    let π : Equiv.Perm (Dir d) := (show Function.Involutive (fun c : Dir d => if c.1 = μ then (c.1, !c.2) else c) from fun c => by
      by_cases hc : c.1 = μ
      · simp only [hc, if_true, Bool.not_not]; exact Prod.ext hc.symm rfl
      · simp only [hc, if_false]).toPerm
    have : mirΘ (fun _ => id) μ ω = fun c => ω (π c) := by
      funext c; change (if c.1 = μ then _ else _) = ω (if c.1 = μ then _ else _); split_ifs <;> rfl
    rw [this, hF]; simp only; rw [vw_perm]; congr 1; exact Equiv.prod_comp π fun c => q (ω c)
  have key := torus_nonpos (r := r) hFi (fun _ _ => rfl) (fun _ _ _ => rfl) hA h
  rw [Net.Z2] at key
  have s1 : ∀ m k, q m * q k * (if m = k then 1 else 0) = (diagonal v : Matrix (Wt n) (Wt n) ℝ) m k := by
    intro m k; rw [Matrix.diagonal_apply]; split_ifs with e
    · rw [← e, hqq, mul_one]
    · rw [mul_zero]
  have sR : ∀ m k, R m k = (q m)⁻¹ * Z m k * (q k)⁻¹ := fun m k => by rw [hR, hD, mul_diagonal, diagonal_mul]
  have s2 : ∀ m k, q m * q k * R m k = Z m k := by
    intro m k; rw [sR]
    by_cases h1 : q m = 0
    · rw [hZ, bond0_supp hl φ ψ m k (Or.inl (hqz m h1))]; ring
    by_cases h2 : q k = 0
    · rw [hZ, bond0_supp hl φ ψ m k (Or.inr (hqz k h2))]; ring
    field_simp
  have s3 : ∀ m k, q m * q k * (R * R) m k = (Z * diagonal (fun m => (v m)⁻¹) * Z) m k := by
    intro m k
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_diagonal, ← s2 m i, ← s2 i k, ← hqq i, mul_inv]
    by_cases h1 : q i = 0
    · rw [sR m i, h1]; simp
    · field_simp
  refine le_trans (le_of_eq ?_) key
  have pF : ∀ ω : Site d (2 * r) → Dir d → Wt n, ∏ x, F (ω x) = (∏ x, vw T₁ T₂ w (ω x)) * ∏ b : Bond d (2 * r), (q (ω b.1 (b.2, true)) * q (ω (head b) (b.2, false))) := by
    intro ω; rw [hF]; simp only [prod_mul_distrib]; rw [prod_halves fun x c => q (ω x c)]; simp only [prod_mul_distrib]
  symm
  calc _ = ∑ ω : Site d (2 * r) → Dir d → Wt n, (∏ x, vw T₁ T₂ w (ω x)) *
        (∑ b, h b ^ 2 * ((Z * diagonal (fun m => (v m)⁻¹) * Z) (ω b.1 (b.2, true)) (ω (head b) (b.2, false))
            * ∏ k ∈ univ.erase b, (diagonal v : Matrix (Wt n) (Wt n) ℝ) (ω k.1 (k.2, true)) (ω (head k) (k.2, false)))
          + ∑ b, ∑ b' ∈ univ.erase b, h b * h b' * (Z (ω b.1 (b.2, true)) (ω (head b) (b.2, false)) * Z (ω b'.1 (b'.2, true)) (ω (head b') (b'.2, false))
            * ∏ k ∈ (univ.erase b).erase b', (diagonal v : Matrix (Wt n) (Wt n) ℝ) (ω k.1 (k.2, true)) (ω (head k) (k.2, false)))) := by
        refine sum_congr rfl fun ω _ => ?_
        have hw : ∏ x, (wnet r F R).F (ω x) = ∏ x, F (ω x) := rfl
        rw [hw, pF, mul_assoc]; congr 1
        rw [mul_add, mul_sum, mul_sum]; congr 1
        · refine sum_congr rfl fun b _ => ?_
          rw [← mul_prod_erase univ _ (mem_univ b), ← s3]
          simp only [← s1, prod_mul_distrib, wnet]; ring_nf; congr!
        · refine sum_congr rfl fun b _ => ?_
          rw [mul_sum]; refine sum_congr rfl fun b' hb' => ?_
          rw [← mul_prod_erase univ _ (mem_univ b), ← mul_prod_erase (univ.erase b) _ hb', ← s2 (ω b.1 (b.2, true)), ← s2 (ω b'.1 (b'.2, true))]
          simp only [← s1, prod_mul_distrib, wnet]; ring_nf; congr!
    _ = _ := by
        simp only [mul_add, sum_add_distrib, mul_sum]
        congr 1
        · rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
          rw [NN_put, mul_sum]; exact sum_congr rfl fun ω _ => by ring
        · rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
          rw [sum_comm]; refine sum_congr rfl fun b' hb' => ?_
          have hne : b' ≠ b := ne_of_mem_erase hb'
          rw [NN_put, mul_sum]; refine sum_congr rfl fun ω _ => ?_
          have hb : b ∈ univ.erase b' := mem_erase.2 ⟨hne.symm, mem_univ b⟩
          rw [← mul_prod_erase (univ.erase b') _ hb, erase_right_comm]
          have h1 : put (fun _ => diagonal v) b Z b = Z := if_pos rfl
          have h2 : ∏ k ∈ (univ.erase b').erase b, put (fun _ => (diagonal v : Matrix (Wt n) (Wt n) ℝ)) b Z k (ω k.1 (k.2, true)) (ω (head k) (k.2, false))
              = ∏ k ∈ (univ.erase b').erase b, (diagonal v : Matrix (Wt n) (Wt n) ℝ) (ω k.1 (k.2, true)) (ω (head k) (k.2, false)) :=
            prod_congr rfl fun k hk => by unfold put; rw [if_neg (ne_of_mem_erase hk)]
          rw [h1, h2]; ring

end Ineq

/-! ### One group -/

/-- The kernels at fixed signs `c`. -/
noncomputable def base (lam : ℝ) (c : Bond d L → SignType) (b : Bond d L) : Matrix (Wd (Let n)) (Wd (Let n)) ℝ := DD (Let n) (lam * (c b : ℝ))
/-- One letter inserted at the first end (`true`) or at the second end (`false`). -/
noncomputable def ins (φ : Let n → ℝ) (x : ℝ) (e : Bool) : Matrix (Wd (Let n)) (Wd (Let n)) ℝ :=
  if e = true then ra φ * DD (Let n) x else DD (Let n) x * (ra φ)ᵀ
/-- The sign of an end. -/
def eps (e : Bool) : ℝ := if e = true then 1 else -1

/-- The square bracket of one bond, with the one-group functional `t`. -/
noncomputable def sqTerm (t : (φ : Let n → ℝ) → Matrix (Wd (Let n)) (Wd (Let n)) ℝ → ℝ) (φ ψ : Let n → ℝ) (lam : ℝ) (a : SignType) : ℝ :=
  t φ (PK φ (lam * a) uu uu) * t ψ (PK ψ (lam * a) uu uu) + t φ (PK φ (lam * a) uuᵀ uuᵀ) * t ψ (PK ψ (lam * a) uuᵀ uuᵀ)
    - t φ (PK φ (lam * a) uu uuᵀ + ON φ (lam * a) e1) * t ψ (PK ψ (lam * a) uu uuᵀ + ON ψ (lam * a) e1)
    - (1 + if a = 0 then 2 else 0) / lam ^ 2 * (t φ ((lam * a) • PK φ (lam * a) uuᵀ uu + ON φ (lam * a) e0) * t ψ ((lam * a) • PK ψ (lam * a) uuᵀ uu + ON ψ (lam * a) e0))

theorem TT_put (g : Site d L → Bool) (κ : Bond d L → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) (b : Bond d L) (X : Matrix (Wd (Let n)) (Wd (Let n)) ℝ) :
    TT T₁ T₂ g (put κ b X) = ∑ σ : Site d L → Dir d → Wd (Let n), (∏ x, rv T₁ T₂ (g x) (σ x)) * (X (σ b.1 (b.2, true)) (σ (head b) (b.2, false))
      * ∏ k ∈ univ.erase b, κ k (σ k.1 (k.2, true)) (σ (head k) (k.2, false))) := by
  unfold TT; refine sum_congr rfl fun ω _ => ?_
  rw [← mul_prod_erase univ _ (mem_univ b)]; unfold put; rw [if_pos rfl]; congr 2
  exact prod_congr rfl fun k hk => by rw [if_neg (ne_of_mem_erase hk)]

/-- `TT` is linear in each kernel. -/
theorem TT_put_add (g : Site d L → Bool) (κ : Bond d L → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) (b : Bond d L) (X Y : Matrix (Wd (Let n)) (Wd (Let n)) ℝ) :
    TT T₁ T₂ g (put κ b (X + Y)) = TT T₁ T₂ g (put κ b X) + TT T₁ T₂ g (put κ b Y) := by
  rw [TT_put, TT_put, TT_put, ← sum_add_distrib]; exact sum_congr rfl fun ω _ => by rw [Matrix.add_apply]; ring
theorem TT_put_smul (g : Site d L → Bool) (κ : Bond d L → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) (b : Bond d L) (a : ℝ) (X : Matrix (Wd (Let n)) (Wd (Let n)) ℝ) :
    TT T₁ T₂ g (put κ b (a • X)) = a * TT T₁ T₂ g (put κ b X) := by
  rw [TT_put, TT_put, mul_sum]; exact sum_congr rfl fun ω _ => by rw [Matrix.smul_apply, smul_eq_mul]; ring
theorem TT_put_sum (g : Site d L → Bool) (κ : Bond d L → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) (b : Bond d L) {E : Type} (S : Finset E)
    (X : E → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) : TT T₁ T₂ g (put κ b (∑ i ∈ S, X i)) = ∑ i ∈ S, TT T₁ T₂ g (put κ b (X i)) := by
  simp only [TT_put]; rw [sum_comm]; refine sum_congr rfl fun ω _ => ?_
  rw [Matrix.sum_apply, sum_mul, mul_sum]

/-- **The infrared bound in discrete time.** -/
theorem disc {r : ℕ} [NeZero r] {lam : ℝ} (hl : 0 < lam) (φ ψ : Let n → ℝ) (h : Bond d (2 * r) → ℝ) :
    ∑ g : Site d (2 * r) → Bool, ∑ c : Bond d (2 * r) → SignType, ((∏ x, w (g x)) * ∏ b, signProb (c b)) *
      (∑ b, h b ^ 2 * sqTerm (fun _ X => TT T₁ T₂ g (put (base lam c) b X)) φ ψ lam (c b)
        + ∑ b, ∑ b' ∈ univ.erase b, h b * h b' * ∑ e : Bool, ∑ e' : Bool, eps e * eps e' *
          (TT T₁ T₂ g (put (put (base lam c) b (ins φ (lam * c b) e)) b' (ins φ (lam * c b') e'))
            * TT T₁ T₂ g (put (put (base lam c) b (ins ψ (lam * c b) e)) b' (ins ψ (lam * c b') e')))) ≤ 0 := by
  refine le_trans (le_of_eq ?_) (disc0 T₁ T₂ w hl φ ψ h)
  set G : (Site d (2 * r) → Bool) → (Bond d (2 * r) → SignType) → ℝ := fun g c => (∏ x, w (g x)) * ∏ b, signProb (c b) with hG
  have sp1 : ∀ (b : Bond d (2 * r)) (A B : SignType → Matrix (Wd (Let n)) (Wd (Let n)) ℝ),
      NN T₁ T₂ w (put (fun _ => diagonal (wt lam)) b (∑ a : SignType, signProb a • (A a ⊗ₖ B a)))
        = ∑ g, ∑ c, G g c * (TT T₁ T₂ g (put (base lam c) b (A (c b))) * TT T₁ T₂ g (put (base lam c) b (B (c b)))) := by
    intro b A B
    have e : put (fun _ => diagonal (wt lam)) b (∑ a : SignType, signProb a • (A a ⊗ₖ B a)) = fun b' => ∑ a : SignType, signProb a •
        ((if b' = b then A a else DD (Let n) (lam * a)) ⊗ₖ (if b' = b then B a else DD (Let n) (lam * a))) := by
      funext b'; unfold put; split_ifs
      · rfl
      · exact wt_diag lam
    have h2 : ∀ (X : SignType → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) (c : Bond d (2 * r) → SignType),
        (fun b' => if b' = b then X (c b') else DD (Let n) (lam * (c b' : ℝ))) = put (base lam c) b (X (c b)) := by
      intro X c; funext b'; unfold put base; split_ifs with hb
      · rw [hb]
      · rfl
    rw [e, NN_split T₁ T₂ w (fun b' a => if b' = b then A a else DD (Let n) (lam * a)) (fun b' a => if b' = b then B a else DD (Let n) (lam * a))]
    exact sum_congr rfl fun g _ => sum_congr rfl fun c _ => by rw [h2 A c, h2 B c]
  have sp2 : ∀ (b b' : Bond d (2 * r)) (_ : b' ≠ b) (A B A' B' : SignType → Matrix (Wd (Let n)) (Wd (Let n)) ℝ),
      NN T₁ T₂ w (put (put (fun _ => diagonal (wt lam)) b (∑ a : SignType, signProb a • (A a ⊗ₖ B a))) b' (∑ a : SignType, signProb a • (A' a ⊗ₖ B' a)))
        = ∑ g, ∑ c, G g c * (TT T₁ T₂ g (put (put (base lam c) b (A (c b))) b' (A' (c b'))) * TT T₁ T₂ g (put (put (base lam c) b (B (c b))) b' (B' (c b')))) := by
    intro b b' _ A B A' B'
    have e : put (put (fun _ => diagonal (wt lam)) b (∑ a : SignType, signProb a • (A a ⊗ₖ B a))) b' (∑ a : SignType, signProb a • (A' a ⊗ₖ B' a))
        = fun k => ∑ a : SignType, signProb a • ((if k = b' then A' a else if k = b then A a else DD (Let n) (lam * a)) ⊗ₖ
          (if k = b' then B' a else if k = b then B a else DD (Let n) (lam * a))) := by
      funext k; unfold put; split_ifs
      · rfl
      · rfl
      · exact wt_diag lam
    have h2 : ∀ (X X' : SignType → Matrix (Wd (Let n)) (Wd (Let n)) ℝ) (c : Bond d (2 * r) → SignType),
        (fun k => if k = b' then X' (c k) else if k = b then X (c k) else DD (Let n) (lam * (c k : ℝ))) = put (put (base lam c) b (X (c b))) b' (X' (c b')) := by
      intro X X' c; funext k; unfold put base; split_ifs with h1 h2
      · rw [h1]
      · rw [h2]
      · rfl
    rw [e, NN_split T₁ T₂ w (fun k a => if k = b' then A' a else if k = b then A a else DD (Let n) (lam * a))
      (fun k a => if k = b' then B' a else if k = b then B a else DD (Let n) (lam * a))]
    exact sum_congr rfl fun g _ => sum_congr rfl fun c _ => by rw [h2 A A' c, h2 B B' c]
  have q1 : ∀ b : Bond d (2 * r), NN T₁ T₂ w (put (fun _ => diagonal (wt lam)) b (bond0 lam φ ψ * diagonal (fun m => (wt lam m)⁻¹) * bond0 lam φ ψ))
      = ∑ g, ∑ c, G g c * sqTerm (fun _ X => TT T₁ T₂ g (put (base lam c) b X)) φ ψ lam (c b) := by
    intro b
    rw [bond0_sq hl]
    have e4 : ∀ (p q : ℝ) (X Y : Matrix (Wd (Let n)) (Wd (Let n)) ℝ), p • (q • (X ⊗ₖ Y)) = p • ((q • X) ⊗ₖ Y) := fun p q X Y => by rw [smul_kronecker]
    simp only [smul_sub, smul_add, sum_sub_distrib, sum_add_distrib, e4]
    rw [NN_put_sub, NN_put_sub, NN_put_add, sp1, sp1, sp1, sp1, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun g _ => ?_
    rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    unfold sqTerm; simp only [TT_put_add, TT_put_smul]; ring
  have bz : bond0 (I := Let n) lam φ ψ = (∑ a : SignType, signProb a • (ins φ (lam * a) true ⊗ₖ ins ψ (lam * a) true))
      - ∑ a : SignType, signProb a • (ins φ (lam * a) false ⊗ₖ ins ψ (lam * a) false) := by
    rw [bond0_eq, ← sum_sub_distrib]; exact sum_congr rfl fun a _ => by rw [smul_sub]; rfl
  have q2 : ∀ b b' : Bond d (2 * r), b' ≠ b → NN T₁ T₂ w (put (put (fun _ => diagonal (wt lam)) b (bond0 lam φ ψ)) b' (bond0 lam φ ψ))
      = ∑ g, ∑ c, G g c * ∑ e : Bool, ∑ e' : Bool, eps e * eps e' *
          (TT T₁ T₂ g (put (put (base lam c) b (ins φ (lam * c b) e)) b' (ins φ (lam * c b') e'))
            * TT T₁ T₂ g (put (put (base lam c) b (ins ψ (lam * c b) e)) b' (ins ψ (lam * c b') e'))) := by
    intro b b' hb
    rw [bz, NN_put_sub, put_comm _ hb, put_comm _ hb, NN_put_sub, NN_put_sub, ← put_comm _ hb, ← put_comm _ hb, ← put_comm _ hb, ← put_comm _ hb,
      sp2 b b' hb, sp2 b b' hb, sp2 b b' hb, sp2 b b' hb]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun g _ => sum_congr rfl fun c _ => ?_
    simp only [Fintype.sum_bool, eps, if_true, Bool.false_eq_true, if_false]; ring
  symm
  rw [sum_congr rfl fun b _ => by rw [q1 b], sum_congr rfl fun b (_ : b ∈ univ) => sum_congr rfl fun b' (hb' : b' ∈ univ.erase b) => by rw [q2 b b' (ne_of_mem_erase hb')]]
  simp only [mul_sum, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_comm]; refine sum_congr rfl fun g _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun c _ => sum_congr rfl fun b _ => by ring
  · rw [sum_congr rfl fun b (_ : b ∈ univ) => sum_comm, sum_comm]; refine sum_congr rfl fun g _ => ?_
    rw [sum_congr rfl fun b (_ : b ∈ univ) => sum_comm, sum_comm]; refine sum_congr rfl fun c _ => ?_
    exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => sum_congr rfl fun e _ => sum_congr rfl fun e' _ => by ring

end Heat
