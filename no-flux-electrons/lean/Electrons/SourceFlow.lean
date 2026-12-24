/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.ClusterBound

/-!
# From the slot with sources to the exponential of the source term

One slot, `K` = hopping, `σ_x = v̄_x D_x + v_x D'_x`.  `Y₀ = 𝒯(∑ σ e^K) (𝒯 e^K)⁻¹` is the derivative of the slot operator in the sources.
* `flow`: `‖e^{Y₀} 𝒯(e^K)‖ ≤ e^{C ∑ |v_x|²} ‖𝒯(e^{K + ∑ σ})‖`, `C` uniform in the volume, for every gauge field (paper, Lemma 5.2);
* `op_slot`: with the bound for one slot: `‖e^{Y₀} W(A)‖ ≤ exp (Ω/2 ∑ |h|² + C ∑ |v|²) ‖W(0)‖`.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section src
variable {Λ A₀ J B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype B] {N : ℕ}
  (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) (g : Fin N × J → ℝ) (w : Fin N × J → Fin N × J → ℝ)

/-- The source at the point `x`: the sum over the bonds, oriented away from `x`. -/
def vsum (x : Λ) : ℂ := ∑ β, ((if p β = x then (d β).2 else 0) - (if q' β = x then conj (d β).1 ^ 2 * (d β).2 else 0))
def sig (x : Λ) : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) := conj (vsum p q' d x) • Dm st w x + vsum p q' d x • Dp st w x
def Kin : Mat (Λ ×ₗ Ext A₀ (Fin N × J)) := ∑ β, -((s β : ℂ) • hh st g (d β).1 (p β) (q' β))

theorem sum_vsum {E : Type} [AddCommGroup E] [Module ℂ E] (h c : B → ℂ) (F : Λ → E) :
    ∑ x, (∑ β, ((if p β = x then h β else 0) - (if q' β = x then c β * h β else 0))) • F x = ∑ β, h β • (F (p β) - c β • F (q' β)) := by
  simp only [sum_smul]
  rw [sum_comm]
  refine sum_congr rfl fun β _ => ?_
  simp only [sub_smul, sum_sub_distrib, ite_smul, zero_smul]
  rw [sum_ite_eq, sum_ite_eq, ite_eq_left (mem_univ _), ite_eq_left (mem_univ _), smul_sub, smul_smul, mul_comm]

theorem sum_src : ∑ β, src st w (p β) (q' β) (d β) = ∑ x, sig (A₀ := A₀) p q' d w x := by
  unfold sig
  rw [sum_add_distrib]
  have h2 := sum_vsum p q' (fun β => (d β).2) (fun β => conj (d β).1 ^ 2) fun x : Λ => Dp (st (A₀ := A₀)) w x
  have h1 := sum_vsum p q' (fun β => conj (d β).2) (fun β => (d β).1 ^ 2) fun x : Λ => Dm (st (A₀ := A₀)) w x
  have e : ∀ x, conj (vsum p q' d x) = ∑ β, ((if p β = x then conj (d β).2 else 0) - (if q' β = x then (d β).1 ^ 2 * conj (d β).2 else 0)) := fun x => by
    unfold vsum; rw [map_sum]
    refine sum_congr rfl fun β _ => ?_
    rw [map_sub]; congr 1
    · split_ifs <;> simp
    · split_ifs <;> simp
  simp only [e]
  unfold vsum
  rw [h1, h2, ← sum_add_distrib]; rfl

/-- The sources multiplied by `τ`. -/
def dt (τ : ℝ) : B → ℂ × ℂ := fun β => ((d β).1, (τ : ℂ) * (d β).2)
theorem vsum_dt (τ : ℝ) (x : Λ) : vsum p q' (dt d τ) x = τ * vsum p q' d x := by
  unfold vsum dt; dsimp only; rw [mul_sum]
  refine sum_congr rfl fun β _ => ?_
  rw [mul_sub]; congr 1
  · split_ifs <;> simp
  · split_ifs
    · ring
    · simp
theorem sig_dt (τ : ℝ) (x : Λ) : sig (A₀ := A₀) p q' (dt d τ) w x = (τ : ℂ) • sig p q' d w x := by
  unfold sig; rw [vsum_dt, map_mul, Complex.conj_ofReal, smul_add, smul_smul, smul_smul]

theorem sum_Sk (τ : ℝ) : ∑ β, Sk (st (A₀ := A₀)) g w (p β) (q' β) (s β) (dt d τ β) = Kin p q' s d g + (τ : ℂ) • ∑ x, sig p q' d w x := by
  unfold Sk Kin
  rw [sum_add_distrib, sum_src]
  refine congrArg₂ (· + ·) rfl ?_
  rw [smul_sum]; exact sum_congr rfl fun x _ => sig_dt _ _ _ _ _ _

/-! ### The letters and their bounds -/
theorem W_two {r : ℝ} {V : Finset Λ} {x y : Λ} (hx : x ∈ V) (hy : y ∈ V) (k l : Fin N × J) (τ σ : Bool) :
    W r V (· = 2) (wl (sm (A₀ := A₀) x k τ) τ * wl (sm y l σ) σ) (r ^ 2) := by
  have h := W_word (r := r) (V := V) (p := (· = 2)) (A₀ := A₀) (L := [((k.1, x), toLex (k.2, τ)), ((l.1, y), toLex (l.2, σ))])
    (by intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl; exacts [hx, hy]) rfl
  have e : word (A₀ := A₀) [((k.1, x), toLex (k.2, τ)), ((l.1, y), toLex (l.2, σ))] = wl (sm (A₀ := A₀) x k τ) τ * wl (sm y l σ) σ := by
    unfold word; rw [List.map_cons, List.map_singleton, List.prod_cons, List.prod_singleton]; rfl
  rw [e] at h; exact h

theorem W_hh {r : ℝ} {V : Finset Λ} {x y : Λ} (hx : x ∈ V) (hy : y ∈ V) {z : ℂ} (hz : ‖z‖ = 1) : W r V (· = 2) (hh (st (A₀ := A₀)) g z x y) ((∑ k, |g k|) * (2 * r ^ 2)) := by
  unfold hh; rw [sum_mul]
  refine W.sum _ fun k _ => ?_
  have h1 := ((W_two (r := r) (A₀ := A₀) hx hy k k true false).smul z).add ((W_two (r := r) (A₀ := A₀) hy hx k k true false).smul (conj z))
  have h2 := h1.smul (g k : ℂ)
  refine h2.mono (subset_refl _) (fun _ h => h) (le_of_eq ?_)
  rw [Complex.norm_conj, hz, Complex.norm_real, Real.norm_eq_abs]; ring

theorem W_D {r : ℝ} {V : Finset Λ} {x : Λ} (hx : x ∈ V) : W r V (· = 2) (Dm (st (A₀ := A₀)) w x) (1 / 2 * ((∑ k, ∑ l, |w k l|) * r ^ 2)) ∧
    W r V (· = 2) (Dp (st (A₀ := A₀)) w x) (1 / 2 * ((∑ k, ∑ l, |w k l|) * r ^ 2)) := by
  have key : ∀ τ : Bool, W r V (· = 2) ((1 / 2 : ℂ) • ∑ k, ∑ l, (w k l : ℂ) • (wl (sm (A₀ := A₀) x k τ) τ * wl (sm x l τ) τ)) (1 / 2 * ((∑ k, ∑ l, |w k l|) * r ^ 2)) := fun τ => by
    have h1 : W r V (· = 2) (∑ k, ∑ l, (w k l : ℂ) • (wl (sm (A₀ := A₀) x k τ) τ * wl (sm x l τ) τ)) (∑ k, ∑ l, ‖(w k l : ℂ)‖ * r ^ 2) :=
      W.sum _ fun k _ => W.sum _ fun l _ => (W_two hx hx k l τ τ).smul _
    refine (h1.smul (1 / 2)).mono (subset_refl _) (fun _ h => h) (le_of_eq ?_)
    have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [this, sum_mul]; congr 1
    exact sum_congr rfl fun k _ => by rw [sum_mul]; exact sum_congr rfl fun l _ => by rw [Complex.norm_real, Real.norm_eq_abs]
  exact ⟨key false, (key true).neg⟩

theorem W_sig {r κ₁ : ℝ} (hκ : r ^ 2 * ∑ k, ∑ l, |w k l| ≤ κ₁) (x : Λ) : W r {x} (· = 2) (sig (A₀ := A₀) p q' d w x) (‖vsum p q' d x‖ * κ₁) := by
  obtain ⟨h1, h2⟩ := W_D (A₀ := A₀) (r := r) w (mem_singleton_self x)
  refine ((h1.smul _).add (h2.smul _)).mono (subset_refl _) (fun _ h => h) ?_
  rw [Complex.norm_conj]
  calc _ = ‖vsum p q' d x‖ * (r ^ 2 * ∑ k, ∑ l, |w k l|) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hκ (norm_nonneg _)
end src

section flow
variable {Λ A₀ J B : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A₀] [LinearOrder A₀] [Fintype J] [LinearOrder J] [Fintype B] [DecidableEq B] {N : ℕ}
  {p q' : B → Λ} {s : B → ℝ} {d : B → ℂ × ℂ} {g : Fin N × J → ℝ} {w : Fin N × J → Fin N × J → ℝ}
  {ω : J → A₀ → ℝ} {c0 : FreeAlgebra ℝ (A₀ × A₀)} {ri : Λ → Mat (Λ ×ₗ A₀)} {b q : ℝ}

/-- The numbers that must be small, for `N` steps, degree `D`. -/
def mm (b : ℝ) (N D : ℕ) : ℝ := (12 * (1 + 4 * D) * (((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D)))⁻¹

/-- The places of the interactions: the two ends of a bond, one point for a source. -/
def sp (p q' : B → Λ) : B ⊕ Λ → Finset Λ := Sum.elim (fun β => {p β, q' β}) fun y => {y}

structure Sm (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) (g : Fin N × J → ℝ) (w : Fin N × J → Fin N × J → ℝ) (b q κ₁ v₀ : ℝ) (D : ℕ) : Prop where
  D1 : 1 ≤ D
  deg : ∀ x, (univ.filter fun i : B ⊕ Λ => x ∈ sp p q' i).card ≤ D
  s1 : ∀ β, |s β| ≤ 1
  d1 : ∀ β, ‖(d β).1‖ = 1
  g1 : 4 * q ^ 2 * ∑ k, |g k| ≤ mm b N D
  k0 : 0 < κ₁
  k1 : q ^ 2 * ∑ k, ∑ l, |w k l| ≤ κ₁
  v1 : ∀ x, ‖vsum p q' d x‖ ≤ v₀
  v2 : 2 * v₀ * κ₁ ≤ mm b N D

/-- The constant in front of `∑ |v|²`. -/
def CC (b κ₁ : ℝ) (N D : ℕ) : ℝ := 4 * κ₁ ^ 2 * ((b ^ 4) ^ N * Real.exp 1 * 4 ^ D) / mm b N D

theorem mm_pos {b : ℝ} (hb : 1 ≤ b) (N D : ℕ) : 0 < mm b N D := by unfold mm; positivity
theorem mm_eq {b : ℝ} (hb : 1 ≤ b) (N D : ℕ) : 12 * (1 + 4 * D) * (mm b N D * ((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D)) = 1 := by
  have h : 12 * (1 + 4 * (D : ℝ)) * (((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D)) ≠ 0 := by positivity
  unfold mm
  calc _ = (12 * (1 + 4 * (D : ℝ)) * (((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D)))⁻¹ * (12 * (1 + 4 * (D : ℝ)) * (((b ^ 4) ^ N * Real.exp 1) ^ 2 * 4 ^ (2 * D))) := by ring
    _ = 1 := inv_mul_cancel₀ h
theorem mm_e {b : ℝ} (hb : 1 ≤ b) (N D : ℕ) : 8 * Real.exp 1 * mm b N D * ((b ^ 4) ^ N * Real.exp 1 * 4 ^ D) ≤ 1 ∧ mm b N D ≤ 1 := by
  have h0 := mm_pos hb N D
  have h1 := mm_eq hb N D
  set K := (b ^ 4) ^ N * Real.exp 1 with hK
  have e1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have b1 : (1 : ℝ) ≤ (b ^ 4) ^ N := one_le_pow₀ (one_le_pow₀ hb)
  have hKe : Real.exp 1 ≤ K := le_mul_of_one_le_left (Real.exp_pos _).le b1
  have hK1 : 1 ≤ K := e1.trans hKe
  have hF : (1 : ℝ) ≤ 4 ^ D := one_le_pow₀ (by norm_num)
  have hF2 : (4 : ℝ) ^ (2 * D) = 4 ^ D * 4 ^ D := by rw [two_mul, pow_add]
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have h2 : 8 * Real.exp 1 * (K * 4 ^ D) ≤ 12 * (1 + 4 * D) * (K ^ 2 * 4 ^ (2 * D)) := by
    rw [hF2]
    have a1 : 8 * Real.exp 1 ≤ 12 * K := by linarith [Real.exp_pos 1]
    have a2 : K ^ 2 * 4 ^ D ≤ K ^ 2 * (4 ^ D * 4 ^ D) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by positivity) hF) (by positivity)
    have a4 : 0 ≤ K ^ 2 * ((4 : ℝ) ^ D * 4 ^ D) := by positivity
    calc 8 * Real.exp 1 * (K * 4 ^ D) ≤ 12 * K * (K * 4 ^ D) := mul_le_mul_of_nonneg_right a1 (by positivity)
      _ = 12 * (K ^ 2 * 4 ^ D) := by ring
      _ ≤ 12 * (K ^ 2 * (4 ^ D * 4 ^ D)) := by linarith
      _ ≤ 12 * (1 + 4 * D) * (K ^ 2 * (4 ^ D * 4 ^ D)) := by nlinarith [mul_nonneg hD a4]
  constructor
  · calc _ = mm b N D * (8 * Real.exp 1 * (K * 4 ^ D)) := by ring
      _ ≤ mm b N D * (12 * (1 + 4 * D) * (K ^ 2 * 4 ^ (2 * D))) := mul_le_mul_of_nonneg_left h2 h0.le
      _ = 12 * (1 + 4 * (D : ℝ)) * (mm b N D * K ^ 2 * 4 ^ (2 * D)) := by ring
      _ = 1 := h1
  · have h3 : 1 ≤ 12 * (1 + 4 * (D : ℝ)) * (K ^ 2 * 4 ^ (2 * D)) := by
      have : (1 : ℝ) ≤ K ^ 2 * 4 ^ (2 * D) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK1) (one_le_pow₀ (by norm_num))
      nlinarith [mul_nonneg hD (zero_le_one.trans this)]
    calc mm b N D ≤ mm b N D * (12 * (1 + 4 * (D : ℝ)) * (K ^ 2 * 4 ^ (2 * D))) := le_mul_of_one_le_right h0.le h3
      _ = 12 * (1 + 4 * (D : ℝ)) * (mm b N D * K ^ 2 * 4 ^ (2 * D)) := by ring
      _ = 1 := h1

variable {κ₁ v₀ : ℝ} {D : ℕ}
def T1 (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) (g : Fin N × J → ℝ) (w : Fin N × J → Fin N × J → ℝ) (τ : ℝ) : B ⊕ Λ → Mat (Λ ×ₗ Ext A₀ (Fin N × J)) :=
  Sum.elim (fun β => -((s β : ℂ) • hh st g (d β).1 (p β) (q' β))) fun x => (τ : ℂ) • sig p q' d w x
def T2 (p q' : B → Λ) (s : B → ℝ) (d : B → ℂ × ℂ) (g : Fin N × J → ℝ) : B ⊕ Λ → Mat (Λ ×ₗ Ext A₀ (Fin N × J)) :=
  Sum.elim (fun β => -((s β : ℂ) • hh st g (d β).1 (p β) (q' β))) fun _ => 0
theorem sum_T1 (τ : ℝ) : ∑ i, T1 (A₀ := A₀) p q' s d g w τ i = Kin p q' s d g + (τ : ℂ) • ∑ x, sig p q' d w x := by
  rw [Fintype.sum_sum_type, smul_sum]; rfl
theorem sum_T2 : ∑ i, T2 (A₀ := A₀) p q' s d g i = Kin p q' s d g := by
  rw [Fintype.sum_sum_type]; show _ + ∑ _x : Λ, (0 : Mat (Λ ×ₗ Ext A₀ (Fin N × J))) = _; rw [sum_const_zero, add_zero]; rfl

theorem T_mem (τ : ℝ) (i : B ⊕ Λ) : T1 (A₀ := A₀) p q' s d g w τ i ∈ Q2 (Λ := Λ) (st (A₀ := A₀) (U := Fin N × J)) ∧ T2 (A₀ := A₀) p q' s d g i ∈ Q2 (Λ := Λ) (st (A₀ := A₀) (U := Fin N × J)) := by
  rcases i with β | x
  · have := Submodule.neg_mem _ (Submodule.smul_mem (Q2 (Λ := Λ) (st (A₀ := A₀) (U := Fin N × J))) (s β : ℂ) (hh_mem g (d β).1 (p β) (q' β)))
    exact ⟨this, this⟩
  · exact ⟨Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (Dm_mem w x)) (Submodule.smul_mem _ _ (Dp_mem w x))), Submodule.zero_mem _⟩

/-- The weights: `none` for the difference of the evolutions, `some z` for the point `z`. -/
theorem exists_u [Nonempty Λ] (h : Sm p q' s d g w b q κ₁ v₀ D) {η : ℝ} (hη : 0 < η) (hb : 1 ≤ b) : ∃ u : Option Λ → Λ → ℝ, (∀ ζ x, 0 < u ζ x) ∧ (∀ z, 1 ≤ u (some z) z) ∧
    (∀ ζ i, ∀ x ∈ sp p q' i, ∀ y ∈ sp p q' i, u ζ y ≤ 4 * D * u ζ x) ∧ (∀ x, 2 * ‖vsum p q' d x‖ * κ₁ ≤ mm b N D * u none x) ∧
    (∑ x, ‖vsum p q' d x‖ * κ₁ * u none x ≤ 4 * κ₁ ^ 2 / mm b N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + η)) ∧ ∀ z, ∑ x, u (some z) x ≤ 4 := by
  have hm := mm_pos hb N D
  have hk := h.k0
  have s2 : ∀ i : B ⊕ Λ, (sp p q' i).card ≤ 2 := by
    rintro (β | x)
    · exact card_le_two
    · show ({x} : Finset Λ).card ≤ 2; rw [card_singleton]; norm_num
  have hD1 : (1 : ℝ) ≤ 4 * D := by have : (1 : ℝ) ≤ D := by exact_mod_cast h.D1
                                   linarith
  obtain ⟨U, u1, u2, u3⟩ := exists_weight (sp p q') h.D1 h.deg s2 (v := fun x => ‖vsum p q' d x‖ ^ 2 + η) fun x => by positivity
  have hn : (0 : ℝ) < Fintype.card Λ := by exact_mod_cast Fintype.card_pos
  choose Uz z1 z2 z3 using fun z : Λ => exists_weight (sp p q') h.D1 h.deg s2 (v := fun x => (if x = z then 1 else 0) + (Fintype.card Λ : ℝ)⁻¹) fun x => by positivity
  have U0 : ∀ x, 0 < U x := fun x => lt_of_lt_of_le (by positivity) (u1 x)
  have Uv : ∀ x, ‖vsum p q' d x‖ ≤ Real.sqrt (U x) := fun x => Real.le_sqrt_of_sq_le (le_trans (by linarith) (u1 x))
  refine ⟨fun ζ x => match ζ with | none => 2 * κ₁ / mm b N D * Real.sqrt (U x) | some z => Uz z x, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | z) x
    · exact mul_pos (by positivity) (Real.sqrt_pos.2 (U0 x))
    · exact lt_of_lt_of_le (add_pos_of_nonneg_of_pos (by split_ifs <;> norm_num) (inv_pos.2 hn)) (z1 z x)
  · intro z
    refine le_trans ?_ (z1 z z)
    show (1 : ℝ) ≤ (if z = z then 1 else 0) + (Fintype.card Λ : ℝ)⁻¹
    rw [if_pos rfl]; linarith [inv_pos.2 hn]
  · rintro (_ | z) i x hx y hy
    · show 2 * κ₁ / mm b N D * Real.sqrt (U y) ≤ 4 * D * (2 * κ₁ / mm b N D * Real.sqrt (U x))
      have h1 : Real.sqrt (U y) ≤ 4 * D * Real.sqrt (U x) := by
        have h2 : U y ≤ (4 * D) ^ 2 * U x := (u2 i x hx y hy).trans (mul_le_mul_of_nonneg_right (by nlinarith) (U0 x).le)
        calc _ ≤ Real.sqrt ((4 * D) ^ 2 * U x) := Real.sqrt_le_sqrt h2
          _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      have h3 : 0 ≤ 2 * κ₁ / mm b N D := by positivity
      linarith [mul_le_mul_of_nonneg_left h1 h3]
    · exact z2 z i x hx y hy
  · intro x
    show 2 * ‖vsum p q' d x‖ * κ₁ ≤ mm b N D * (2 * κ₁ / mm b N D * Real.sqrt (U x))
    have : mm b N D * (2 * κ₁ / mm b N D * Real.sqrt (U x)) = 2 * κ₁ * Real.sqrt (U x) := by
      calc _ = 2 * κ₁ * Real.sqrt (U x) * (mm b N D / mm b N D) := by ring
        _ = _ := by rw [div_self hm.ne', mul_one]
    rw [this]; linarith [mul_le_mul_of_nonneg_left (Uv x) hk.le]
  · show ∑ x, ‖vsum p q' d x‖ * κ₁ * (2 * κ₁ / mm b N D * Real.sqrt (U x)) ≤ _
    have h1 : ∀ x, ‖vsum p q' d x‖ * κ₁ * (2 * κ₁ / mm b N D * Real.sqrt (U x)) ≤ 2 * κ₁ ^ 2 / mm b N D * U x := fun x => by
      have h2 : ‖vsum p q' d x‖ * Real.sqrt (U x) ≤ U x := by
        calc _ ≤ Real.sqrt (U x) * Real.sqrt (U x) := mul_le_mul_of_nonneg_right (Uv x) (Real.sqrt_nonneg _)
          _ = _ := Real.mul_self_sqrt (U0 x).le
      calc _ = 2 * κ₁ ^ 2 / mm b N D * (‖vsum p q' d x‖ * Real.sqrt (U x)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    calc _ ≤ ∑ x, 2 * κ₁ ^ 2 / mm b N D * U x := sum_le_sum fun x _ => h1 x
      _ ≤ 2 * κ₁ ^ 2 / mm b N D * (2 * ∑ x, (‖vsum p q' d x‖ ^ 2 + η)) := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left u3 (by positivity)
      _ = _ := by ring
  · intro z
    refine (z3 z).trans (le_of_eq ?_)
    show 2 * ∑ x, ((if x = z then (1 : ℝ) else 0) + (Fintype.card Λ : ℝ)⁻¹) = 4
    rw [sum_add_distrib, sum_ite_eq' univ z, if_pos (mem_univ _), sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hn.ne']; norm_num

theorem Cl_T (h : Sm p q' s d g w b q κ₁ v₀ D) (hb : 1 ≤ b) {u : Option Λ → Λ → ℝ} (h1 : ∀ ζ x, 0 < u ζ x) (h2 : ∀ z, 1 ≤ u (some z) z)
    (h3 : ∀ ζ i, ∀ x ∈ sp p q' i, ∀ y ∈ sp p q' i, u ζ y ≤ 4 * D * u ζ x) (h4 : ∀ x, 2 * ‖vsum p q' d x‖ * κ₁ ≤ mm b N D * u none x) {τ : ℝ} (hτ : |τ| ≤ 1) :
    Cl (A₀ := A₀) (sp p q') (T1 p q' s d g w τ) (T2 p q' s d g) u q (mm b N D) (4 * D) D := by
  have hne : ∀ k l : Fin N × J, (st k false : Ext A₀ (Fin N × J)) ≠ st l true := fun k l => st_ne (by simp)
  have hk := h.k0
  refine ⟨fun i j => Q2_comm hne (T_mem τ i).1 (T_mem τ j).1, fun i j => Q2_comm hne (T_mem (w := w) τ i).2 (T_mem (w := w) τ j).2, ?_, ?_, h.deg, h1, h2, h3,
    mm_pos hb N D, (mm_e hb N D).2, ?_, ?_⟩
  · rintro (β | x)
    · exact ⟨p β, mem_insert_self _ _⟩
    · exact ⟨x, mem_singleton_self x⟩
  · rintro (β | x)
    · exact card_le_two
    · show ({x} : Finset Λ).card ≤ 2; rw [card_singleton]; norm_num
  · have : (1 : ℝ) ≤ D := by exact_mod_cast h.D1
    linarith
  · rintro (β | x)
    · refine ⟨(∑ k, |g k|) * (2 * q ^ 2), by linarith [h.g1], ?_, Or.inl rfl⟩
      have hw := ((W_hh (A₀ := A₀) (r := q) (V := {p β, q' β}) g (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _)) (h.d1 β)).smul (s β : ℂ)).neg
      refine hw.mono (subset_refl _) (fun _ h => h) (mul_le_of_le_one_left ?_ ?_)
      · exact mul_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      · rw [Complex.norm_real, Real.norm_eq_abs]; exact h.s1 β
    · have hw := (W_sig (A₀ := A₀) p q' d w h.k1 x).smul (τ : ℂ)
      have h5 : 0 ≤ ‖vsum p q' d x‖ * κ₁ := mul_nonneg (norm_nonneg _) hk.le
      refine ⟨‖vsum p q' d x‖ * κ₁, ?_, hw.mono (subset_refl _) (fun _ h => h) (mul_le_of_le_one_left h5 (by rwa [Complex.norm_real, Real.norm_eq_abs])),
        Or.inr ⟨rfl, x, mem_singleton_self x, by linarith [h4 x]⟩⟩
      have := mul_le_mul_of_nonneg_right (h.v1 x) hk.le
      linarith [h.v2]

/-- The symbols of the derivative: with sources (`Y`) and without (`Y0`), and the conjugation of their difference. -/
theorem sym_diff [Nonempty Λ] (hs : Sl ω c0 ri b q) (h : Sm p q' s d g w b q κ₁ v₀ D) {η : ℝ} (hη : 0 < η) {τ : ℝ} (hτ : |τ| ≤ 1) {Y0 : Mat (Λ ×ₗ A₀)}
    (hY0 : TR ω c0 ((∑ x, sig p q' d w x) * NormedSpace.exp (Kin p q' s d g)) = Y0 * TR ω c0 (NormedSpace.exp (Kin p q' s d g))) :
    ∃ Y, TR ω c0 ((∑ x, sig p q' d w x) * NormedSpace.exp (Kin p q' s d g + (τ : ℂ) • ∑ x, sig p q' d w x))
        = Y * TR ω c0 (NormedSpace.exp (Kin p q' s d g + (τ : ℂ) • ∑ x, sig p q' d w x)) ∧
      ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 → ‖NormedSpace.exp ((θ : ℂ) • Y0) * (Y - Y0) * NormedSpace.exp (-((θ : ℂ) • Y0))‖ ≤ 2 * (CC b κ₁ N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + η)) := by
  have hb := hs.b1
  have hk := h.k0
  have hm := mm_pos hb N D
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := exists_u h hη hb
  have hC := Cl_T (A₀ := A₀) h hb u1 u2 u3 u4 hτ
  have hsm := (mm_eq hb N D).le
  set K' := (b ^ 4) ^ N * Real.exp 1 * 4 ^ D with hK'
  have hK0 : 0 < K' := by positivity
  choose T t1 t2 t3 using fun x => insert_bound hs hC hsm ((W_sig (A₀ := A₀) p q' d w h.k1 x).mono (p' := Even) (subset_refl _) (fun n hn => (show n = 2 from hn) ▸ even_two) (le_refl _))
  rw [sum_T1] at t1
  rw [sum_T2] at t2
  -- `Y0` is the sum of the second components
  have hR : ∃ R, R * TR ω c0 (NormedSpace.exp (Kin (A₀ := A₀) p q' s d g)) = 1 := by
    obtain ⟨R, hR⟩ := Gm_inv hs hC hsm univ
    refine ⟨R.2, ?_⟩
    have := congrArg Prod.snd hR
    rw [← sum_T2]
    have e : (R * Gm ω c0 (T1 p q' s d g w τ) (T2 p q' s d g) 1 univ).2 = R.2 * TR ω c0 (1 * NormedSpace.exp (∑ i, T2 p q' s d g i)) := rfl
    rw [e, one_mul] at this; exact this
  obtain ⟨R, hR⟩ := hR
  have hR' := mul_eq_one_comm.1 hR
  have hY0' : Y0 = ∑ x, (T x).2 := by
    have h1 : Y0 * TR ω c0 (NormedSpace.exp (Kin p q' s d g)) = (∑ x, (T x).2) * TR ω c0 (NormedSpace.exp (Kin p q' s d g)) := by
      rw [← hY0, sum_mul, TR_sum, sum_mul]; exact sum_congr rfl fun x _ => t2 x
    calc Y0 = Y0 * TR ω c0 (NormedSpace.exp (Kin p q' s d g)) * R := by rw [mul_assoc, hR', mul_one]
      _ = _ := by rw [h1, mul_assoc, hR', mul_one]
  refine ⟨∑ x, (T x).1, by rw [sum_mul, TR_sum, sum_mul]; exact sum_congr rfl fun x _ => t1 x, fun θ θ0 θ1 => ?_⟩
  unfold Bd at t3
  choose ι iF Z t t' n e l1 l2 l3 l4 l5 l6 l7 using t3
  have n0 : ∀ x i, 0 ≤ n x i := fun x i => le_trans (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (l3 x i).1
  have hcx : ∀ x, 0 ≤ ‖vsum p q' d x‖ * κ₁ * K' := fun x => mul_nonneg (mul_nonneg (norm_nonneg _) hk.le) hK0.le
  have hy : ∀ i : Σ x, ι x, Loc (Z i.1 i.2) ((θ : ℂ) • t' i.1 i.2) := fun i => ((l1 i.1 i.2).2).smul _
  have v00 : 0 ≤ v₀ := (norm_nonneg _).trans (h.v1 (Classical.arbitrary Λ))
  have hν : ∀ z, ∑ i : Σ x, ι x, (if z ∈ Z i.1 i.2 then ‖(θ : ℂ) • t' i.1 i.2‖ * ex (Z i.1 i.2) else 0) ≤ 4 * (v₀ * κ₁ * K') := fun z => by
    rw [Fintype.sum_sigma]
    have h1 : ∀ x, ∑ i, (if z ∈ Z x i then ‖(θ : ℂ) • t' x i‖ * ex (Z x i) else 0) ≤ v₀ * κ₁ * K' * u (some z) x := fun x => by
      calc _ ≤ ∑ i, e x (some z) i := sum_le_sum fun i _ => by
            split_ifs with hz
            · refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) (((l3 x i).2.1).trans (l4 x i z hz))
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg θ0]; exact mul_le_of_le_one_left (norm_nonneg _) θ1
            · exact l5 x _ i
        _ ≤ _ := l7 x (some z)
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h.v1 x) hk.le) hK0.le) (u1 _ x).le
    calc _ ≤ ∑ x, v₀ * κ₁ * K' * u (some z) x := sum_le_sum fun x _ => h1 x
      _ ≤ v₀ * κ₁ * K' * 4 := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (u6 z) (mul_nonneg (mul_nonneg v00 hk.le) hK0.le)
      _ = _ := by ring
  have hQF : QF 1 (∑ x, (T x).1 - Y0) (CC b κ₁ N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + η)) := by
    refine ⟨Σ x, ι x, inferInstance, fun i => Z i.1 i.2, fun i => t i.1 i.2 - t' i.1 i.2, fun i => (l1 i.1 i.2).1.sub (l1 i.1 i.2).2, ?_, ?_⟩
    · rw [hY0', Fintype.sum_sigma, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      have a1 : (T x).1 = ∑ i, t x i := congrArg Prod.fst (l2 x)
      have a2 : (T x).2 = ∑ i, t' x i := congrArg Prod.snd (l2 x)
      show (T x).1 - (T x).2 = ∑ i, (t x i - t' x i)
      rw [sum_sub_distrib, a1, a2]
    · rw [Fintype.sum_sigma]
      calc _ ≤ ∑ x, ‖vsum p q' d x‖ * κ₁ * K' * u none x := sum_le_sum fun x _ => (sum_le_sum fun i _ => by
            have h9 := (l3 x i).2.2
            show ‖t x i - t' x i‖ * Real.exp (1 * ((Z x i).card : ℝ)) ≤ e x none i
            rw [one_mul]; exact h9).trans (l7 x none)
        _ = K' * ∑ x, ‖vsum p q' d x‖ * κ₁ * u none x := by rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
        _ ≤ K' * (4 * κ₁ ^ 2 / mm b N D * ∑ x, (‖vsum p q' d x‖ ^ 2 + η)) := mul_le_mul_of_nonneg_left u5 hK0.le
        _ = _ := by unfold CC; rw [← hK']; ring
  have hexp : (θ : ℂ) • Y0 = ∑ i : Σ x, ι x, (θ : ℂ) • t' i.1 i.2 := by
    rw [hY0', smul_sum, Fintype.sum_sigma]
    refine sum_congr rfl fun x _ => ?_
    have a2 : (T x).2 = ∑ i, t' x i := congrArg Prod.snd (l2 x)
    show (θ : ℂ) • (T x).2 = ∑ i, (θ : ℂ) • t' x i
    rw [a2, smul_sum]
  rw [hexp]
  refine conj_bound hy hν (by positivity) ?_ hQF
  have h2 := (mm_e hb N D).1
  have h3 := h.v2
  rw [← hK'] at h2
  have e1 : (0 : ℝ) < Real.exp 1 := Real.exp_pos _
  calc 4 * Real.exp 1 * (4 * (v₀ * κ₁ * K')) = 8 * Real.exp 1 * (2 * v₀ * κ₁) * K' := by ring
    _ ≤ 8 * Real.exp 1 * mm b N D * K' := by gcongr
    _ ≤ 1 := h2
end flow
end EF
