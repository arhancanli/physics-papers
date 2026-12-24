/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Electrons.AllSources

/-!
# Averages over the operators of one block, without tensor products

`scalar`: a matrix that commutes with all letters is a number.  `kraus`: for a projection `p ≠ 0` of the block `x` there are finitely many operators `K_s` of the block `x` with `∑ K_s* p K_s = c`, `c > 0`.
The average over one mode, `X ↦ nXn + (1-n)X(1-n) + a*Xa + aXa*`, commutes with `a` and `a*` for EVERY `X`.
-/

open Matrix Finset
open scoped ComplexConjugate Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

section scal
variable {I : Type} [Fintype I] [LinearOrder I]

theorem aM (i : I) (M : Mat I) (ξ η : Finset I) : (a i * M) ξ η = if i ∈ ξ then 0 else (-1) ^ (ξ.filter (· < i)).card * M (insert i ξ) η := a_act i (fun ζ => M ζ η) ξ
theorem a_ent (i : I) (ξ η : Finset I) : (a i : Mat I) ξ η = if i ∈ ξ then 0 else (-1) ^ (ξ.filter (· < i)).card * (if insert i ξ = η then 1 else 0) := by
  have := aM i 1 ξ η; rwa [mul_one, one_apply] at this
theorem Ma (i : I) (M : Mat I) (ξ η : Finset I) : (M * a i) ξ η = if i ∈ η then M ξ (η.erase i) * (-1) ^ ((η.erase i).filter (· < i)).card else 0 := by
  rw [mul_apply]
  split_ifs with h
  · rw [sum_eq_single (η.erase i)]
    · rw [a_ent, ite_eq_right (notMem_erase i η), ite_eq_left (insert_erase h), mul_one]
    · intro ζ _ hζ
      rw [a_ent]
      split_ifs with h1 h2
      · rw [mul_zero]
      · exact absurd (by rw [← h2, erase_insert h1]) hζ
      · rw [mul_zero, mul_zero]
    · intro h'; exact absurd (mem_univ _) h'
  · refine sum_eq_zero fun ζ _ => ?_
    rw [a_ent]
    split_ifs with h1 h2
    · rw [mul_zero]
    · exact absurd (h2 ▸ mem_insert_self i ζ) h
    · rw [mul_zero, mul_zero]

theorem sgn_ne (n : ℕ) : ((-1 : ℂ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; norm_num

/-- What a commuting matrix does with one more particle. -/
theorem comm_ins {M : Mat I} {i : I} (h : Commute M (a i)) {ξ : Finset I} (hi : i ∉ ξ) (η : Finset I) :
    M (insert i ξ) η = if i ∈ η then (-1) ^ (ξ.filter (· < i)).card * (M ξ (η.erase i) * (-1) ^ ((η.erase i).filter (· < i)).card) else 0 := by
  have h1 := congrFun (congrFun h.eq ξ) η
  rw [aM, Ma, ite_eq_right hi] at h1
  have h2 := congrArg (fun z => (-1 : ℂ) ^ (ξ.filter (· < i)).card * z) h1
  simp only [← mul_assoc, sgn_ne, one_mul] at h2
  rw [← h2]
  split_ifs
  · ring
  · rw [mul_zero]

/-- **A matrix that commutes with all letters is a number.** -/
theorem scalar {M : Mat I} (h : ∀ i, Commute M (a i) ∧ Commute M (a i)ᴴ) : M = (M ∅ ∅) • (1 : Mat I) := by
  have h' : ∀ i, Commute Mᴴ (a i) := fun i => by
    have := congrArg conjTranspose (h i).2.eq
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose] at this; exact this.symm
  have h0 : ∀ η : Finset I, η ≠ ∅ → M ∅ η = 0 := fun η hη => by
    obtain ⟨i, hi⟩ := nonempty_iff_ne_empty.2 hη
    have h1 := comm_ins (h' i) (notMem_erase i η) ∅
    rw [insert_erase hi, ite_eq_right (notMem_empty i), conjTranspose_apply] at h1
    exact star_eq_zero.1 h1
  have key : ∀ ξ η : Finset I, M ξ η = if ξ = η then M ∅ ∅ else 0 := fun ξ => by
    induction ξ using Finset.induction_on with
    | empty => intro η; split_ifs with e; exacts [by rw [← e], h0 η (Ne.symm e)]
    | insert i ξ hi ih =>
      intro η
      rw [comm_ins (h i).1 hi, ih]
      by_cases hη : i ∈ η
      · rw [ite_eq_left hη]
        by_cases e : ξ = η.erase i
        · rw [ite_eq_left e, ite_eq_left (by rw [e, insert_erase hη]), ← e]
          rw [mul_left_comm, sgn_ne, mul_one]
        · rw [ite_eq_right e, ite_eq_right fun e' : insert i ξ = η => e (by rw [← e', erase_insert hi]), zero_mul, mul_zero]
      · rw [ite_eq_right hη, ite_eq_right fun e' : insert i ξ = η => hη (e' ▸ mem_insert_self i ξ)]
  ext ξ η
  rw [key, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
end scal

section one
variable {n : Type} [Fintype n] [DecidableEq n]

/-- The sum over the four matrix units of one mode. -/
def Ph (a X : Matrix n n ℂ) : Matrix n n ℂ := (aᴴ * a) * X * (aᴴ * a) + (a * aᴴ) * X * (a * aᴴ) + aᴴ * X * a + a * X * aᴴ

variable {a : Matrix n n ℂ} (h0 : a * a = 0) (h1 : a * aᴴ + aᴴ * a = 1)
include h0 h1

theorem car3 : a * aᴴ * a = a := by
  have := congrArg (· * a) h1; simp only [add_mul, one_mul] at this; rwa [mul_assoc aᴴ, h0, mul_zero, add_zero] at this
theorem car4 : aᴴ * a * aᴴ = aᴴ := by have := congrArg conjTranspose (car3 h0 h1); simpa [conjTranspose_mul, mul_assoc] using this

theorem Ph_comm (X : Matrix n n ℂ) : Commute (Ph a X) a ∧ Commute (Ph a X) aᴴ := by
  have h0' : aᴴ * aᴴ = 0 := by have := congrArg conjTranspose h0; simpa [conjTranspose_mul] using this
  have h3 := car3 h0 h1
  have h4 := car4 h0 h1
  constructor
  · show Ph a X * a = a * Ph a X
    have l : Ph a X * a = (aᴴ * a) * X * aᴴ * (a * a) + (a * aᴴ) * X * (a * aᴴ * a) + aᴴ * X * (a * a) + a * X * (aᴴ * a) := by unfold Ph; noncomm_ring
    have r : a * Ph a X = (a * aᴴ * a) * X * (aᴴ * a) + (a * a) * aᴴ * X * (a * aᴴ) + a * aᴴ * X * a + (a * a) * X * aᴴ := by unfold Ph; noncomm_ring
    rw [l, r, h0, h3]; simp only [mul_zero, zero_mul, add_zero, zero_add]; abel
  · show Ph a X * aᴴ = aᴴ * Ph a X
    have l : Ph a X * aᴴ = (aᴴ * a) * X * (aᴴ * a * aᴴ) + (a * aᴴ) * X * a * (aᴴ * aᴴ) + aᴴ * X * (a * aᴴ) + a * X * (aᴴ * aᴴ) := by unfold Ph; noncomm_ring
    have r : aᴴ * Ph a X = (aᴴ * aᴴ) * a * X * (aᴴ * a) + (aᴴ * a * aᴴ) * X * (a * aᴴ) + (aᴴ * aᴴ) * X * a + aᴴ * a * X * aᴴ := by unfold Ph; noncomm_ring
    rw [l, r, h0', h4]; simp only [mul_zero, zero_mul, add_zero, zero_add]; abel

theorem Ph_trace (X : Matrix n n ℂ) : trace (Ph a X) = 2 * trace X := by
  have h3 := car3 h0 h1
  have h4 := car4 h0 h1
  unfold Ph
  rw [trace_add, trace_add, trace_add, trace_mul_comm (aᴴ * a * X), trace_mul_comm (a * aᴴ * X), trace_mul_comm (aᴴ * X), trace_mul_comm (a * X), ← trace_add, ← trace_add, ← trace_add]
  have : aᴴ * a * (aᴴ * a * X) + a * aᴴ * (a * aᴴ * X) + a * (aᴴ * X) + aᴴ * (a * X) = (2 : ℂ) • ((a * aᴴ + aᴴ * a) * X) := by
    have e : aᴴ * a * (aᴴ * a * X) + a * aᴴ * (a * aᴴ * X) + a * (aᴴ * X) + aᴴ * (a * X) = (aᴴ * a * aᴴ) * a * X + (a * aᴴ * a) * aᴴ * X + a * aᴴ * X + aᴴ * a * X := by noncomm_ring
    rw [e, h3, h4, two_smul]; noncomm_ring
  rw [this, h1, one_mul, trace_smul, smul_eq_mul]
omit h0 h1

theorem Ph_pres {X G : Matrix n n ℂ} (h : Commute X G) (g1 : G * a = -(a * G)) (g2 : G * aᴴ = -(aᴴ * G)) : Commute (Ph a X) G := by
  have c1 : Commute (aᴴ * a) G := comm_of_anti (by rw [g2, neg_neg]) (by rw [g1, neg_neg])
  have c2 : Commute (a * aᴴ) G := comm_of_anti (by rw [g1, neg_neg]) (by rw [g2, neg_neg])
  have c3 : Commute (aᴴ * X * a) G := comm_of_anti (by rw [mul_assoc, h.eq, ← mul_assoc, ← mul_assoc, g2, neg_mul, neg_neg]) (by rw [g1, neg_neg])
  have c4 : Commute (a * X * aᴴ) G := comm_of_anti (by rw [mul_assoc, h.eq, ← mul_assoc, ← mul_assoc, g1, neg_mul, neg_neg]) (by rw [g2, neg_neg])
  exact ((((c1.mul_left h).mul_left c1).add_left ((c2.mul_left h).mul_left c2)).add_left c3).add_left c4
end one

section kraus
variable {Λ A : Type} [Fintype Λ] [LinearOrder Λ] [Fintype A] [LinearOrder A]

/-- `M = ∑_s K_s* p K_s` with operators `K_s` of the block `x`. -/
def Rp (x : Λ) (p M : Mat (Λ ×ₗ A)) : Prop := ∃ (κ : Type) (_ : Fintype κ) (K : κ → Mat (Λ ×ₗ A)), (∀ s, LocO {x} (K s)) ∧ M = ∑ s, (K s)ᴴ * p * K s

theorem LocO_aH (x : Λ) (α : A) : LocO {x} ((a (toLex (x, α)))ᴴ : Mat (Λ ×ₗ A)) := fun _ _ hd hG => (Loc_letter hG (disjoint_singleton_left.1 hd) α).2.symm

theorem Rp_Ph {x : Λ} {p M : Mat (Λ ×ₗ A)} (h : Rp x p M) (α : A) : Rp x p (Ph (a (toLex (x, α))) M) := by
  obtain ⟨κ, i1, K, h1, h2⟩ := h
  set c : Mat (Λ ×ₗ A) := a (toLex (x, α)) with hc
  refine ⟨κ × Fin 4, inferInstance, fun s => K s.1 * (![cᴴ * c, c * cᴴ, c, cᴴ] : Fin 4 → Mat (Λ ×ₗ A)) s.2, fun s => (h1 s.1).mul ?_, ?_⟩
  · obtain ⟨s, e⟩ := s
    have l1 := LocO_a (Λ := Λ) x α
    have l2 := LocO_aH (Λ := Λ) x α
    fin_cases e
    · exact l2.mul l1
    · exact l1.mul l2
    · exact l1
    · exact l2
  · rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_four, sum_add_distrib]
    unfold Ph
    have key : ∀ X : Mat (Λ ×ₗ A), ∑ s, (K s * X)ᴴ * p * (K s * X) = Xᴴ * M * X := fun X => by
      rw [h2, mul_sum, sum_mul]; exact sum_congr rfl fun s _ => by rw [conjTranspose_mul]; noncomm_ring
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [key, key, key, key]
    simp only [conjTranspose_mul, conjTranspose_conjTranspose]

/-- **The Kraus operators.** -/
theorem kraus (x : Λ) {p : Mat (Λ ×ₗ A)} (hp : Loc {x} p) (pH : pᴴ = p) (pp : p * p = p) (p0 : p ≠ 0) :
    ∃ (κ : Type) (_ : Fintype κ) (K : κ → Mat (Λ ×ₗ A)) (c : ℂ), 0 < c.re ∧ (∀ s, LocO {x} (K s)) ∧ ∑ s, (K s)ᴴ * p * K s = c • 1 := by
  have CAR0 : ∀ i : Λ ×ₗ A, (a i : Mat (Λ ×ₗ A)) * a i = 0 := fun i => neg_self1 (a_a i i)
  have CAR1 : ∀ i : Λ ×ₗ A, (a i : Mat (Λ ×ₗ A)) * (a i)ᴴ + (a i)ᴴ * a i = 1 := fun i => by rw [a_aH, ite_eq_left rfl, sub_add_cancel]
  have t0 : 0 < (trace p).re := by
    have h1 : trace p = trace (pᴴ * p) := by rw [pH, pp]
    have h2 : ‖p‖ ^ 2 ≤ (trace p).re := by rw [h1]; exact norm_sq_le_trace p
    exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 p0) 2) h2
  have key : ∀ S : Finset A, ∃ M, Rp x p M ∧ Loc {x} M ∧ (∀ α ∈ S, Commute M (a (toLex (x, α))) ∧ Commute M (a (toLex (x, α)))ᴴ) ∧ 0 < (trace M).re := fun S => by
    induction S using Finset.induction_on with
    | empty => exact ⟨p, ⟨Unit, inferInstance, fun _ => 1, fun _ => (Loc.one _).toO, by simp⟩, hp, fun α hα => absurd hα (notMem_empty α), t0⟩
    | insert α S hα ih =>
      obtain ⟨M, h1, h2, h3, h4⟩ := ih
      set c : Mat (Λ ×ₗ A) := a (toLex (x, α)) with hc
      refine ⟨Ph c M, Rp_Ph h1 α, ?_, fun β hβ => ?_, ?_⟩
      · refine ⟨fun G hG => ?_, ?_⟩
        · obtain ⟨g1, g2⟩ := hG x (mem_singleton_self x) α
          have g3 := h2.1 G hG
          exact (((((g2.mul_left g1).mul_left g3).mul_left (g2.mul_left g1)).add_left (((g1.mul_left g2).mul_left g3).mul_left (g1.mul_left g2))).add_left ((g2.mul_left g3).mul_left g1)).add_left
            ((g1.mul_left g3).mul_left g2)
        · exact Ph_pres h2.2 (P_a _) (P_aH _)
      · rcases mem_insert.1 hβ with e | e
        · rw [e]; exact Ph_comm (CAR0 _) (CAR1 _) M
        · have hne : (toLex (x, β) : Λ ×ₗ A) ≠ toLex (x, α) := fun e' => hα ((Prod.mk.inj (toLex.injective e')).2 ▸ e)
          refine ⟨Ph_pres (h3 β e).1 (a_a _ _) ?_, Ph_pres (h3 β e).2 ?_ ?_⟩
          · have h := a_aH (toLex (x, β) : Λ ×ₗ A) (toLex (x, α)); rwa [ite_eq_right hne, zero_sub] at h
          · have h := a_aH (toLex (x, α) : Λ ×ₗ A) (toLex (x, β)); rw [ite_eq_right (Ne.symm hne), zero_sub] at h; rw [h, neg_neg]
          · rw [← conjTranspose_mul, a_a, conjTranspose_neg, conjTranspose_mul]
      · rw [Ph_trace (CAR0 _) (CAR1 _)]
        have : ((2 : ℂ) * trace M).re = 2 * (trace M).re := by simp
        rw [this]; linarith
  obtain ⟨M, ⟨κ, i1, K, k1, k2⟩, h2, h3, h4⟩ := key univ
  have h5 : M = (M ∅ ∅) • (1 : Mat (Λ ×ₗ A)) := scalar fun i => by
    obtain ⟨y, β⟩ := i
    by_cases e : y = x
    · rw [e]; exact h3 β (mem_univ _)
    · exact Loc_letter h2 (fun e' => e (mem_singleton.1 e')) β
  refine ⟨κ, i1, K, M ∅ ∅, ?_, k1, k2.symm.trans h5⟩
  rw [h5, trace_smul, trace_one, smul_eq_mul] at h4
  by_contra hneg
  have : (M ∅ ∅ * (Fintype.card (Finset (Λ ×ₗ A)) : ℂ)).re = (M ∅ ∅).re * Fintype.card (Finset (Λ ×ₗ A)) := by rw [← Complex.ofReal_natCast, mul_comm, Complex.re_ofReal_mul, mul_comm]
  rw [this] at h4
  exact absurd h4 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hneg) (Nat.cast_nonneg _)))
end kraus
end EF
