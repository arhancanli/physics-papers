/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Repulsion.Cholesky
import Repulsion.TrialVector
import Repulsion.LowestPair

/-!
# From the sectors to the whole block
`ky i = 6 (number of up electrons) + (number of down electrons)`: 36 sectors.  `sec_fin`: a checked list of rows gives the inequality on its sector; `whole`: all sectors together give
`K + (1/8)(|v₁⟩⟨v₁| + |v₂⟩⟨v₂|) ≥ -567/8` on all 1024 states.
-/

open Matrix Finset GD EF
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace RB
open OpIneq (kf)

def bt (i p : ℕ) : ℕ := if i.testBit p = true then 1 else 0
/-- The sector of a state. -/
def ky (i : ℕ) : ℕ := 6 * (bt i 1 + bt i 3 + bt i 5 + bt i 7 + bt i 9) + (bt i 0 + bt i 2 + bt i 4 + bt i 6 + bt i 8)
def Fk (k : ℕ) : Finset ℕ := (range 1024).filter fun i => ky i = k
def codesOK (k : ℕ) (cs : List ℕ) : Bool := decide cs.Nodup && cs.all (fun c => decide (c < 1024) && decide (ky c = k)) && (List.range 1024).all fun i => !decide (ky i = k) || cs.elem i
theorem codesOK_sound {k : ℕ} {cs : List ℕ} (h : codesOK k cs = true) : cs.Nodup ∧ cs.toFinset = Fk k := by
  unfold codesOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true] at h
  refine ⟨of_decide_eq_true h.1.1, ?_⟩
  ext i
  rw [List.mem_toFinset, Fk, mem_filter, mem_range]
  constructor
  · intro hi
    have := List.all_eq_true.1 h.1.2 i hi
    rw [Bool.and_eq_true] at this
    exact ⟨of_decide_eq_true this.1, of_decide_eq_true this.2⟩
  · rintro ⟨h1, h2⟩
    have := List.all_eq_true.1 h.2 i (List.mem_range.2 h1)
    simp only [h2, decide_true, Bool.not_true, Bool.false_or] at this
    exact List.mem_of_elem_eq_true this
/-- The quadratic form of the certificate on one sector. -/
def secQ (k : ℕ) (x : ℕ → ℝ) : ℝ := (∑ i ∈ Fk k, ∑ j ∈ Fk k, (8 * (Kz i j : ℝ) + vz i * vz j) * x i * x j) + 567 * ∑ i ∈ Fk k, x i ^ 2

theorem Kz_symm {i j : ℕ} (hi : i < 1024) (hj : j < 1024) : Kz i j = Kz j i := by
  have hH : (kk (kf blockV) : Mat Orb5)ᴴ = kk (kf blockV) := blockV_mirror.data.1 _ _ car_a
  have h1 := congrFun (congrFun hH (eS ⟨i, hi⟩)) (eS ⟨j, hj⟩)
  rw [conjTranspose_apply, k_code, k_code] at h1
  have h2 : ((Kz j i : ℤ) : ℂ) = ((Kz i j : ℤ) : ℂ) := by rw [← h1]; simp
  exact_mod_cast h2.symm

theorem Qf_list {β : Type} {f : β → β → ℝ} (x : β → ℝ) : ∀ {t : List β}, (∀ r ∈ t, ∀ s ∈ t, f r s = f s r) → Qf f x t = (t.map fun r => (t.map fun s => f r s * x r * x s).sum).sum
  | [], _ => by simp [Qf]
  | r :: t, hf => by
    have ih := Qf_list x fun r hr s hs => hf r (List.mem_cons_of_mem _ hr) s (List.mem_cons_of_mem _ hs)
    have h1 : (t.map fun s => f r s * x r * x s).sum = x r * (t.map fun s => f r s * x s).sum := by
      rw [sum_mul_list]; congr 1; exact List.map_congr_left fun s _ => by ring
    have h2 : (t.map fun s => f s r * x s * x r).sum = x r * (t.map fun s => f r s * x s).sum := by
      rw [sum_mul_list]; congr 1; exact List.map_congr_left fun s hs => by rw [hf s (List.mem_cons_of_mem _ hs) r List.mem_cons_self]; ring
    simp only [Qf, ih, List.map_cons, List.sum_cons, List.sum_map_add, h1, h2]; ring
theorem sec_fin {T ρ δ : ℤ} (hT : 0 < T) (hρ : 0 ≤ ρ) {t : List Row} {k : ℕ} (h : Good T ρ δ t) (hδ : t.length * ρ ≤ δ) (hc : codesOK k (t.map (·.1)) = true)
    (hv : t.all (fun r => decide (r.2.1 = vz r.1)) = true) (x : ℕ → ℝ) : 0 ≤ secQ k x := by
  obtain ⟨c1, c2⟩ := codesOK_sound hc
  have hv' : ∀ r ∈ t, r.2.1 = vz r.1 := fun r hr => of_decide_eq_true (List.all_eq_true.1 hv r hr)
  have hl : ∀ r ∈ t, r.1 < 1024 := fun r hr => by
    have : r.1 ∈ Fk k := by rw [← c2, List.mem_toFinset]; exact List.mem_map.2 ⟨r, hr, rfl⟩
    exact mem_range.1 (mem_filter.1 this).1
  have h1 := sec_pos hT hρ h hδ fun r => x r.1
  rw [Qf_congr (g := fun r s : Row => 8 * (Kz r.1 s.1 : ℝ) + vz r.1 * vz s.1) _ fun r hr s hs => by rw [hv' r hr, hv' s hs],
    Qf_list _ fun r hr s hs => by rw [Kz_symm (hl r hr) (hl s hs)]; ring] at h1
  have e : ∀ f : ℕ → ℝ, (t.map fun r => f r.1).sum = ∑ i ∈ Fk k, f i := fun f => by
    rw [← c2, List.sum_toFinset f c1, List.map_map]; rfl
  unfold secQ
  rw [← e fun i => x i ^ 2, ← e fun i => ∑ j ∈ Fk k, (8 * (Kz i j : ℝ) + vz i * vz j) * x i * x j]
  simp only [← e]; exact h1

/-! ### All sectors -/
theorem ky_sub : ∀ (i : Fin 1024) (p : Fin 10), i.val.testBit p.val = true → ky i.val = ky (i.val - 2 ^ p.val) + if p.val % 2 = 1 then 6 else 1 := by decide +kernel
theorem ky_lt : ∀ i : Fin 1024, ky i.val < 36 := by decide +kernel
theorem ky_pc : ∀ i : Fin 1024, (ky i.val = 14 → pc i.val = 4) ∧ (ky i.val = 21 → pc i.val = 6) ∧ (ky i.val ≠ 14 → ky i.val ≠ 21 → vz i.val = 0) := by decide +kernel
theorem Hz_sec {p q i j : ℕ} (hi : i < 1024) (hj : j < 1024) (hp : p < 10) (hq : q < 10) (hpq : p % 2 = q % 2) (h : ky i ≠ ky j) : Hz p q i j = 0 := by
  unfold Hz
  by_cases h1 : i.testBit p = true
  · by_cases h2 : j.testBit q = true
    · by_cases h3 : i - 2 ^ p = j - 2 ^ q
      · exact absurd (by rw [ky_sub ⟨i, hi⟩ ⟨p, hp⟩ h1, ky_sub ⟨j, hj⟩ ⟨q, hq⟩ h2]; dsimp only; rw [h3, hpq]) h
      · rw [if_pos h1, if_pos h2, if_neg h3]
    · rw [if_pos h1, if_neg h2]
  · rw [if_neg h1]
theorem hops_ok : hops.all (fun h => decide (h.1 < 10) && decide (h.2.1 < 10) && decide (h.1 % 2 = h.2.1 % 2)) = true := by decide +kernel
theorem Kz_sec {i j : ℕ} (hi : i < 1024) (hj : j < 1024) (h : ky i ≠ ky j) : Kz i j = 0 := by
  unfold Kz
  rw [if_neg fun e => h (by rw [e])]
  have hh := hops_ok
  generalize hops = l at hh ⊢
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hh
    rw [List.foldr_cons, ih hh.2, Hz_sec hi hj hh.1.1.1 hh.1.1.2 hh.1.2 h]; ring
theorem sum_sec (g : ℕ → ℕ → ℝ) (hg : ∀ i < 1024, ∀ j < 1024, ky i ≠ ky j → g i j = 0) : ∑ i ∈ range 1024, ∑ j ∈ range 1024, g i j = ∑ k ∈ range 36, ∑ i ∈ Fk k, ∑ j ∈ Fk k, g i j := by
  rw [← sum_fiberwise_of_maps_to (s := range 1024) (t := range 36) (g := ky) fun i hi => mem_range.2 (ky_lt ⟨i, mem_range.1 hi⟩)]
  refine sum_congr rfl fun k _ => sum_congr rfl fun i hi => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  refine (sum_subset (filter_subset _ _) fun j hj hj' => hg i (mem_range.1 h1) j (mem_range.1 hj) fun e => hj' (mem_filter.2 ⟨hj, by rw [← e, h2]⟩)).symm
theorem sum_sec1 (g : ℕ → ℝ) : ∑ i ∈ range 1024, g i = ∑ k ∈ range 36, ∑ i ∈ Fk k, g i :=
  (sum_fiberwise_of_maps_to (s := range 1024) (t := range 36) (g := ky) (fun i hi => mem_range.2 (ky_lt ⟨i, mem_range.1 hi⟩)) g).symm

/-- The trial vectors. -/
def tv (k : ℕ) : Finset Orb5 → ℂ := Ve fun i => if ky i = k then (vz i : ℚ) else 0
theorem Ve_real (f : ℕ → ℚ) (S : Finset Orb5) : conj (Ve f S) = Ve f S := by unfold Ve; simp
theorem tv_num : (∀ S, tv 14 S ≠ 0 → S.card = 4) ∧ ∀ S, tv 21 S ≠ 0 → S.card = 6 := by
  constructor <;>
  · intro S hS
    obtain ⟨i, rfl⟩ := eS.surjective S
    unfold tv at hS; rw [Ve_eS] at hS
    have h1 : (eS i).card = pc i.val := card_scN i
    rw [h1]
    by_contra h
    refine hS ?_
    rw [if_neg fun e => h ?_]
    · simp
    · first | exact (ky_pc i).1 e | exact (ky_pc i).2.1 e

/-- Real and imaginary parts in the code. -/
def xr (ψ : Finset Orb5 → ℂ) (i : ℕ) : ℝ := (ψ (scN i)).re
def xm (ψ : Finset Orb5 → ℂ) (i : ℕ) : ℝ := (ψ (scN i)).im
theorem norm_re (ψ : Finset Orb5 → ℂ) : (star ψ ⬝ᵥ ψ).re = ∑ i ∈ range 1024, xr ψ i ^ 2 + ∑ i ∈ range 1024, xm ψ i ^ 2 := by
  rw [dotProduct, sum_eS, Complex.re_sum, sum_range, sum_range, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  show (conj (ψ (scN i.val)) * ψ (scN i.val)).re = _
  rw [Complex.mul_re, Complex.conj_re, Complex.conj_im]; unfold xr xm; ring
theorem quad_re (ψ : Finset Orb5 → ℂ) : (star ψ ⬝ᵥ (kk (kf blockV) *ᵥ ψ)).re = ∑ i ∈ range 1024, ∑ j ∈ range 1024, (Kz i j : ℝ) * xr ψ i * xr ψ j + ∑ i ∈ range 1024, ∑ j ∈ range 1024, (Kz i j : ℝ) * xm ψ i * xm ψ j := by
  rw [dotProduct, sum_eS, Complex.re_sum, sum_range, sum_range, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range, sum_range, ← sum_add_distrib, mulVec, dotProduct, sum_eS, mul_sum, Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [k_code]
  show (conj (ψ (scN i.val)) * (((Kz i.val j.val : ℤ) : ℂ) * ψ (scN j.val))).re = _
  have : (((Kz i.val j.val : ℤ) : ℂ)) = ((Kz i.val j.val : ℝ) : ℂ) := by push_cast; rfl
  rw [this, mul_left_comm, Complex.re_ofReal_mul, Complex.mul_re, Complex.conj_re, Complex.conj_im]; unfold xr xm; ring
set_option maxRecDepth 100000 in
theorem tv_dot (k : ℕ) (hk : k ∈ range 36) (ψ : Finset Orb5 → ℂ) : Complex.normSq (star (tv k) ⬝ᵥ ψ) = (∑ i ∈ Fk k, vz i * xr ψ i) ^ 2 + (∑ i ∈ Fk k, vz i * xm ψ i) ^ 2 := by
  have h1 : star (tv k) ⬝ᵥ ψ = ((∑ i ∈ Fk k, vz i * xr ψ i : ℝ) : ℂ) + ((∑ i ∈ Fk k, vz i * xm ψ i : ℝ) : ℂ) * Complex.I := by
    rw [dotProduct, sum_eS, Fk, sum_filter, sum_filter, sum_range, sum_range]; push_cast
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, RCLike.star_def, tv, Ve_real, Ve_eS]
    show _ * ψ (scN i.val) = _
    unfold xr xm
    by_cases h : ky i.val = k
    · simp only [if_pos h]; push_cast
      nth_rewrite 1 [← Complex.re_add_im (ψ (scN i.val))]; ring
    · simp only [if_neg h]; push_cast; simp
  rw [h1, Complex.normSq_add_mul_I]
set_option maxRecDepth 100000 in
/-- **The inequality on the whole block.** -/
theorem whole (H : ∀ k ∈ range 36, ∀ x : ℕ → ℝ, 0 ≤ secQ k x) (ψ : Finset Orb5 → ℂ) :
    (-567 / 8 : ℝ) * (star ψ ⬝ᵥ ψ).re ≤ (star ψ ⬝ᵥ (kk (kf blockV) *ᵥ ψ)).re + 1 / 8 * (Complex.normSq (star (tv 14) ⬝ᵥ ψ) + Complex.normSq (star (tv 21) ⬝ᵥ ψ)) := by
  have one : ∀ x : ℕ → ℝ, 0 ≤ 8 * ∑ i ∈ range 1024, ∑ j ∈ range 1024, (Kz i j : ℝ) * x i * x j + ((∑ i ∈ Fk 14, vz i * x i) ^ 2 + (∑ i ∈ Fk 21, vz i * x i) ^ 2) + 567 * ∑ i ∈ range 1024, x i ^ 2 := fun x => by
    have h1 := sum_nonneg fun k hk => H k hk x
    have h2 : ∀ k, secQ k x = 8 * ∑ i ∈ Fk k, ∑ j ∈ Fk k, (Kz i j : ℝ) * x i * x j + (∑ i ∈ Fk k, vz i * x i) ^ 2 + 567 * ∑ i ∈ Fk k, x i ^ 2 := fun k => by
      unfold secQ; congr 1
      rw [sq, sum_mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    have h3 : ∑ k ∈ range 36, (∑ i ∈ Fk k, vz i * x i) ^ 2 = (∑ i ∈ Fk 14, vz i * x i) ^ 2 + (∑ i ∈ Fk 21, vz i * x i) ^ 2 := by
      have h4 : ∀ k ∈ range 36, k ∉ ({14, 21} : Finset ℕ) → (∑ i ∈ Fk k, vz i * x i) ^ 2 = 0 := fun k _ hk => by
        have h5 : ∀ i ∈ Fk k, vz i * x i = 0 := fun i hi => by
          obtain ⟨a1, a2⟩ := mem_filter.1 hi
          have h6 := (ky_pc ⟨i, mem_range.1 a1⟩).2.2 (fun e => hk (by rw [← a2]; simp [show ky i = 14 from e])) (fun e => hk (by rw [← a2]; simp [show ky i = 21 from e]))
          rw [show vz i = 0 from h6]; simp
        rw [sum_eq_zero h5]; simp
      rw [← sum_subset (s₁ := ({14, 21} : Finset ℕ)) (by decide) h4, sum_pair (by decide)]
    simp only [h2, sum_add_distrib, ← mul_sum] at h1
    rw [h3, ← sum_sec1, ← sum_sec (fun i j => (Kz i j : ℝ) * x i * x j) fun i hi j hj h => by rw [Kz_sec hi hj h]; simp] at h1
    exact h1
  have h1 := one (xr ψ); have h2 := one (xm ψ)
  rw [norm_re, quad_re, tv_dot 14 (by decide), tv_dot 21 (by decide)]
  linarith
end RB
#print axioms RB.whole
#print axioms RB.sec_fin
