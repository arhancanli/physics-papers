/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Statement
import HardCore.Final

/-!
# The theorem in the notation of `Statement.lean`

`flip`: exchange of occupied and empty sites; it maps ground states of `N` bosons to ground states of `L³ - N` bosons (`IsGround.flip`) and lowers the
condensate only if `N < L³/2` (`cond_flip`). `half`: densities at most 1/2; a ground state in the
sense of `IsGround` is, up to a phase, the nonnegative ground state of `Unique.lean`. `condensation`, `dilute`, `everyDensity`: the theorems.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace

namespace HardCore
open BoseHubbard

section flip
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exchange of occupied and empty sites. -/
def flip (f : Finset V → ℂ) : Finset V → ℂ := fun s => f sᶜ
theorem flip_flip (f : Finset V → ℂ) : flip (flip f) = f := funext fun s => by rw [flip, flip, compl_compl]
theorem ip_flip (f g : Finset V → ℂ) : ip (flip f) (flip g) = ip f g :=
  Equiv.sum_comp (Function.Involutive.toPerm (compl : Finset V → Finset V) compl_involutive) fun s => conj (f s) * g s
theorem has_flip {N : ℕ} {f : Finset V → ℂ} (hf : Has N f) : Has (Fintype.card V - N) (flip f) := fun s hs => by
  have h1 := hf _ hs
  rw [card_compl] at h1
  have := card_le_univ s
  omega
theorem hop_flip {x y : V} (hxy : x ≠ y) (f : Finset V → ℂ) (s : Finset V) : cre x (ann y (flip f)) s = cre y (ann x f) sᶜ := by
  simp only [cre, ann, flip, mem_compl, mem_erase]
  by_cases hx : x ∈ s
  · by_cases hy : y ∈ s
    · simp [hx, hy, hxy.symm]
    · have e : (insert y (s.erase x))ᶜ = insert x (sᶜ.erase y) := by
        ext z; simp only [mem_compl, mem_insert, mem_erase]
        by_cases h1 : z = x
        · subst h1; simp [hxy]
        · by_cases h2 : z = y
          · subst h2; simp [h1]
          · simp [h1, h2]
      simp [hx, hy, e]
  · simp [hx, hxy]

/-- `⟨a*_x a_x⟩` summed over `x` is the number of bosons. -/
theorem num_total {N : ℕ} {f : Finset V → ℂ} (hf : Has N f) (h1 : ip f f = 1) : ∑ x, ip f (cre x (ann x f)) = N := by
  have e : ∀ x s, cre x (ann x f) s = if x ∈ s then f s else 0 := fun x s => by
    simp only [cre, ann]
    split_ifs with h h'
    · exact absurd h' (notMem_erase x s)
    · rw [insert_erase h]
    · rfl
  simp only [ip, e]
  rw [sum_comm]
  have e2 : ∀ s, ∑ x, conj (f s) * (if x ∈ s then f s else 0) = (N : ℂ) * (conj (f s) * f s) := fun s => by
    by_cases h : f s = 0
    · simp [h]
    · simp only [mul_ite, mul_zero]
      rw [← sum_filter, sum_const, nsmul_eq_mul, ← hf s h]; simp
  simp only [e2]
  rw [← mul_sum]
  exact (congrArg _ h1).trans (mul_one _)
end flip

variable {L : ℕ} [NeZero L]

theorem nbr_symm (x y : Site L) : Nbr x y ↔ Nbr y x := by
  unfold Nbr; exact exists_congr fun j => Or.comm
theorem nbr_ne (hL : 3 ≤ L) {x y : Site L} (h : Nbr x y) : x ≠ y := by
  rintro rfl
  obtain ⟨j, h | h⟩ := h <;> exact ev_ne hL j (by simpa [ev] using h.symm)

theorem ham_flip (hL : 3 ≤ L) (f : Finset (Site L) → ℂ) : Ham (flip f) = flip (Ham f) := funext fun s => by
  rw [flip, Ham, Ham]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases h : Nbr x y
  · rw [if_pos h, if_pos ((nbr_symm x y).mp h), hop_flip (nbr_ne hL h)]
  · rw [if_neg h, if_neg fun h' => h ((nbr_symm y x).mp h')]

theorem card_site : Fintype.card (Site L) = L ^ 3 := card_tor

theorem IsGround.flip (hL : 3 ≤ L) {N : ℕ} (hN : N ≤ L ^ 3) {ψ : Finset (Site L) → ℂ} (h : IsGround N ψ) : IsGround (L ^ 3 - N) (flip ψ) where
  has := by have := has_flip h.has; rwa [card_site] at this
  norm := by rw [ip_flip]; exact h.norm
  least f hf h1 := by
    have h2 := has_flip hf
    rw [card_site, Nat.sub_sub_self hN] at h2
    have h3 := h.least (HardCore.flip f) h2 (by rw [ip_flip]; exact h1)
    rw [ham_flip hL, ip_flip] at h3
    rw [ham_flip hL, ip_flip]; exact h3

theorem Lp3 : (0 : ℝ) < (L : ℝ) ^ 3 := pow_pos Lpos 3

theorem cond_flip {N : ℕ} (hN : N ≤ L ^ 3) {ψ : Finset (Site L) → ℂ} (h1 : Has N ψ) (h2 : ip ψ ψ = 1) :
    cond ψ = cond (flip ψ) + (2 * N - (L : ℝ) ^ 3) / ((L : ℝ) ^ 3) ^ 2 := by
  have a := num_total h1 h2
  have b := num_total (has_flip h1) (by rw [ip_flip]; exact h2)
  rw [card_site] at b
  have split : ∀ f : Finset (Site L) → ℂ, ∑ x, ∑ y, ip f (cre x (ann y f)) = ∑ x, ip f (cre x (ann x f)) + ∑ x, ∑ y ∈ univ.erase x, ip f (cre x (ann y f)) :=
    fun f => by rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => (add_sum_erase _ _ (mem_univ x)).symm
  have off : ∑ x, ∑ y ∈ univ.erase x, ip (flip ψ) (cre x (ann y (flip ψ))) = ∑ x, ∑ y ∈ univ.erase x, ip ψ (cre x (ann y ψ)) := by
    have e : ∀ f : Finset (Site L) → ℂ, ∑ x, ∑ y ∈ univ.erase x, ip f (cre x (ann y f)) = ∑ x, ∑ y, if x ≠ y then ip f (cre x (ann y f)) else 0 := fun f => by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter]; congr 1; ext y; simp [eq_comm]
    rw [e, e, sum_comm]
    refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
    by_cases hxy : x = y
    · subst hxy; simp
    · rw [if_pos hxy, if_pos (Ne.symm hxy), ← ip_flip ψ]
      congr 1; exact funext fun s => hop_flip hxy ψ s
  have c : (∑ x, ∑ y, ip ψ (cre x (ann y ψ))).re = (∑ x, ∑ y, ip (flip ψ) (cre x (ann y (flip ψ)))).re + (2 * N - (L : ℝ) ^ 3) := by
    rw [split ψ, split (flip ψ), a, b, off, Complex.add_re, Complex.add_re, Complex.natCast_re, Complex.natCast_re, Nat.cast_sub hN]
    push_cast; ring
  rw [cond, cond, c, add_div]

/-! ### The bridge to the library -/

/-- The state as a vector. -/
noncomputable def vec (f : Finset (Site L) → ℂ) : Hc (Tor 3 L) := WithLp.toLp 2 f
theorem ip_vec (f g : Finset (Site L) → ℂ) : ip f g = ⟪vec f, vec g⟫_ℂ := (hc_inner (vec f) (vec g)).symm
theorem hop_vec (x y : Site L) (f : Finset (Site L) → ℂ) : vec (cre x (ann y f)) = dB x (cB y (vec f)) := rfl

theorem tn_nbr (hL : 3 ≤ L) (x y : Site L) [Decidable (Nbr x y)] : ((tn x y : ℕ) : ℂ) = if Nbr x y then 1 else 0 := by
  have h1 : ∀ (x : Site L) j, tn x (x + ev j) = 1 := fun x j => by
    rw [tn, sum_eq_single j]
    · rw [if_pos rfl, if_neg fun h => ev_add_ne hL j j (by rw [add_assoc] at h; simpa using h.symm)]
    · intro i _ hi
      rw [if_neg fun h => hi (ev_inj hL (add_left_cancel h)).symm, if_neg fun h => ev_add_ne hL j i (by rw [add_assoc] at h; simpa using h.symm), add_zero]
    · simp
  have h2 : ∀ x y : Site L, tn x y = tn y x := fun x y => sum_congr rfl fun j _ => add_comm _ _
  split_ifs with h
  · obtain ⟨j, h | h⟩ := h
    · subst h; exact_mod_cast h1 x j
    · subst h; rw [h2]; exact_mod_cast h1 y j
  · rw [Nat.cast_eq_zero]
    exact sum_eq_zero fun j _ => by rw [if_neg (c := y = x + ev j) fun h' => h ⟨j, Or.inl h'⟩, if_neg (c := x = y + ev j) fun h' => h ⟨j, Or.inr h'⟩, add_zero]

theorem ham_vec (hL : 3 ≤ L) (f : Finset (Site L) → ℂ) : vec (Ham f) = (xy hL).H (vec f) := hc_ext fun s => by
  classical
  rw [HB.H_ap, PiLp.neg_apply]
  show Ham f s = _
  rw [Ham]
  congr 1
  simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [xy_t, Complex.ofReal_natCast, tn_nbr hL]
  show _ = _ * cre x (ann y f) s
  split_ifs <;> simp

/-- **Every ground state, densities at most 1/2.** -/
theorem half (hL : 3 ≤ L) {N : ℕ} (h1 : 1 ≤ N) (hr : (N : ℝ) / (L : ℝ) ^ 3 ≤ 1 / 2) (hR : 10 ^ 10 ≤ (L : ℝ) ^ 2 * (N / (L : ℝ) ^ 3))
    {ψ : Finset (Site L) → ℂ} (h : IsGround N ψ) : 1 / 100 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) ≤ cond ψ := by
  haveI : Nonempty (Tor 3 L) := ⟨0⟩
  have hV : Vol 3 L = (L : ℝ) ^ 3 := Vol_eq
  have hN : N ≤ Fintype.card (Tor 3 L) := by
    rw [div_le_iff₀ Lp3] at hr
    have : (N : ℝ) ≤ (L : ℝ) ^ 3 := by have := Lp3 (L := L); linarith
    rw [card_tor]; exact_mod_cast this
  obtain ⟨φ, -, -, -, -, hφ, -⟩ := (xy hL).limit hN
  have m : vec ψ ∈ hs (Tor 3 L) N := fun s hs => by_contra fun h0 => hs (h.has s h0)
  have n : ‖vec ψ‖ = 1 := by
    have := h.norm
    rw [ip_vec, hc_self] at this
    have h2 : ‖vec ψ‖ ^ 2 = 1 := by exact_mod_cast this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  have e : en (xy hL).H (vec ψ) ≤ (xy hL).E N := by
    have h2 := h.least (fun s => φ s) (fun s hs => by_contra fun h0 => hs (hφ.mem s h0)) (by
      rw [ip_vec]; show ⟪φ, φ⟫_ℂ = 1; rw [hc_self, hφ.norm]; norm_num)
    rw [ip_vec, ip_vec, ham_vec hL, ham_vec hL] at h2
    have h3 : en (xy hL).H φ = (xy hL).E N := by rw [en_eig hφ.eig, hφ.norm]; ring
    rw [← h3]; exact h2
  have eg : (xy hL).H (vec ψ) = ((xy hL).E N : ℂ) • vec ψ := ((xy hL).inv N).eig_of_min ((xy hL).E_le hN) m (by rw [n]; linarith)
  obtain ⟨r, hr1, hr2⟩ := (xy hL).gs_phase hN hφ m n eg
  have r1 : conj r * r = 1 := by rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hr1]; norm_num
  have c : cond ψ = ga φ 0 / Vol 3 L := by
    have h2 : (∑ x, ∑ y, ip ψ (cre x (ann y ψ))).re = Vol 3 L * ga φ 0 := by
      rw [ga_zero hN hφ, Complex.re_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [Complex.re_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [ip_vec, hop_vec, ← hadj', hr2, map_smul, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, r1, one_mul]
    rw [cond, h2, ← hV]
    have := (Vol_pos (d := 3) (L := L)).ne'
    field_simp
  rw [c, ← hV]
  rw [← hV] at hr hR
  exact half_bound hN hφ h1 hr hR

/-- **Condensation of hard-core bosons at every density, with an explicit size of the box.** For all `L` and `N` with
`L² ρ (1 - ρ) ≥ 10¹⁰`, `ρ = N / L³`, every ground state of `N` hard-core bosons on the torus `(ℤ/L)³` satisfies
`V⁻² ∑ x, ∑ y, ⟨a*_x a_y⟩ ≥ (1/100) ρ (1 - ρ)`. -/
theorem condensation (L : ℕ) [NeZero L] (N : ℕ) (hR : 10 ^ 10 ≤ (L : ℝ) ^ 2 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)))
    (ψ : Finset (Site L) → ℂ) (h : IsGround N ψ) : 1 / 100 * ((N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3)) ≤ cond ψ := by
  have hV := Lp3 (L := L)
  have hL0 : (0 : ℝ) < L := Lpos
  set ρ := (N : ℝ) / (L : ℝ) ^ 3 with hρ
  have h0 : 0 < ρ * (1 - ρ) := by
    by_contra hc
    have := mul_nonneg (sq_nonneg (L : ℝ)) (neg_nonneg.mpr (not_lt.mp hc))
    linarith
  have hρ0 : 0 ≤ ρ := by positivity
  have hρ1 : 0 < ρ := lt_of_le_of_ne hρ0 fun h => by rw [← h] at h0; simp at h0
  have hρ2 : ρ < 1 := by nlinarith
  have hL : 3 ≤ L := by
    by_contra hc
    have h3 : (L : ℝ) ≤ 2 := by exact_mod_cast (by omega : L ≤ 2)
    nlinarith [sq_nonneg (ρ - 1 / 2)]
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr fun h => by rw [hρ, h] at hρ1; simp at hρ1
  have hN2 : N ≤ L ^ 3 := by rw [hρ, div_lt_one hV] at hρ2; exact_mod_cast hρ2.le
  have hN3 : N < L ^ 3 := by rw [hρ, div_lt_one hV] at hρ2; exact_mod_cast hρ2
  have hL2 : 0 ≤ (L : ℝ) ^ 2 := sq_nonneg _
  rcases le_total ρ (1 / 2) with hr | hr
  · refine half hL hN1 hr (hR.trans (mul_le_mul_of_nonneg_left ?_ hL2)) h
    nlinarith
  · have e : ((L ^ 3 - N : ℕ) : ℝ) / (L : ℝ) ^ 3 = 1 - ρ := by rw [Nat.cast_sub hN2]; push_cast; rw [sub_div, div_self hV.ne']
    have h2 := half hL (N := L ^ 3 - N) (by omega) (by rw [e]; linarith) (by
      rw [e]; refine hR.trans (mul_le_mul_of_nonneg_left ?_ hL2); nlinarith) (h.flip hL hN2)
    rw [e, sub_sub_cancel, mul_comm (1 - ρ)] at h2
    refine h2.trans ?_
    rw [cond_flip hN2 h.has h.norm]
    refine le_add_of_nonneg_right (div_nonneg ?_ (sq_nonneg _))
    rw [hρ, le_div_iff₀ hV] at hr; linarith

/-- **Small densities.** For `2 · 10¹⁰ L ≤ N ≤ L³/2` the density of the condensate is at least `ρ/200`. -/
theorem dilute (L : ℕ) [NeZero L] (N : ℕ) (h1 : 2 * 10 ^ 10 * L ≤ N) (h2 : 2 * N ≤ L ^ 3) (ψ : Finset (Site L) → ℂ) (h : IsGround N ψ) :
    1 / 200 * ((N : ℝ) / (L : ℝ) ^ 3) ≤ cond ψ := by
  have hV := Lp3 (L := L)
  have hL0 : (0 : ℝ) < L := Lpos
  have h1' : 2 * 10 ^ 10 * (L : ℝ) ≤ N := by exact_mod_cast h1
  have h2' : 2 * (N : ℝ) ≤ (L : ℝ) ^ 3 := by exact_mod_cast h2
  have h3 : (N : ℝ) / (L : ℝ) ^ 3 ≤ 1 / 2 := by rw [div_le_iff₀ hV]; linarith
  have h0 : 0 ≤ (N : ℝ) / (L : ℝ) ^ 3 := by positivity
  have h4 : (N : ℝ) / (L : ℝ) ^ 3 * (1 / 2) ≤ (N : ℝ) / (L : ℝ) ^ 3 * (1 - N / (L : ℝ) ^ 3) := mul_le_mul_of_nonneg_left (by linarith) h0
  refine le_trans ?_ (condensation L N ?_ ψ h)
  · linarith
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))
    rw [show (L : ℝ) ^ 2 * (N / (L : ℝ) ^ 3 * (1 / 2)) = N / (2 * L) by field_simp, le_div_iff₀ (by positivity)]
    linarith

/-- The statement of `Statement.lean`, with `c = 1/100`. -/
theorem everyDensity : EveryDensity (1 / 100) := fun δ hδ => by
  refine ⟨⌈10 ^ 10 / δ⌉₊, fun L _ hL N hN ψ h => condensation L N ?_ ψ h⟩
  have h1 : 10 ^ 10 / δ ≤ L := (Nat.le_ceil _).trans (by exact_mod_cast hL)
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.one_le
  have h2 : (L : ℝ) ≤ (L : ℝ) ^ 2 := by nlinarith
  rw [div_le_iff₀ hδ] at h1
  exact h1.trans (mul_le_mul h2 hN hδ.le (sq_nonneg _))
end HardCore
