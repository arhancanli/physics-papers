import Doped.Collapse
import Doped.Connect

/-!
# A state with the energy of the bosons

`Ph c vac u = ∑ σ, u (holes σ) |σ⟩`. If `u` is the ground state of `Nh` hard-core bosons, `Nh` even, this state has `Ne = 4 V - Nh` electrons and
the energy `t E(Nh)` (`trial`).
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace Pointwise
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

/-- A hop of a hole on the lattice. -/
theorem holes_turn (hL : 3 ≤ L) {σ : Bd L} {v : Site L} {j : Fin 3} (h : bdr σ v ≠ bdr σ (v + step j)) :
    holes (σ + bd v j) = Equiv.swap v (v + step j) • holes σ := by
  have hv := ne_step hL v j
  ext u
  rw [mem_sw, mem_holes, mem_holes, bdr_add, bdr_bd]
  by_cases u1 : u = v
  · subst u1
    rw [Equiv.swap_apply_left, if_pos rfl, if_neg hv, add_zero, zm_add1']
    rcases zm (bdr σ u) with a | a <;> rcases zm (bdr σ (u + step j)) with b | b <;> simp_all
  by_cases u2 : u = v + step j
  · subst u2
    rw [Equiv.swap_apply_right, if_pos rfl, if_neg u1, zero_add, zm_add1']
    rcases zm (bdr σ v) with a | a <;> rcases zm (bdr σ (v + step j)) with b | b <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne u1 u2, if_neg u1, if_neg u2, add_zero, add_zero]

theorem ends_gen (hL : 3 ≤ L) (G : Site L → Site L → ℝ) : ∑ x, ∑ y, (xy hL).t x y * G x y = ∑ v, ∑ j, (G v (v + step j) + G (v + step j) v) := by
  have e1 : ∀ x : Site L, ∑ y, (xy hL).t x y * G x y = ∑ j : Fin 3, (G x (x + ev j) + G x (x - ev j)) := fun x => by
    simp only [xy_t]; exact sum_tn x fun y => G x y
  simp only [e1, sum_add_distrib]
  congr 1
  rw [sum_comm]; conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight (ev j : Site L))]
  exact sum_congr rfl fun v _ => by rw [Equiv.coe_addRight, add_sub_cancel_right]; rfl

/-- The eigenvalue equation of the bosons, configuration by configuration. -/
theorem boson_eig (hL : 3 ≤ L) {N : ℕ} {f : Hc (Tor 3 L)} (h : (xy hL).GS N f) (S : Finset (Site L)) :
    ∑ v : Site L, ∑ j : Fin 3, ((if v ∈ S ∧ v + step j ∉ S then (f (Equiv.swap v (v + step j) • S)).re else 0)
      + (if v + step j ∈ S ∧ v ∉ S then (f (Equiv.swap v (v + step j) • S)).re else 0)) = -((xy hL).E N * (f S).re) := by
  have h1 := ends_gen hL fun x y => if x ∈ S ∧ y ∉ S then (f (Equiv.swap x y • S)).re else 0
  have h2 : ∀ (v : Site L) (j : Fin 3), Equiv.swap (v + step j) v = Equiv.swap v (v + step j) := fun v j => Equiv.swap_comm _ _
  simp only [h2] at h1
  rw [← h1]
  let ap : Hc (Tor 3 L) →ₗ[ℂ] ℂ := { toFun := fun g => g S, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have h3 := congrArg ap h.eig
  rw [(xy hL).H_ap, map_neg, map_sum, map_smul] at h3
  have h4 := congrArg Complex.re h3
  rw [Complex.neg_re, Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul] at h4
  have h5 : ∑ x, (ap (∑ y, ((xy hL).t x y : ℂ) • dB x (cB y f))).re = ∑ x, ∑ y, (xy hL).t x y * (if x ∈ S ∧ y ∉ S then (f (Equiv.swap x y • S)).re else 0) := by
    refine sum_congr rfl fun x _ => ?_
    rw [map_sum, Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]
    by_cases hxy : x = y
    · rw [hxy, (xy hL).diag]; ring
    congr 1
    change (dB x (cB y f) S).re = _
    rw [dB_ap, cB_ap]
    by_cases a1 : x ∈ S
    · by_cases a2 : y ∈ S
      · rw [if_pos a1, if_pos (mem_erase.mpr ⟨Ne.symm hxy, a2⟩), if_neg (by tauto)]; rfl
      · rw [if_pos a1, if_neg fun h => a2 (mem_of_mem_erase h), if_pos ⟨a1, a2⟩]
        have := sw_insert (S := S.erase x) (a := x) (b := y) (notMem_erase x S) fun h => a2 (mem_of_mem_erase h)
        rw [insert_erase a1] at this; rw [this]
    · rw [if_neg a1, if_neg (by tauto)]; rfl
  rw [h5] at h4
  have h6 : (ap f).re = (f S).re := rfl
  rw [h6] at h4
  linarith

section
variable (he : Electrons c vac)
include he

theorem basis_inner (σ τ : Bd L) : ⟪PX c (pic σ) vac, PX c (pic τ) vac⟫_ℂ = if σ = τ then 1 else 0 := by
  rw [← inner_star, ← ContinuousLinearMap.mul_apply]
  by_cases h : σ = τ
  · subst h
    rw [if_pos rfl, PX_self he (pic_even σ), VV_vac he, inner_self_eq_norm_sq_to_K, he.vac_norm]; norm_num
  · rw [if_neg h, PX_ne he (pic_even σ) (pic_even τ) fun e => h (pic_inj e)]; simp

noncomputable def Ph (c : Orb L × Bool → H →L[ℂ] H) (vac : H) (u : Finset (Site L) → ℝ) : H := ∑ σ : Bd L, (u (holes σ) : ℂ) • PX c (pic σ) vac

theorem Ph_inner (u : Finset (Site L) → ℝ) (τ : Bd L) : ⟪Ph c vac u, PX c (pic τ) vac⟫_ℂ = (u (holes τ) : ℂ) := by
  rw [Ph, sum_inner, sum_eq_single_of_mem τ (mem_univ _)]
  · rw [inner_smul_left, basis_inner he, if_pos rfl, Complex.conj_ofReal, mul_one]
  · intro σ _ h; rw [inner_smul_left, basis_inner he, if_neg h, mul_zero]

omit he in
theorem Ph_map (u : Finset (Site L) → ℝ) (Z : H →L[ℂ] H) : Z (Ph c vac u) = ∑ σ : Bd L, (u (holes σ) : ℂ) • Z (PX c (pic σ) vac) := by
  rw [Ph, map_sum]; exact sum_congr rfl fun σ _ => map_smul _ _ _

omit he in
theorem Ph_ip (u : Finset (Site L) → ℝ) (Z : H →L[ℂ] H) (y : H) : ⟪y, Z (Ph c vac u)⟫_ℂ = ∑ σ : Bd L, (u (holes σ) : ℂ) * ⟪y, Z (PX c (pic σ) vac)⟫_ℂ := by
  rw [Ph, map_sum, inner_sum]
  exact sum_congr rfl fun σ _ => by rw [map_smul, inner_smul_right]

theorem Ph_norm (u : Finset (Site L) → ℝ) : ‖Ph c vac u‖ ^ 2 = ∑ σ : Bd L, u (holes σ) ^ 2 := by
  have h := Ph_ip (c := c) (vac := vac) u 1 (Ph c vac u)
  simp only [ContinuousLinearMap.one_apply] at h
  rw [← re_self, h, Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [Ph_inner he, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

theorem Ph_fix {Z : H →L[ℂ] H} (h : ∀ σ, Z * PX c (pic σ) = PX c (pic σ)) (u : Finset (Site L) → ℝ) : Z (Ph c vac u) = Ph c vac u := by
  rw [Ph, map_sum]
  exact sum_congr rfl fun σ _ => by rw [map_smul, ← ContinuousLinearMap.mul_apply, h]

variable (hL : 3 ≤ L)
include hL

theorem total_pic (σ : Bd L) : total c * PX c (pic σ) = ((4 * Fintype.card (Site L) - #(holes σ) : ℝ) : ℂ) • PX c (pic σ) := by
  rw [total_split, add_mul, sum_mul, sum_mul]
  have e1 : ∀ v, num c (v, site) * PX c (pic σ) = ((1 - if v ∈ holes σ then (1 : ℝ) else 0 : ℝ) : ℂ) • PX c (pic σ) := fun v => by
    rw [num_PX he (pic_even σ)]; simp only [mem_site, mem_holes]
    rcases zm (bdr σ v) with h | h <;> simp [h]
  have e2 : ∀ v, (∑ j, bond c v j) * PX c (pic σ) = ((3 : ℝ) : ℂ) • PX c (pic σ) := fun v => by
    rw [sum_mul]; simp only [bond_pic he hL]
    rw [sum_const, card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]; norm_num
  simp only [e1, e2]
  rw [← sum_smul, ← sum_smul, ← add_smul]
  congr 1
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum, ← Complex.ofReal_add]
  congr 1
  rw [sum_sub_distrib, sum_ite_mem, univ_inter]
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one]; ring

theorem Ph_number {Nh Ne : ℕ} (hN : Nh + Ne = 4 * Fintype.card (Site L)) {u : Finset (Site L) → ℝ} (hu : ∀ S, #S ≠ Nh → u S = 0) :
    total c (Ph c vac u) = (Ne : ℂ) • Ph c vac u := by
  rw [Ph, map_sum, smul_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : #(holes σ) = Nh
  · rw [map_smul, ← ContinuousLinearMap.mul_apply, total_pic he hL, ContinuousLinearMap.smul_apply, smul_comm]
    congr 1
    have : (4 * Fintype.card (Site L) - #(holes σ) : ℝ) = Ne := by
      rw [h]; have : (Nh : ℝ) + Ne = 4 * Fintype.card (Site L) := by exact_mod_cast hN
      linarith
    rw [this]; norm_num
  · rw [hu _ h]; simp

theorem Ph_hop (u : Finset (Site L) → ℝ) (v : Site L) (j : Fin 3) : (⟪Ph c vac u, hop c v j (Ph c vac u)⟫_ℂ).re =
    ∑ σ : Bd L, if bdr σ v = 1 ∧ bdr σ (v + step j) = 0 then u (holes σ) * u (Equiv.swap v (v + step j) • holes σ) else 0 := by
  rw [Ph_ip, Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  rw [← ContinuousLinearMap.mul_apply, hop_pic he hL]
  split_ifs with h
  · rw [Ph_inner he, holes_turn hL (by rw [h.1, h.2]; decide), ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp

theorem Ph_hop' (u : Finset (Site L) → ℝ) (v : Site L) (j : Fin 3) : (⟪Ph c vac u, hop c v j (Ph c vac u)⟫_ℂ).re =
    ∑ σ : Bd L, if bdr σ (v + step j) = 1 ∧ bdr σ v = 0 then u (holes σ) * u (Equiv.swap v (v + step j) • holes σ) else 0 := by
  have hv := ne_step hL v j
  rw [Ph_hop he hL, ← Equiv.sum_comp (Equiv.addRight (bd v j))]
  refine sum_congr rfl fun σ _ => ?_
  rw [Equiv.coe_addRight, bdr_add, bdr_add, bdr_bd, bdr_bd, if_pos rfl, if_neg hv, if_neg hv.symm, if_pos rfl, add_zero, zero_add]
  have c1 : (bdr σ v + 1 = 1 ∧ bdr σ (v + step j) + 1 = 0) ↔ (bdr σ v = 0 ∧ bdr σ (v + step j) = 1) := by rw [zm_add1, zm_add1']
  rw [if_congr c1 rfl rfl]
  beta_reduce
  by_cases h : bdr σ v = 0 ∧ bdr σ (v + step j) = 1
  · rw [if_pos h, if_pos ⟨h.2, h.1⟩, holes_turn hL (by rw [h.1, h.2]; decide), sw_sw, mul_comm]
  · rw [if_neg h, if_neg fun h2 => h ⟨h2.2, h2.1⟩]

theorem Ph_face (v : Site L) {i j : Fin 3} (h : i ≠ j) (u : Finset (Site L) → ℝ) : faceTurn c v i j (Ph c vac u) = Ph c vac u := by
  have hh : ∀ σ : Bd L, holes (σ + fc v i j) = holes σ := fun σ => by ext w; rw [mem_holes, mem_holes, bdr_add, bdr_fc, add_zero]
  have e0 : ∀ σ : Bd L, faceTurn c v i j (PX c (pic σ) vac) = PX c (pic (σ + fc v i j)) vac := fun σ => by
    have := faceTurn_pic he hL σ v h
    generalize faceTurn c v i j = Z at this ⊢
    rw [← ContinuousLinearMap.mul_apply, this]
  have e1 : faceTurn c v i j (Ph c vac u) = ∑ σ : Bd L, (u (holes (σ + fc v i j)) : ℂ) • PX c (pic (σ + fc v i j)) vac :=
    (Ph_map u _).trans (sum_congr rfl fun σ _ => (congrArg (fun y => (u (holes σ) : ℂ) • y) (e0 σ)).trans
      (congrArg (fun S => (u S : ℂ) • PX c (pic (σ + fc v i j)) vac) (hh σ).symm))
  have e2 := Equiv.sum_comp (Equiv.addRight (fc v i j)) fun σ : Bd L => (u (holes σ) : ℂ) • PX c (pic σ) vac
  simp only [Equiv.coe_addRight] at e2
  exact e1.trans e2

theorem Ph_good (u : Finset (Site L) → ℝ) (v : Site L) : (⟪Ph c vac u, (1 - good c v) (Ph c vac u)⟫_ℂ).re = 0 := by
  have h := Ph_fix he (fun σ => good_PX he (pic_even σ) v) u
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, h, sub_self, inner_zero_right, Complex.zero_re]

theorem Ph_bond (u : Finset (Site L) → ℝ) (v : Site L) (j : Fin 3) : (⟪Ph c vac u, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) (Ph c vac u)⟫_ℂ).re = 0 := by
  have h := Ph_fix he (fun σ => bond_pic he hL σ v j) u
  have h2 : (bond c v j - 1) (Ph c vac u) = 0 := by rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, h, sub_self]
  rw [sq, ContinuousLinearMap.mul_apply, h2, map_zero, inner_zero_right, Complex.zero_re]

theorem Ph_faces (u : Finset (Site L) → ℝ) (v : Site L) {i j : Fin 3} (hij : i < j) :
    (⟪Ph c vac u, (faceOne c v i j - faceTurn c v i j) (Ph c vac u)⟫_ℂ).re = 0 := by
  have h := Ph_fix he (fun σ => faceOne_pic he hL σ v hij.ne) u
  rw [ContinuousLinearMap.sub_apply, h, Ph_face he hL v hij.ne u, sub_self, inner_zero_right, Complex.zero_re]

theorem Ph_hops {N : ℕ} {f : Hc (Tor 3 L)} (hf : (xy hL).GS N f) :
    2 * ∑ v, ∑ j, (⟪Ph c vac fun S => (f S).re, hop c v j (Ph c vac fun S => (f S).re)⟫_ℂ).re = -((xy hL).E N * ‖Ph c vac fun S => (f S).re‖ ^ 2) := by
  have h1 : ∀ (v : Site L) (j : Fin 3), 2 * (⟪Ph c vac fun S => (f S).re, hop c v j (Ph c vac fun S => (f S).re)⟫_ℂ).re
      = ∑ σ : Bd L, (f (holes σ)).re * ((if v ∈ holes σ ∧ v + step j ∉ holes σ then (f (Equiv.swap v (v + step j) • holes σ)).re else 0)
        + (if v + step j ∈ holes σ ∧ v ∉ holes σ then (f (Equiv.swap v (v + step j) • holes σ)).re else 0)) := fun v j => by
    rw [two_mul]; nth_rewrite 1 [Ph_hop he hL]; rw [Ph_hop' he hL, ← sum_add_distrib]
    refine sum_congr rfl fun σ _ => ?_
    simp only [mem_holes, zm_ne1, mul_add, mul_ite, mul_zero]
  have h2 : 2 * ∑ v, ∑ j, (⟪Ph c vac fun S => (f S).re, hop c v j (Ph c vac fun S => (f S).re)⟫_ℂ).re
      = ∑ σ : Bd L, ∑ v : Site L, ∑ j : Fin 3, (f (holes σ)).re * ((if v ∈ holes σ ∧ v + step j ∉ holes σ then (f (Equiv.swap v (v + step j) • holes σ)).re else 0)
        + (if v + step j ∈ holes σ ∧ v ∉ holes σ then (f (Equiv.swap v (v + step j) • holes σ)).re else 0)) := by
    rw [mul_sum]; simp only [mul_sum (s := (univ : Finset (Fin 3))), h1]
    exact (sum_congr rfl fun v _ => sum_comm).trans sum_comm
  rw [h2, Ph_norm he, mul_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun σ _ => ?_
  simp only [← mul_sum]
  rw [boson_eig hL hf]; ring

theorem Ph_ham (J U K t : ℝ) {N : ℕ} {f : Hc (Tor 3 L)} (hf : (xy hL).GS N f) :
    (⟪Ph c vac fun S => (f S).re, ham c J U K t (Ph c vac fun S => (f S).re)⟫_ℂ).re = t * (xy hL).E N * ‖Ph c vac fun S => (f S).re‖ ^ 2 := by
  have s1 := sum_eq_zero fun v (_ : v ∈ (univ : Finset (Site L))) => Ph_good he hL (c := c) (vac := vac) (fun S => (f S).re) v
  have s2 := sum_eq_zero fun v (_ : v ∈ (univ : Finset (Site L))) => sum_eq_zero fun j (_ : j ∈ (univ : Finset (Fin 3))) =>
    Ph_bond he hL (c := c) (vac := vac) (fun S => (f S).re) v j
  have s3 : ∑ v, ∑ i, ∑ j, (if i < j then (⟪Ph c vac fun S => (f S).re, (faceOne c v i j - faceTurn c v i j) (Ph c vac fun S => (f S).re)⟫_ℂ).re else 0) = 0 :=
    sum_eq_zero fun v _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      by_cases h : i < j
      · rw [if_pos h]; exact Ph_faces he hL _ v h
      · rw [if_neg h]
  rw [ham_re he, s1, s2, s3, Ph_hops he hL hf]; ring

theorem Ph_ne {Nh : ℕ} (hev : Even Nh) (hNh : Nh ≤ Fintype.card (Site L)) {u : Finset (Site L) → ℝ} {S : Finset (Site L)} (hS : #S = Nh) (hu : u S ≠ 0) :
    Ph c vac u ≠ 0 := by
  intro h0
  have h1 := Ph_norm he (c := c) (vac := vac) u
  rw [h0, norm_zero] at h1
  obtain ⟨σ, hσ⟩ := exists_bdr (fun v => if v ∈ S then (1 : ZMod 2) else 0) (by
    rw [sum_ite_mem, univ_inter, sum_const, hS, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]; exact hev.two_dvd)
  have h2 : holes σ = S := by ext v; rw [mem_holes, hσ]; by_cases h : v ∈ S <;> simp [h]
  have h3 : u (holes σ) ^ 2 = 0 := (sum_eq_zero_iff_of_nonneg fun τ _ => sq_nonneg (u (holes τ))).mp (by rw [← h1]; norm_num) σ (mem_univ _)
  rw [h2] at h3; exact hu (pow_eq_zero_iff two_ne_zero |>.mp h3)

/-- **A state of `Ne` electrons with the energy `t E(Nh)`.** -/
theorem trial (J U K t : ℝ) {Nh Ne : ℕ} (hN : Nh + Ne = 4 * Fintype.card (Site L)) (hNh : Nh ≤ Fintype.card (Site L)) (hev : Even Nh) :
    ∃ Φ : H, total c Φ = (Ne : ℂ) • Φ ∧ ‖Φ‖ = 1 ∧ (⟪Φ, ham c J U K t Φ⟫_ℂ).re = t * (xy hL).E Nh := by
  haveI : Nonempty (Tor 3 L) := ⟨0⟩
  obtain ⟨f, -, -, -, -, hf, -⟩ := (xy hL).limit hNh
  have hs : ∀ S, #S ≠ Nh → (fun S => (f S).re) S = 0 := fun S hS => by show (f S).re = 0; rw [hf.mem S hS]; rfl
  have e1 := Ph_ham he hL (c := c) (vac := vac) J U K t hf
  have e2 := Ph_number he hL (c := c) (vac := vac) hN hs
  obtain ⟨S, -, hS⟩ := exists_subset_card_eq (s := (univ : Finset (Site L))) (n := Nh) (by simpa using hNh)
  have h4 : f S ≠ 0 := (xy hL).ne_zero hNh hf.mem (norm_ne_zero_iff.mp (by rw [hf.norm]; exact one_ne_zero)) hf.eig hS
  have n0 : Ph c vac (fun S => (f S).re) ≠ 0 := Ph_ne he hL hev hNh hS fun h => h4 (Complex.ext h (hf.nonneg S).1)
  generalize Ph c vac (fun S => (f S).re) = Φ at e1 e2 n0
  have n1 : 0 < ‖Φ‖ := norm_pos_iff.mpr n0
  refine ⟨((‖Φ‖⁻¹ : ℝ) : ℂ) • Φ, ?_, ?_, ?_⟩
  · rw [map_smul, e2, smul_comm]
  · rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr n1), inv_mul_cancel₀ n1.ne']
  · rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul, e1]
    field_simp
end

end Doped
