/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NoHallState.Energy

/-!
# Equilibrium states exist

`equilibrium_exists_R`, `equilibrium_exists_A`: for every model of the paper (hopping of finite range, summable interaction, every dimension) and every
`β > 0` there is an equilibrium state that is invariant under all lattice translations, in the sense of `LState`, `LState.Periodic` and `IsEquilibrium`.

Proof.  Take the Gibbs state of the cube of radius `2N`, translated by `k` and averaged over the cube of radius `N`.  By `local_state` it satisfies in every
fixed cube the inequality `Tr ρK - log Tr e^K ≤ Tr ρK₀ - log Tr e^{K₀} + boundary` for all Hermitian `K`.  The inequality is linear in the state, so it holds for the
average and for a limit `N → ∞` along an ultrafilter; the supremum over `K` turns it into the inequality for the entropy.
-/

open Matrix Finset Filter Topology
open NormedSpace (exp)
open scoped ComplexConjugate ComplexOrder Matrix.Norms.L2Operator

namespace NoHallState

variable {d n : ℕ}

theorem HG_herm (M : LatticeModel d n) (a : ℝ) (μ : Site d n → ℝ) (V : Finset (Site d n)) : (HG M a μ V).IsHermitian := part_herm M a μ V V

attribute [local irreducible] box cube HG wordV

section Averages
variable (M : LatticeModel d n) (a : ℝ) (μ : Site d n → ℝ) (β : ℝ)

/-- `-βH` of the cube of radius `2N`. -/
noncomputable def GN (N : ℕ) : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ := -((β : ℂ) • HG M a μ (box d n (2 * N)))

theorem GN_herm (N : ℕ) : (GN M a μ β N).IsHermitian := IsHermitian.neg (IsHermitian.smul (HG_herm M a μ _) (Complex.conj_ofReal β))

/-- The mean in the Gibbs state of the cube of radius `2N`. -/
noncomputable def gib (N : ℕ) (X : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ) : ℂ :=
  trace (exp (GN M a μ β N) * X) / Zp (GN M a μ β N)

theorem gib_add (N : ℕ) (X Y : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ) : gib M a μ β N (X + Y) = gib M a μ β N X + gib M a μ β N Y := by
  rw [gib, gib, gib, Matrix.mul_add, trace_add, add_div]

theorem gib_smul (N : ℕ) (r : ℂ) (X : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ) : gib M a μ β N (r • X) = r * gib M a μ β N X := by
  rw [gib, gib, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_div_assoc]

theorem gib_one (N : ℕ) : gib M a μ β N 1 = 1 := by
  rw [gib, Matrix.mul_one, trace_exp_eq (GN_herm M a μ β N), div_self (Complex.ofReal_ne_zero.2 (Zp_pos (GN_herm M a μ β N)).ne')]

theorem gib_star (N : ℕ) (X : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ) : gib M a μ β N Xᴴ = conj (gib M a μ β N X) := by
  rw [gib, gib, trace_exp_star (GN_herm M a μ β N), map_div₀, Complex.conj_ofReal]

theorem gib_sq (N : ℕ) (X : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ) : 0 ≤ gib M a μ β N (X * Xᴴ) := by
  have hZ := Zp_pos (GN_herm M a μ β N)
  rw [gib, div_eq_inv_mul, ← Complex.ofReal_inv]
  exact mul_nonneg (Complex.zero_le_real.2 (inv_nonneg.2 hZ.le)) (trace_exp_sq_nonneg (GN_herm M a μ β N) X)

theorem norm_gib_le (N : ℕ) (X : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ) : ‖gib M a μ β N X‖ ≤ ‖X‖ := by
  have hZ := Zp_pos (GN_herm M a μ β N)
  rw [gib, norm_div, Complex.norm_real, Real.norm_of_nonneg hZ.le, div_le_iff₀ hZ]
  exact norm_trace_exp_mul_le (GN_herm M a μ β N) X

theorem gib_re (N : ℕ) (X : Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ) :
    (gib M a μ β N X).re = (trace (exp (GN M a μ β N) * X)).re / Zp (GN M a μ β N) := by rw [gib, Complex.div_ofReal_re]

open Classical in
/-- The operators of `V`, translated by `k`, inside the cube of radius `2N` (zero if they do not fit). -/
noncomputable def emb (V : Finset (Site d n)) (N : ℕ) (k : Fin d → ℤ) : Matrix (Conf V) (Conf V) ℂ →ₗ[ℂ] Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ :=
  if h : ∀ x ∈ V, shift k x ∈ box d n (2 * N) then (Classical.choose (exists_embed (shift_inj k) h)).toLinearMap else 0

/-- The mean in the averaged Gibbs state. -/
noncomputable def avg (V : Finset (Site d n)) (N : ℕ) (A : Matrix (Conf V) (Conf V) ℂ) : ℂ :=
  ((cube d N).card : ℂ)⁻¹ * ∑ k ∈ cube d N, gib M a μ β N (emb V N k A)

theorem emb_fit {V : Finset (Site d n)} {L N : ℕ} (hL : V ⊆ box d n L) (hN : L ≤ N) {k : Fin d → ℤ} (hk : k ∈ cube d N) :
    ∀ x ∈ V, shift k x ∈ box d n (2 * N) := by
  intro x hx
  have h1 := mem_box.1 (hL hx)
  have h2 := mem_cube.1 hk
  have h3 := nm_add x.cell k
  rw [mem_box]; simp only [shift]; omega

theorem emb_spec {V : Finset (Site d n)} {N : ℕ} {k : Fin d → ℤ} (h : ∀ x ∈ V, shift k x ∈ box d n (2 * N)) :
    ∃ ι : Matrix (Conf V) (Conf V) ℂ →ₐ[ℂ] Matrix (Conf (box d n (2 * N))) (Conf (box d n (2 * N))) ℂ,
      (∀ A, (A, ι A) ∈ graph (shift k) V (box d n (2 * N))) ∧ ∀ A, emb V N k A = ι A :=
  ⟨Classical.choose (exists_embed (shift_inj k) h), Classical.choose_spec (exists_embed (shift_inj k) h), fun A => by rw [emb, dif_pos h]; rfl⟩

theorem norm_emb_le (V : Finset (Site d n)) (N : ℕ) (k : Fin d → ℤ) (A : Matrix (Conf V) (Conf V) ℂ) : ‖emb V N k A‖ ≤ ‖A‖ := by
  by_cases h : ∀ x ∈ V, shift k x ∈ box d n (2 * N)
  · obtain ⟨ι, h1, h2⟩ := emb_spec h
    rw [h2]; exact norm_hom_le ι (embed_star (shift_inj k) h h1) A
  · rw [emb, dif_neg h, LinearMap.zero_apply, norm_zero]; exact norm_nonneg A

theorem cube_pos (N : ℕ) : (0 : ℝ) < (cube d N).card := by rw [card_cube]; positivity

/-- A mean of numbers in a disc. -/
theorem mean_le {f : (Fin d → ℤ) → ℂ} {C : ℝ} (N : ℕ) (h : ∀ k ∈ cube d N, ‖f k‖ ≤ C) : ‖((cube d N).card : ℂ)⁻¹ * ∑ k ∈ cube d N, f k‖ ≤ C := by
  have hc := cube_pos (d := d) N
  rw [norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  refine (norm_sum_le _ _).trans ((sum_le_sum h).trans (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul]

theorem norm_avg_le (V : Finset (Site d n)) (N : ℕ) (A : Matrix (Conf V) (Conf V) ℂ) : ‖avg M a μ β V N A‖ ≤ ‖A‖ :=
  mean_le N fun k _ => (norm_gib_le M a μ β N _).trans (norm_emb_le V N k A)

theorem avg_add (V : Finset (Site d n)) (N : ℕ) (A B : Matrix (Conf V) (Conf V) ℂ) : avg M a μ β V N (A + B) = avg M a μ β V N A + avg M a μ β V N B := by
  simp only [avg, map_add, gib_add, sum_add_distrib, mul_add]

theorem avg_smul (V : Finset (Site d n)) (N : ℕ) (r : ℂ) (A : Matrix (Conf V) (Conf V) ℂ) : avg M a μ β V N (r • A) = r * avg M a μ β V N A := by
  simp only [avg, map_smul, gib_smul, ← mul_sum]; ring

variable {V : Finset (Site d n)} {L N : ℕ} (hL : V ⊆ box d n L) (hN : L ≤ N)

include hL hN in
theorem avg_one : avg M a μ β V N 1 = 1 := by
  have hc : ((cube d N).card : ℂ) ≠ 0 := by exact_mod_cast (cube_pos (d := d) N).ne'
  have h : ∀ k ∈ cube d N, gib M a μ β N (emb V N k 1) = 1 := by
    intro k hk
    obtain ⟨ι, h1, h2⟩ := emb_spec (emb_fit hL hN hk)
    rw [h2, map_one, gib_one]
  rw [avg, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc]

include hL hN in
theorem avg_star (A : Matrix (Conf V) (Conf V) ℂ) : avg M a μ β V N Aᴴ = conj (avg M a μ β V N A) := by
  have h : ∀ k ∈ cube d N, gib M a μ β N (emb V N k Aᴴ) = conj (gib M a μ β N (emb V N k A)) := by
    intro k hk
    obtain ⟨ι, h1, h2⟩ := emb_spec (emb_fit hL hN hk)
    rw [h2, h2, embed_star (shift_inj k) (emb_fit hL hN hk) h1, gib_star]
  rw [avg, avg, map_mul, map_inv₀, map_natCast, map_sum, sum_congr rfl h]

include hL hN in
theorem avg_nonneg (X : Matrix (Conf V) (Conf V) ℂ) : 0 ≤ avg M a μ β V N (X * Xᴴ) := by
  have h : ∀ k ∈ cube d N, 0 ≤ gib M a μ β N (emb V N k (X * Xᴴ)) := by
    intro k hk
    obtain ⟨ι, h1, h2⟩ := emb_spec (emb_fit hL hN hk)
    rw [h2, map_mul, embed_star (shift_inj k) (emb_fit hL hN hk) h1]
    exact gib_sq M a μ β N _
  have hc : (0 : ℂ) ≤ ((cube d N).card : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]; exact Complex.zero_le_real.2 (inv_nonneg.2 (Nat.cast_nonneg _))
  exact mul_nonneg hc (sum_nonneg h)

/-- The mean of a word in the averaged Gibbs state. -/
noncomputable def avgW (N : ℕ) (w : List (Letter d n)) : ℂ :=
  ((cube d N).card : ℂ)⁻¹ * ∑ k ∈ cube d N, gib M a μ β N (wordV (box d n (2 * N)) (shiftWord k w))

include hL hN in
theorem avg_word (w : List (Letter d n)) (hw : ∀ l ∈ w, l.1 ∈ V) : avg M a μ β V N (wordV V w) = avgW M a μ β N w := by
  have h : ∀ k ∈ cube d N, gib M a μ β N (emb V N k (wordV V w)) = gib M a μ β N (wordV (box d n (2 * N)) (shiftWord k w)) := by
    intro k hk
    obtain ⟨ι, h1, h2⟩ := emb_spec (emb_fit hL hN hk)
    have e : mapW (shift k) w = shiftWord k w := rfl
    rw [h2, embed_word (shift_inj k) (emb_fit hL hN hk) h1 w hw, e]
  rw [avg, avgW, sum_congr rfl h]

theorem shiftWord_add (k e : Fin d → ℤ) (w : List (Letter d n)) : shiftWord k (shiftWord e w) = shiftWord (k + e) w := by
  rw [shiftWord, shiftWord, List.map_map, shiftWord]
  refine List.map_congr_left fun l _ => ?_
  refine Prod.ext (Site.ext ?_ rfl) rfl
  simp only [Function.comp, shift]; abel

/-- **The averaged state is almost invariant.** -/
theorem avgW_shift (e : Fin d → ℤ) (w : List (Letter d n)) {N : ℕ} (hN : nm e ≤ N) :
    ‖avgW M a μ β N (shiftWord e w) - avgW M a μ β N w‖ ≤ 2 * (1 - ((cube d (N - nm e)).card : ℝ) / (cube d N).card) := by
  classical
  have hc := cube_pos (d := d) N
  set f : (Fin d → ℤ) → ℂ := fun k => gib M a μ β N (wordV (box d n (2 * N)) (shiftWord k w)) with hf
  have hf1 : ∀ k, ‖f k‖ ≤ 1 := fun k => (norm_gib_le M a μ β N _).trans (norm_wordV_le _ _)
  set S := (cube d N).map (addRightEmbedding e) with hS
  set C := cube d (N - nm e) with hC
  have c1 : C ⊆ cube d N := fun k hk => by rw [mem_cube] at hk ⊢; omega
  have c2 : C ⊆ S := by
    intro k hk
    refine mem_map.2 ⟨k + -e, mem_cube.2 ?_, by simp⟩
    have := nm_add k (-e); rw [nm_neg] at this; rw [mem_cube] at hk; omega
  have e1 : avgW M a μ β N (shiftWord e w) - avgW M a μ β N w = ((cube d N).card : ℂ)⁻¹ * (∑ k ∈ S \ C, f k - ∑ k ∈ cube d N \ C, f k) := by
    rw [avgW, avgW, ← mul_sub]; congr 1
    have h1 : ∑ k ∈ cube d N, gib M a μ β N (wordV (box d n (2 * N)) (shiftWord k (shiftWord e w))) = ∑ k ∈ S, f k := by
      rw [hS, sum_map]
      refine sum_congr rfl fun k _ => ?_
      rw [shiftWord_add]; rfl
    have h2 : ∑ k ∈ cube d N, gib M a μ β N (wordV (box d n (2 * N)) (shiftWord k w)) = ∑ k ∈ cube d N, f k := rfl
    rw [h1, h2, ← sum_sdiff c2, ← sum_sdiff c1, add_sub_add_right_eq_sub]
  have b : ∀ T : Finset (Fin d → ℤ), ‖∑ k ∈ T, f k‖ ≤ T.card := fun T =>
    (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hf1 k).trans (by rw [sum_const, nsmul_eq_mul, mul_one]))
  have k1 : ((S \ C).card : ℝ) = (cube d N).card - C.card := by rw [card_sdiff_of_subset c2, Nat.cast_sub (card_le_card c2), hS, card_map]
  have k2 : ((cube d N \ C).card : ℝ) = (cube d N).card - C.card := by rw [card_sdiff_of_subset c1, Nat.cast_sub (card_le_card c1)]
  rw [e1, norm_mul, norm_inv, Complex.norm_natCast, inv_mul_le_iff₀ hc]
  refine (norm_sub_le _ _).trans ((add_le_add (b _) (b _)).trans (le_of_eq ?_))
  rw [k1, k2]; field_simp; ring

include hL hN in
/-- **The local inequality for the averaged state.** -/
theorem avg_ineq (hμ : ∀ k x, μ (shift k x) = μ x) (hβ : 0 ≤ β) {c : ℝ}
    (hc : ∀ (k : Fin d → ℤ) (S : Finset (Site d n)), Disjoint S (V.map ⟨shift k, shift_inj k⟩) → ∑ x ∈ V.map ⟨shift k, shift_inj k⟩, ∑ y ∈ S, g M x y ≤ c)
    {K : Matrix (Conf V) (Conf V) ℂ} (hK : K.IsHermitian) :
    (avg M a μ β V N K).re - Real.log (Zp K) ≤ (avg M a μ β V N (-((β : ℂ) • HG M a μ V))).re - Real.log (Zp (-((β : ℂ) • HG M a μ V)))
      + 4 * β * (2 + (2 + |a|) ^ 2) * c := by
  have hcu := cube_pos (d := d) N
  have re : ∀ A, (avg M a μ β V N A).re = ((cube d N).card : ℝ)⁻¹ * ∑ k ∈ cube d N, (gib M a μ β N (emb V N k A)).re := by
    intro A
    rw [avg, show ((cube d N).card : ℂ)⁻¹ = ((((cube d N).card : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul, Complex.re_sum]
  have h : ∀ k ∈ cube d N, (gib M a μ β N (emb V N k K)).re ≤ (gib M a μ β N (emb V N k (-((β : ℂ) • HG M a μ V)))).re
        + (Real.log (Zp K) - Real.log (Zp (-((β : ℂ) • HG M a μ V))) + 4 * β * (2 + (2 + |a|) ^ 2) * c) := by
    intro k hk
    obtain ⟨ι, h1, h2⟩ := emb_spec (emb_fit hL hN hk)
    have l := local_state (emb_fit hL hN hk) h1 M a hμ hβ hK
    have b := mul_le_mul_of_nonneg_left (hc k (box d n (2 * N) \ V.map ⟨shift k, shift_inj k⟩) sdiff_disjoint) (by positivity : 0 ≤ 4 * β * (2 + (2 + |a|) ^ 2))
    rw [h2, h2, gib_re, gib_re, GN]
    linarith
  have s := sum_le_sum h
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at s
  have s2 := mul_le_mul_of_nonneg_left s (inv_nonneg.2 hcu.le)
  rw [mul_add, ← mul_assoc _ ((cube d N).card : ℝ), inv_mul_cancel₀ hcu.ne', one_mul, ← re, ← re] at s2
  linarith

end Averages

/-! ### The limit -/

/-- A free ultrafilter on the natural numbers. -/
noncomputable def ult : Ultrafilter ℕ := hyperfilter ℕ

theorem ult_le : (ult : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop

theorem exists_ulim {f : ℕ → ℂ} {C : ℝ} (h : ∀ N, ‖f N‖ ≤ C) : ∃ z, Tendsto f ult (𝓝 z) := by
  obtain ⟨z, _, hz⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds (ult.map f)
    (le_principal_iff.2 (Ultrafilter.mem_map.2 (Filter.univ_mem' fun N => mem_closedBall_zero_iff.2 (h N))))
  exact ⟨z, hz⟩

/-- Every finite set of sites lies in a cube. -/
theorem in_box (V : Finset (Site d n)) : ∃ L, V ⊆ box d n L :=
  ⟨V.sup fun x => nm x.cell, fun _ hx => mem_box.2 (le_sup (f := fun x : Site d n => nm x.cell) hx)⟩

/-- **Existence, both models in one form**: an equilibrium state that is invariant under all translations. -/
theorem exists_state (M : LatticeModel d n) (a : ℝ) {μ : Site d n → ℝ} (hμ : ∀ k x, μ (shift k x) = μ x) {β : ℝ} (hβ : 0 < β) :
    ∃ ω : LState d n, (∀ (k : Fin d → ℤ) (w : List (Letter d n)), ω.mean (shiftWord k w) = ω.mean w) ∧ IsEquilibrium (HG M a μ) β ω := by
  choose ℓ hℓ using fun (V : Finset (Site d n)) (A : Matrix (Conf V) (Conf V) ℂ) => exists_ulim fun N => norm_avg_le M a μ β V N A
  have uq : ∀ {f : ℕ → ℂ} {z z' : ℂ}, Tendsto f ult (𝓝 z) → Tendsto f ult (𝓝 z') → z = z' := fun h h' => tendsto_nhds_unique h h'
  have ladd : ∀ V A B, ℓ V (A + B) = ℓ V A + ℓ V B := fun V A B =>
    uq (hℓ V (A + B)) (((hℓ V A).add (hℓ V B)).congr fun N => (avg_add M a μ β V N A B).symm)
  have lsmul : ∀ V (r : ℂ) A, ℓ V (r • A) = r * ℓ V A := fun V r A =>
    uq (hℓ V (r • A)) (((hℓ V A).const_mul r).congr fun N => (avg_smul M a μ β V N r A).symm)
  have ev : ∀ V : Finset (Site d n), ∃ L, V ⊆ box d n L ∧ ∀ᶠ N in (ult : Filter ℕ), L ≤ N := fun V => by
    obtain ⟨L, hL⟩ := in_box V; exact ⟨L, hL, ult_le (eventually_ge_atTop L)⟩
  have lone : ∀ V, ℓ V 1 = 1 := fun V => by
    obtain ⟨L, hL, he⟩ := ev V
    exact uq (hℓ V 1) (tendsto_const_nhds.congr' (he.mono fun N hN => (avg_one M a μ β hL hN).symm))
  have lstar : ∀ V A, ℓ V Aᴴ = conj (ℓ V A) := fun V A => by
    obtain ⟨L, hL, he⟩ := ev V
    exact uq (hℓ V Aᴴ) (((Complex.continuous_conj.tendsto _).comp (hℓ V A)).congr' (he.mono fun N hN => (avg_star M a μ β hL hN A).symm))
  have lpos : ∀ V X, 0 ≤ ℓ V (X * Xᴴ) := fun V X => by
    obtain ⟨L, hL, he⟩ := ev V
    exact ge_of_tendsto (hℓ V (X * Xᴴ)) (he.mono fun N hN => avg_nonneg M a μ β hL hN X)
  have lsum : ∀ (V : Finset (Site d n)) {κ : Type} (s : Finset κ) (f : κ → Matrix (Conf V) (Conf V) ℂ), ℓ V (∑ i ∈ s, f i) = ∑ i ∈ s, ℓ V (f i) := by
    classical
    intro V κ s f
    induction s using Finset.induction_on with
    | empty => rw [sum_empty, sum_empty]; have := lsmul V 0 0; rwa [zero_smul, zero_mul] at this
    | insert i s hi ih => rw [sum_insert hi, sum_insert hi, ladd, ih]
  -- the density matrices
  set ρ : ∀ V : Finset (Site d n), Matrix (Conf V) (Conf V) ℂ := fun V => of fun i j => ℓ V (single j i 1) with hρ
  have tr : ∀ V A, trace (ρ V * A) = ℓ V A := by
    intro V A
    conv_rhs => rw [matrix_eq_sum_single A, sum_comm]
    rw [lsum, trace]
    refine sum_congr rfl fun i _ => ?_
    rw [lsum, diag_apply, Matrix.mul_apply]
    refine sum_congr rfl fun j _ => ?_
    rw [show single j i (A j i) = A j i • single j i (1 : ℂ) by rw [smul_single, smul_eq_mul, mul_one], lsmul, mul_comm]; rfl
  have herm : ∀ V, (ρ V).IsHermitian := by
    intro V; ext i j
    change star (ℓ V (single i j 1)) = ℓ V (single j i 1)
    rw [Complex.star_def, ← lstar, conjTranspose_single, star_one]
  have pos : ∀ V, (ρ V).PosSemidef := by
    intro V
    refine PosSemidef.of_dotProduct_mulVec_nonneg (herm V) fun x => ?_
    have i₀ : Conf V := (∅, ∅)
    set X : Matrix (Conf V) (Conf V) ℂ := of fun i j => if j = i₀ then x i else 0 with hX
    have e : star x ⬝ᵥ (ρ V *ᵥ x) = trace (ρ V * (X * Xᴴ)) := by
      rw [dotProduct, trace]
      refine sum_congr rfl fun i _ => ?_
      rw [diag_apply, Matrix.mul_apply, mulVec, dotProduct, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Matrix.mul_apply, sum_eq_single i₀]
      · simp only [hX, of_apply, conjTranspose_apply, if_true, Pi.star_apply]; ring
      · intro l _ hl; simp only [hX, of_apply, if_neg hl, zero_mul]
      · simp
    rw [e, tr]; exact lpos V X
  have word : ∀ (V : Finset (Site d n)) (w : List (Letter d n)), (∀ l ∈ w, l.1 ∈ V) → Tendsto (fun N => avgW M a μ β N w) ult (𝓝 (trace (ρ V * wordV V w))) := by
    intro V w hw
    obtain ⟨L, hL, he⟩ := ev V
    rw [tr]
    exact (hℓ V (wordV V w)).congr' (he.mono fun N hN => avg_word M a μ β hL hN w hw)
  let ω : LState d n :=
    { ρ := ρ, pos := pos, tr := fun V => by have := tr V 1; rwa [Matrix.mul_one, lone] at this,
      cons := fun V V' hV w hw => uq (word V w hw) (word V' w fun l hl => hV (hw l hl)) }
  have mean : ∀ w, Tendsto (fun N => avgW M a μ β N w) ult (𝓝 (ω.mean w)) := fun w =>
    word (supp w) w fun l hl => by rw [supp, List.mem_toFinset]; exact List.mem_map_of_mem hl
  refine ⟨ω, fun k w => ?_, ?_⟩
  · -- invariance
    have z : Tendsto (fun N => avgW M a μ β N (shiftWord k w) - avgW M a μ β N w) ult (𝓝 0) := by
      have r : Tendsto (fun N : ℕ => 2 * (1 - ((cube d (N - nm k)).card : ℝ) / (cube d N).card)) atTop (𝓝 0) := by
        have h1 := ((ratio_tendsto d (nm k)).comp (tendsto_sub_atTop_nat (nm k))).const_sub 1 |>.const_mul 2
        rw [sub_self, mul_zero] at h1
        refine h1.congr' ((eventually_ge_atTop (nm k)).mono fun N hN => ?_)
        simp only [Function.comp, card_cube]
        obtain ⟨m, rfl⟩ : ∃ m, N = m + nm k := ⟨N - nm k, by omega⟩
        rw [Nat.add_sub_cancel, div_pow]; push_cast; rfl
      exact squeeze_zero_norm' (ult_le ((eventually_ge_atTop (nm k)).mono fun N hN => avgW_shift M a μ β k w hN)) (r.mono_left ult_le)
    exact sub_eq_zero.1 (uq ((mean (shiftWord k w)).sub (mean w)) z)
  · -- equilibrium
    set κ : ℝ := 4 * β * (2 + (2 + |a|) ^ 2) with hκ
    have hκ0 : 0 < κ := by positivity
    have sm : ∀ V, (-((β : ℂ) • HG M a μ V)).IsHermitian := fun V => IsHermitian.neg (IsHermitian.smul (HG_herm M a μ V) (Complex.conj_ofReal β))
    rw [IsEquilibrium, Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨L₀, h₀⟩ := boundary M (ε := ε / (2 * κ)) (by positivity)
    refine ⟨L₀, fun L hL => ?_⟩
    set V := box d n L with hV
    have hn : (0 : ℝ) ≤ V.card := Nat.cast_nonneg _
    have ineq : ∀ K : Matrix (Conf V) (Conf V) ℂ, K.IsHermitian → (trace (ω.ρ V * K)).re - Real.log (Zp K)
        ≤ (trace (ω.ρ V * -((β : ℂ) • HG M a μ V))).re - Real.log (Zp (-((β : ℂ) • HG M a μ V))) + κ * (ε / (2 * κ) * V.card) := by
      intro K hK
      change (trace (ρ V * K)).re - _ ≤ (trace (ρ V * _)).re - _ + _
      rw [tr, tr]
      have c1 := ((Complex.continuous_re.tendsto _).comp (hℓ V K)).sub_const (Real.log (Zp K))
      have c2 := (((Complex.continuous_re.tendsto _).comp (hℓ V (-((β : ℂ) • HG M a μ V)))).sub_const (Real.log (Zp (-((β : ℂ) • HG M a μ V))))).add_const
        (κ * (ε / (2 * κ) * V.card))
      have evL : ∀ᶠ N in (ult : Filter ℕ), L ≤ N := ult_le (eventually_ge_atTop L)
      refine le_of_tendsto_of_tendsto c1 c2 (evL.mono fun N hN => ?_)
      exact avg_ineq M a μ β (V := V) (L := L) (fun x hx => hx) hN hμ hβ.le (fun k S hS => h₀ L hL k S hS) hK
    have up := entropy_dual (ω.pos V) (ω.tr V) (c := (trace (ω.ρ V * -((β : ℂ) • HG M a μ V))).re - Real.log (Zp (-((β : ℂ) • HG M a μ V))) + κ * (ε / (2 * κ) * V.card)) ineq
    have lo := gibbs_variational (ω.pos V) (ω.tr V) (sm V)
    have e : (trace (ω.ρ V * -((β : ℂ) • HG M a μ V))).re = -(β * (trace (ω.ρ V * HG M a μ V)).re) := by
      rw [Matrix.mul_neg, trace_neg, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.neg_re, Complex.re_ofReal_mul]
    rw [e] at up lo
    have e2 : κ * (ε / (2 * κ) * V.card) = ε / 2 * V.card := by field_simp
    rw [e2] at up
    rw [Real.dist_eq, sub_zero]
    rcases hn.eq_or_lt with h0 | h0
    · rw [← h0, div_zero, abs_zero]; exact hε
    · rw [abs_of_nonneg (div_nonneg (by linarith) hn), div_lt_iff₀ h0]
      nlinarith

/-- **An equilibrium state exists for every model with repulsion at half filling**, in every dimension, at every temperature; it is invariant under all
translations of the lattice. -/
theorem equilibrium_exists_R (M : LatticeModel d n) {β : ℝ} (hβ : 0 < β) : ∃ ω : LState d n, ω.Periodic ∧ IsEquilibrium M.HR β ω := by
  obtain ⟨ω, h1, h2⟩ := exists_state M 1 (μ := fun _ => 0) (fun _ _ => rfl) hβ
  refine ⟨ω, ⟨1, one_pos, fun k w => h1 _ w⟩, ?_⟩
  rwa [show M.HR = HG M 1 fun _ => 0 from funext fun V => HR_HG M V]

/-- **An equilibrium state exists for every model with attraction** and periodic site energies `μ`. -/
theorem equilibrium_exists_A (M : LatticeModel d n) (μ : Site d n → ℝ) (hμ : ∀ k x, μ (shift k x) = μ x) {β : ℝ} (hβ : 0 < β) :
    ∃ ω : LState d n, ω.Periodic ∧ IsEquilibrium (M.HA μ) β ω := by
  obtain ⟨ω, h1, h2⟩ := exists_state M 0 hμ hβ
  refine ⟨ω, ⟨1, one_pos, fun k w => h1 _ w⟩, ?_⟩
  rwa [show M.HA μ = HG M 0 μ from funext fun V => HA_HG M μ V]

end NoHallState
