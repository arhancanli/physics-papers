/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTGap

/-!
# The closed formula (Proposition 4.2 of the paper)

* `share_le`: `⟨f_0⟩ ≤ (1 + w)³ e^ζ Z^{-1/V}`, from the chessboard estimate for the indicator of the favoured colour;
* `Zp_ge`: `Z ≥ q^V (1 + w/q)^{3V}`, from `#{s : s constant on the bonds of A} ≥ q^{V - #A}`;
* `av_le_T`: `⟨f_0⟩ ≤ e^ζ (1 + w)³ / (q (1 + w/q)³)` on every torus and for `ζ ≥ 0`;
* `theta_le_T`: `θ(β) ≤ T_q(w)`.
-/

open Finset Filter Topology

namespace Potts

section count
variable {V E G : Type*} [Fintype V] [DecidableEq V] [Fintype G] [DecidableEq G] (src tgt : E → V)

/-- Number of colourings that are constant on the bonds of `A`. -/
def nc (G : Type*) [Fintype G] [DecidableEq G] (A : Finset E) : ℕ := #(univ.filter fun s : V → G => ∀ e ∈ A, s (src e) = s (tgt e))

theorem nc_insert [AddCommGroup G] [DecidableEq E] (A : Finset E) (e : E) :
    nc src tgt G A ≤ Fintype.card G * nc src tgt G (insert e A) := by
  unfold nc
  have h := card_eq_sum_card_fiberwise (f := fun s : V → G => s (src e) - s (tgt e))
    (s := univ.filter fun s : V → G => ∀ e ∈ A, s (src e) = s (tgt e)) (t := univ) fun _ _ => mem_univ _
  rw [h, ← smul_eq_mul, ← card_univ, ← sum_const]
  refine sum_le_sum fun c _ => ?_
  rcases (filter (fun s : V → G => s (src e) - s (tgt e) = c) (univ.filter fun s : V → G => ∀ e ∈ A, s (src e) = s (tgt e))).eq_empty_or_nonempty with h0 | ⟨s0, h0⟩
  · rw [h0]; simp
  · simp only [mem_filter, mem_univ, true_and] at h0
    refine card_le_card_of_injOn (fun s => s - s0) (fun s hs => ?_) fun s _ t _ hst => sub_left_injective hst
    simp only [coe_filter, Set.mem_setOf_eq, mem_filter, mem_univ, true_and] at hs ⊢
    intro e' he'
    rcases mem_insert.1 he' with h1 | h1
    · subst h1
      have h2 := hs.2.trans h0.2.symm
      show s (src e') - s0 (src e') = s (tgt e') - s0 (tgt e')
      rw [sub_eq_sub_iff_add_eq_add] at h2 ⊢
      rw [h2]; abel
    · show s (src e') - s0 (src e') = s (tgt e') - s0 (tgt e')
      rw [hs.1 e' h1, h0.1 e' h1]

theorem nc_ge [AddCommGroup G] [DecidableEq E] (A : Finset E) :
    Fintype.card G ^ Fintype.card V ≤ Fintype.card G ^ #A * nc src tgt G A := by
  induction A using Finset.induction_on with
  | empty => simp [nc]
  | insert e A he ih =>
    rw [card_insert_of_notMem he, pow_succ, mul_assoc]
    exact ih.trans (Nat.mul_le_mul_left _ (nc_insert src tgt A e))

/-- The partition function without field is at least the one of independent bonds. -/
theorem random_cluster_ge [Fintype E] [DecidableEq E] (C : Type*) [Fintype C] [DecidableEq C] [Nonempty C] {w : ℝ} (hw : 0 ≤ w) :
    (Fintype.card C : ℝ) ^ Fintype.card V * (1 + w / Fintype.card C) ^ Fintype.card E
      ≤ ∑ s : V → C, ∏ e, (1 + w * if s (src e) = s (tgt e) then 1 else 0) := by
  set q := Fintype.card C with hq
  have hq0 : 0 < q := Fintype.card_pos
  haveI : NeZero q := ⟨hq0.ne'⟩
  have hqr : (0 : ℝ) < q := by exact_mod_cast hq0
  have hc : ∀ A : Finset E, nc src tgt C A = nc src tgt (ZMod q) A := by
    intro A
    let ε : C ≃ ZMod q := Fintype.equivOfCardEq (by rw [ZMod.card])
    refine card_equiv (Equiv.arrowCongr (Equiv.refl V) ε) fun s => ?_
    simp [Equiv.arrowCongr]
  have h1 : ∑ s : V → C, ∏ e, (1 + w * if s (src e) = s (tgt e) then 1 else 0) = ∑ A ∈ (univ : Finset E).powerset, w ^ #A * nc src tgt C A := by
    simp_rw [prod_one_add, prod_mul_distrib, prod_const]
    rw [sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [← mul_sum]; congr 1
    rw [nc, card_filter]; push_cast
    refine sum_congr rfl fun s _ => ?_
    split_ifs with h
    · exact prod_eq_one fun e he => if_pos (h e he)
    · push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact prod_eq_zero he (if_neg hne)
  have h2 : (1 + w / q) ^ Fintype.card E = ∑ A ∈ (univ : Finset E).powerset, (w / q) ^ #A := by
    rw [← card_univ, ← prod_const, prod_one_add]; exact sum_congr rfl fun A _ => prod_const _
  rw [h1, h2, mul_sum]
  refine sum_le_sum fun A _ => ?_
  have h3 : (q : ℝ) ^ Fintype.card V ≤ (q : ℝ) ^ #A * nc src tgt C A := by
    have := nc_ge src tgt (G := ZMod q) A
    rw [ZMod.card] at this
    rw [hc]; exact_mod_cast this
  rw [div_pow, mul_div_assoc', div_le_iff₀ (by positivity)]
  calc _ ≤ ((q : ℝ) ^ #A * nc src tgt C A) * w ^ #A := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring
end count

variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

theorem card_bonds : Fintype.card (Tor 3 n × Fin 3) = 3 * Fintype.card (Tor 3 n) := by
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm]

/-- `Z ≥ q^V (1 + w/q)^{3V}` for every field `ζ ≥ 0`. -/
theorem Zp_ge {w : ℝ} (hw : 0 < w) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    (((Fintype.card T + 1 : ℕ) : ℝ) * (1 + w / (Fintype.card T + 1 : ℕ)) ^ 3) ^ Fintype.card (Tor 3 n) ≤ Zp T 3 n w ζ := by
  have h := random_cluster_ge (bs (d := 3) (n := n)) bt (Option T) hw.le
  rw [card_bonds, Fintype.card_option, pow_mul, ← mul_pow] at h
  refine h.trans (sum_le_sum fun s _ => ?_)
  have h1 : ∏ e : Tor 3 n × Fin 3, (1 + w * if s (bs e) = s (bt e) then 1 else 0) = ∏ e : Tor 3 n × Fin 3, Wq w (s (bs e)) (s (bt e)) :=
    prod_congr rfl fun e _ => by unfold Wq; split_ifs <;> ring
  rw [h1, gw]
  refine le_mul_of_one_le_left (prod_nonneg fun e _ => (Wq_pos hw _ _).le) ?_
  rw [← Real.exp_sum]
  exact Real.one_le_exp (sum_nonneg fun x _ => mul_nonneg hζ (fav_nonneg _))

/-- The chessboard estimate for the favoured colour at one site. -/
theorem share_le [Nonempty T] {w : ℝ} (hw : 0 < w) (ζ : ℝ) :
    av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) * Zp T 3 n w ζ ^ ((Fintype.card (Tor 3 n) : ℝ)⁻¹) ≤ (1 + w) ^ 3 * Real.exp ζ := by
  classical
  set N := Fintype.card (Tor 3 n) with hN
  have hN0 : N ≠ 0 := Fintype.card_ne_zero
  have hZ := Zp_pos (T := T) (d := 3) (n := n) hw ζ
  let wt : Bool × Option T → ℝ := fun p => Real.exp (ζ * fav p.2) * if p.1 then fav p.2 else 1
  let ξ : Bool × Option T → T ⊕ Fin 2 → ℝ := fun p => vec w (0, p.2)
  have hb : ∀ u v a b, bw ξ (u, a) (v, b) = Wq w a b := fun u v a b => by
    have : bw ξ (u, a) (v, b) = bw (vec w) ((0 : ℝ), a) (0, b) := rfl
    rw [this, bw_vec hw]; simp [W]
  have hZf : ∀ h : Tor 3 n → Bool, Zf bs bt wt ξ h = ∑ s : Tor 3 n → Option T, gw w ζ s * ∏ x, if h x then fav (s x) else 1 := fun h => by
    simp only [Zf, Zfe, wt, hb, gw, prod_mul_distrib]
    exact sum_congr rfl fun s _ => by ring
  let z : Bool → ℝ := fun u => if u then (1 + w) ^ 3 * Real.exp ζ else Zp T 3 n w ζ ^ ((N : ℝ)⁻¹)
  have hz : ∀ u, 0 < z u := fun u => by cases u <;> simp only [z] <;> positivity
  have hc : ∀ u, |Zf (bs (d := 3) (n := n)) bt wt ξ (fun _ => u)| = z u ^ Fintype.card (Tor 3 n) := by
    intro u
    rw [hZf]
    cases u
    · simp only [Bool.false_eq_true, if_false, prod_const_one, mul_one, z]
      rw [← hN, Real.rpow_inv_natCast_pow hZ.le hN0]; exact abs_of_pos hZ
    · simp only [if_true, z]
      rw [sum_eq_single (fun _ => none)]
      · have h1 : gw w ζ (fun _ : Tor 3 n => (none : Option T)) = Real.exp ζ ^ N * (1 + w) ^ (3 * N) := by
          simp only [gw, fav, mul_one, prod_const, card_univ, Wq, if_true, card_bonds, hN]
        simp only [fav, prod_const_one, mul_one]
        rw [h1, abs_of_pos (by positivity), mul_pow, ← pow_mul]; ring
      · intro s _ hs
        obtain ⟨x, hx⟩ : ∃ x, s x ≠ none := by by_contra h; push Not at h; exact hs (funext h)
        refine mul_eq_zero_of_right _ (prod_eq_zero (mem_univ x) ?_)
        rcases h : s x with _ | a
        · exact absurd h hx
        · rfl
      · exact fun h => absurd (mem_univ _) h
  have key := torus_chessboard wt ξ z hz hc fun x => decide (x = 0)
  have h1 : Zf bs bt wt ξ (fun x : Tor 3 n => decide (x = 0)) = av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) * Zp T 3 n w ζ := by
    rw [hZf, av, div_mul_cancel₀ _ hZ.ne']
    refine sum_congr rfl fun s _ => ?_
    simp only [decide_eq_true_eq, prod_ite_eq', mem_univ, if_true]
  have h2 : ∏ x : Tor 3 n, z (decide (x = 0)) = (1 + w) ^ 3 * Real.exp ζ * (Zp T 3 n w ζ ^ ((N : ℝ)⁻¹)) ^ (N - 1) := by
    rw [← mul_prod_erase univ _ (mem_univ (0 : Tor 3 n))]
    congr 1
    · simp [z]
    · have e1 : ∀ x ∈ univ.erase (0 : Tor 3 n), z (decide (x = 0)) = Zp T 3 n w ζ ^ ((N : ℝ)⁻¹) := fun x hx => by
        simp [z, ne_of_mem_erase hx]
      rw [prod_congr rfl e1, prod_const, card_erase_of_mem (mem_univ _), card_univ]
  rw [h1, h2] at key
  have h3 := (le_abs_self _).trans key
  set r := Zp T 3 n w ζ ^ ((N : ℝ)⁻¹) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hZ _
  have h4 : Zp T 3 n w ζ = r * r ^ (N - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 hN0), hr, Real.rpow_inv_natCast_pow hZ.le hN0]
  rw [h4, ← mul_assoc] at h3
  exact le_of_mul_le_mul_right h3 (pow_pos hr0 _)

/-- `T_q(w) = (1 + w)³ / (q (1 + w/q)³)`. -/
noncomputable def Tq (q w : ℝ) : ℝ := (1 + w) ^ 3 / (q * (1 + w / q) ^ 3)

theorem av_le_T [Nonempty T] {w : ℝ} (hw : 0 < w) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) ≤ Tq (Fintype.card T + 1 : ℕ) w * Real.exp ζ := by
  have h1 := share_le (T := T) (n := n) hw ζ
  have h2 := Zp_ge (T := T) (n := n) hw hζ
  set B : ℝ := ((Fintype.card T + 1 : ℕ) : ℝ) * (1 + w / (Fintype.card T + 1 : ℕ)) ^ 3 with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have hN0 : Fintype.card (Tor 3 n) ≠ 0 := Fintype.card_ne_zero
  have h3 : B ≤ Zp T 3 n w ζ ^ ((Fintype.card (Tor 3 n) : ℝ)⁻¹) := by
    rw [← Real.pow_rpow_inv_natCast hB0.le hN0]
    exact Real.rpow_le_rpow (by positivity) h2 (by positivity)
  have h4 : 0 ≤ av w ζ (fun s : Tor 3 n → Option T => fav (s 0)) := by
    rw [← av_const (T := T) (d := 3) (n := n) hw ζ 0]; exact av_mono hw ζ fun s => fav_nonneg _
  rw [Tq, ← hB, div_mul_eq_mul_div, le_div_iff₀ hB0]
  exact (mul_le_mul_of_nonneg_left h3 h4).trans h1

/-- `θ(β) ≤ T_q(w)`. -/
theorem theta_le_T {m : ℕ} (hm : 1 ≤ m) {p : ℝ → ℝ → ℝ} {θ : ℝ → ℝ} (hp : IsPressure (m + 1) p) (hθ : IsDensity p θ)
    {β : ℝ} (hβ : 0 < β) : θ β ≤ Tq (m + 1 : ℕ) (Real.exp β - 1) := by
  have hT : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set w := Real.exp β - 1 with hwdef
  have hw : 0 < w := by have := Real.add_one_lt_exp hβ.ne'; linarith
  have hT0 : 0 ≤ Tq (m + 1 : ℕ) w := by unfold Tq; positivity
  have h1 : ∀ ζ, 0 < ζ → (p β ζ - p β 0) / ζ ≤ Tq (m + 1 : ℕ) w * Real.exp ζ := by
    intro ζ hζ
    have ht : ∀ ζ, Tendsto (fun k : ℕ => (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) w ζ)) atTop (𝓝 (p β ζ)) := fun ζ => by
      refine ((tendsto_add_atTop_iff_nat 1).2 (hp β ζ)).congr fun k => ?_
      exact press_eq m (2 ^ (k + 1)) (2 ^ k) (pow_succ' 2 k) β ζ
    refine le_of_tendsto' (((ht ζ).sub (ht 0)).div_const ζ) fun k => ?_
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope (fun ζ => (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) w ζ)) _ hζ
      (fun z _ => (deriv_one (T := Fin m) (n := 2 ^ k) hw z).continuousAt.continuousWithinAt) fun z _ => deriv_one (T := Fin m) (n := 2 ^ k) hw z
    rw [sub_zero] at hc'
    rw [← hc', av_share]
    have := av_le_T (T := Fin m) (n := 2 ^ k) hw hc.1.le
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hc.2.le) hT0)
  have h2 : Tendsto (fun ζ => Tq (m + 1 : ℕ) w * Real.exp ζ) (𝓝[>] 0) (𝓝 (Tq (m + 1 : ℕ) w)) := by
    have : ContinuousAt (fun ζ => Tq (m + 1 : ℕ) w * Real.exp ζ) 0 := by fun_prop
    have h := this.tendsto
    simp only [Real.exp_zero, mul_one] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto_of_tendsto (hθ β hβ) h2 ?_
  filter_upwards [self_mem_nhdsWithin] with ζ hζ using h1 ζ hζ

end Potts
