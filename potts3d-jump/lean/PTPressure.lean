/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTFormula

/-!
# The pressure and the density exist

* `press_double`: `|press q (2 L) - press q L| ≤ 3 |β| / L`: the torus of side `2 L` is cut into `8` cubes of side `L`, each closed to a torus;
* `exists_pressure`: the limit along `L = 2^k` exists;
* `exists_density`: the slopes `(p β ζ - p β 0) / ζ` do not decrease in `ζ`, so they have a limit for `ζ ↓ 0`; it is at least `1/q`.
-/

open Finset Filter Topology

namespace Potts

section doubling
variable {L : ℕ} [NeZero L] {q : ℕ}

/-- Position in the half ring, and which half. -/
def halfF (z : ZMod (2 * L)) : ZMod L × Bool := ((z.val : ZMod L), decide (L ≤ z.val))

theorem halfF_bij : Function.Bijective (halfF (L := L)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · intro z z' h
    have h1 := ZMod.val_lt z
    have h2 := ZMod.val_lt z'
    simp only [halfF, Prod.mk.injEq, decide_eq_decide] at h
    have h3 := (ZMod.natCast_eq_natCast_iff _ _ _).1 h.1
    unfold Nat.ModEq at h3
    apply ZMod.val_injective
    by_cases hz : L ≤ z.val
    · have hz' := h.2.1 hz
      rw [Nat.mod_eq_sub_mod hz, Nat.mod_eq_sub_mod hz', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
      omega
    · have hz' : ¬ L ≤ z'.val := fun h' => hz (h.2.2 h')
      rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h3
  · simp [ZMod.card, mul_comm]

noncomputable def halfE : ZMod (2 * L) ≃ ZMod L × Bool := Equiv.ofBijective halfF halfF_bij

theorem half_succ (z : ZMod (2 * L)) (h1 : z.val ≠ L - 1) (h2 : z.val ≠ 2 * L - 1) :
    halfF (z + 1) = ((halfF z).1 + 1, (halfF z).2) := by
  have h0 := NeZero.ne L
  simp only [halfF, val_succ z h2, Prod.mk.injEq, decide_eq_decide]
  constructor
  · push_cast; rfl
  · omega

/-- A site of the large torus is a site of the small one and a cube. -/
noncomputable def cubeE : Site (2 * L) ≃ Site L × (Fin 3 → Bool) :=
  (Equiv.piCongrRight fun _ => halfE).trans (Equiv.arrowProdEquivProdArrow (Fin 3) (fun _ => ZMod L) (fun _ => Bool))

theorem cubeE_one (x : Site (2 * L)) (i : Fin 3) : (cubeE x).1 i = (halfF (x i)).1 := rfl
theorem cubeE_two (x : Site (2 * L)) (i : Fin 3) : (cubeE x).2 i = (halfF (x i)).2 := rfl

theorem cube_succ (x : Site (2 * L)) (i : Fin 3) (h1 : (x i).val ≠ L - 1) (h2 : (x i).val ≠ 2 * L - 1) :
    cubeE (x + Pi.single i 1) = ((cubeE x).1 + Pi.single i 1, (cubeE x).2) := by
  have h := half_succ (x i) h1 h2
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · rw [cubeE_one]
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, h, cubeE_one]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, cubeE_one]
  · rw [cubeE_two]
    by_cases hj : j = i
    · subst hj; simp only [Pi.add_apply, Pi.single_eq_same, h, cubeE_two]
    · simp only [Pi.add_apply, Pi.single_eq_of_ne hj, add_zero, cubeE_two]

/-- The sites next to a face in direction `i`. -/
noncomputable def face (L : ℕ) [NeZero L] (i : Fin 3) : Finset (Site (2 * L)) := univ.filter fun x => (x i).val = L - 1 ∨ (x i).val = 2 * L - 1

theorem card_face (i : Fin 3) : #(face L i) ≤ 8 * L ^ 2 := by
  classical
  let S : Finset (ZMod (2 * L)) := univ.filter fun z => z.val = L - 1 ∨ z.val = 2 * L - 1
  have hS : #S ≤ 2 := by
    have : S ⊆ {((L - 1 : ℕ) : ZMod (2 * L)), ((2 * L - 1 : ℕ) : ZMod (2 * L))} := by
      intro z hz
      rw [mem_filter] at hz
      rw [mem_insert, mem_singleton]
      rcases hz.2 with h | h
      · left; rw [← h, ZMod.natCast_zmod_val]
      · right; rw [← h, ZMod.natCast_zmod_val]
    exact (card_le_card this).trans card_le_two
  have h1 : face L i = Fintype.piFinset fun j => if j = i then S else univ := by
    ext x
    simp only [face, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j; by_cases hj : j = i
      · subst hj; simp [S, h]
      · simp [hj]
    · intro h; have := h i; simpa [S] using this
  rw [h1, Fintype.card_piFinset]
  have h2 : ∀ j, #(if j = i then S else univ) = if j = i then #S else 2 * L := fun j => by split_ifs <;> simp [ZMod.card]
  simp only [h2]
  have h3 : ∏ j : Fin 3, (if j = i then #S else 2 * L) = #S * (2 * L) ^ 2 := by
    fin_cases i <;> simp [Fin.prod_univ_three] <;> ring
  rw [h3]; nlinarith [Nat.zero_le (L ^ 2)]

/-- A sum over the cubes and their sites is a sum over the large torus. -/
theorem sum_cube (F : Site L → (Fin 3 → Bool) → ℝ) : ∑ b, ∑ y, F y b = ∑ x : Site (2 * L), F (cubeE x).1 (cubeE x).2 := by
  rw [sum_comm, ← Fintype.sum_prod_type' F]
  exact (Equiv.sum_comp cubeE fun p : Site L × (Fin 3 → Bool) => F p.1 p.2).symm

theorem cubeE_symm_eta (x : Site (2 * L)) : cubeE.symm ((cubeE x).1, (cubeE x).2) = x := cubeE.symm_apply_apply x

theorem bonds_cubes (s : Site (2 * L) → Fin q) :
    ∑ b : Fin 3 → Bool, (equalBonds (fun y : Site L => s (cubeE.symm (y, b))) : ℝ)
      = ∑ i : Fin 3, ∑ x : Site (2 * L), if s x = s (cubeE.symm ((cubeE x).1 + Pi.single i 1, (cubeE x).2)) then (1 : ℝ) else 0 := by
  simp only [equalBonds]; push_cast
  refine (sum_cube fun y b => ∑ i : Fin 3, if s (cubeE.symm (y, b)) = s (cubeE.symm (y + Pi.single i 1, b)) then (1 : ℝ) else 0).trans ?_
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun x _ => ?_
  rw [cubeE_symm_eta]

theorem bonds_dir (s : Site (2 * L) → Fin q) (i : Fin 3) :
    |∑ x : Site (2 * L), (if s x = s (x + Pi.single i 1) then (1 : ℝ) else 0)
      - ∑ x : Site (2 * L), if s x = s (cubeE.symm ((cubeE x).1 + Pi.single i 1, (cubeE x).2)) then (1 : ℝ) else 0| ≤ 8 * (L : ℝ) ^ 2 := by
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h4 : ∀ x : Site (2 * L), |(if s x = s (x + Pi.single i 1) then (1 : ℝ) else 0)
      - if s x = s (cubeE.symm ((cubeE x).1 + Pi.single i 1, (cubeE x).2)) then (1 : ℝ) else 0| ≤ if x ∈ face L i then 1 else 0 := by
    intro x
    by_cases hx : x ∈ face L i
    · rw [if_pos hx]; split_ifs <;> norm_num
    · have h5 : ¬ ((x i).val = L - 1 ∨ (x i).val = 2 * L - 1) := fun h => hx (by rw [face, mem_filter]; exact ⟨mem_univ _, h⟩)
      push Not at h5
      rw [← cube_succ x i h5.1 h5.2, Equiv.symm_apply_apply, sub_self, abs_zero, if_neg hx]
  refine (sum_le_sum fun x _ => h4 x).trans ?_
  rw [sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast card_face i

/-- The energy of the large torus is the sum over the cubes, up to the faces. -/
theorem bonds_double (s : Site (2 * L) → Fin q) :
    |(equalBonds s : ℝ) - ∑ b : Fin 3 → Bool, (equalBonds (fun y : Site L => s (cubeE.symm (y, b))) : ℝ)| ≤ 24 * (L : ℝ) ^ 2 := by
  have h2 : (equalBonds s : ℝ) = ∑ i : Fin 3, ∑ x : Site (2 * L), if s x = s (x + Pi.single i 1) then (1 : ℝ) else 0 := by
    simp only [equalBonds]; push_cast; rw [sum_comm]
  rw [bonds_cubes, h2, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => bonds_dir s i).trans (le_of_eq ?_))
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; push_cast; ring

theorem favoured_double (s : Site (2 * L) → Fin q) :
    (favoured s : ℝ) = ∑ b : Fin 3 → Bool, (favoured (fun y : Site L => s (cubeE.symm (y, b))) : ℝ) := by
  simp only [favoured]; push_cast
  refine Eq.trans ?_ (sum_cube fun y b => if ((s (cubeE.symm (y, b)) : Fin q) : ℕ) = 0 then (1 : ℝ) else 0).symm
  refine sum_congr rfl fun x _ => ?_
  rw [cubeE_symm_eta]

theorem Z_pos (hq : 1 ≤ q) (β ζ : ℝ) : 0 < Z q L β ζ := by
  haveI : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  exact sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty

theorem Z_pow (β ζ : ℝ) : Z q L β ζ ^ 8 = ∑ s : Site (2 * L) → Fin q,
    Real.exp (β * ∑ b : Fin 3 → Bool, (equalBonds (fun y : Site L => s (cubeE.symm (y, b))) : ℝ) + ζ * favoured s) := by
  have h1 : Z q L β ζ ^ 8 = ∑ t : (Fin 3 → Bool) → Site L → Fin q, ∏ b, Real.exp (β * equalBonds (t b) + ζ * favoured (t b)) := by
    refine Eq.trans ?_ (Fintype.prod_sum fun (_ : Fin 3 → Bool) (u : Site L → Fin q) => Real.exp (β * equalBonds u + ζ * favoured u))
    rw [prod_const, card_univ, show Fintype.card (Fin 3 → Bool) = 8 by simp]; rfl
  let ε : (Site (2 * L) → Fin q) ≃ ((Fin 3 → Bool) → Site L → Fin q) :=
    { toFun := fun s b y => s (cubeE.symm (y, b))
      invFun := fun t x => t (cubeE x).2 (cubeE x).1
      left_inv := fun s => by funext x; simp
      right_inv := fun t => by funext b y; simp }
  rw [h1]
  refine (Fintype.sum_equiv ε _ _ fun s => ?_).symm
  rw [← Real.exp_sum, sum_add_distrib, ← mul_sum, ← mul_sum, favoured_double]; rfl

theorem press_double (hq : 1 ≤ q) (β ζ : ℝ) : |press q (2 * L) β ζ - press q L β ζ| ≤ 3 * |β| / L := by
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  have hZ := Z_pos (L := L) hq β ζ
  have hZ2 := Z_pos (L := 2 * L) hq β ζ
  set D : ℝ := |β| * (24 * (L : ℝ) ^ 2) with hD
  have hb : ∀ s : Site (2 * L) → Fin q, |β * (equalBonds s : ℝ)
      - β * ∑ b : Fin 3 → Bool, (equalBonds (fun y : Site L => s (cubeE.symm (y, b))) : ℝ)| ≤ D := fun s => by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left (bonds_double s) (abs_nonneg _)
  have h1 : Z q (2 * L) β ζ ≤ Real.exp D * Z q L β ζ ^ 8 := by
    rw [Z_pow, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hb s)).2])
  have h2 : Z q L β ζ ^ 8 ≤ Real.exp D * Z q (2 * L) β ζ := by
    rw [Z_pow, Z, mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith [(abs_le.1 (hb s)).1])
  have l1 := Real.log_le_log hZ2 h1
  have l2 := Real.log_le_log (pow_pos hZ 8) h2
  rw [Real.log_mul (Real.exp_pos _).ne' (pow_pos hZ 8).ne', Real.log_exp, Real.log_pow] at l1
  rw [Real.log_mul (Real.exp_pos _).ne' hZ2.ne', Real.log_exp, Real.log_pow] at l2
  push_cast at l1 l2
  have h3 : press q (2 * L) β ζ - press q L β ζ = (Real.log (Z q (2 * L) β ζ) - 8 * Real.log (Z q L β ζ)) / (8 * (L : ℝ) ^ 3) := by
    simp only [press]; push_cast; field_simp; ring
  have h4 : 3 * |β| / L = D / (8 * (L : ℝ) ^ 3) := by rw [hD]; field_simp; ring
  rw [h3, h4, abs_div, abs_of_pos (show (0 : ℝ) < 8 * (L : ℝ) ^ 3 by positivity)]
  exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) (by positivity)
end doubling

theorem press_double' {q L L' : ℕ} [NeZero L] [NeZero L'] (h : L' = 2 * L) (hq : 1 ≤ q) (β ζ : ℝ) :
    |press q L' β ζ - press q L β ζ| ≤ 3 * |β| / L := by subst h; exact press_double hq β ζ

/-- **The pressure exists.** -/
theorem exists_pressure {q : ℕ} (hq : 1 ≤ q) : ∃ p, IsPressure q p := by
  have h : ∀ β ζ, ∃ a, Tendsto (fun k : ℕ => press q (2 ^ k) β ζ) atTop (𝓝 a) := by
    intro β ζ
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (1 / 2) (3 * |β|) (by norm_num) fun k => ?_)
    rw [dist_comm, Real.dist_eq]
    refine (press_double' (pow_succ' 2 k) hq β ζ).trans (le_of_eq ?_)
    push_cast; rw [one_div, inv_pow, div_eq_mul_inv]
  choose p hp using h
  exact ⟨p, hp⟩

section density
variable {T : Type*} [Fintype T] [DecidableEq T] {n : ℕ} [NeZero n]

/-- Without field every colour has the share `1/q`. -/
theorem av_zero_field {w : ℝ} (hw : 0 < w) : av w 0 (fun s : Tor 3 n → Option T => fav (s 0)) = 1 / (Fintype.card T + 1 : ℕ) := by
  have h1 : ∀ a : Option T, av w 0 (fun s : Tor 3 n → Option T => if s 0 = a then (1 : ℝ) else 0)
      = av w 0 fun s : Tor 3 n → Option T => if s 0 = none then (1 : ℝ) else 0 := by
    intro a
    unfold av
    congr 1
    refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl _) (Equiv.swap a none)) _ _ fun s => ?_
    have e1 : ∀ x, (Equiv.arrowCongr (Equiv.refl (Tor 3 n)) (Equiv.swap a none)) s x = Equiv.swap a none (s x) := fun x => rfl
    have e2 : gw w 0 ((Equiv.arrowCongr (Equiv.refl (Tor 3 n)) (Equiv.swap a none)) s) = gw w 0 s := by
      simp only [gw, zero_mul, Real.exp_zero, prod_const_one, one_mul, e1, Wq, EmbeddingLike.apply_eq_iff_eq]
    rw [e2]
    congr 1
    show (if s 0 = a then (1 : ℝ) else 0) = if Equiv.swap a none (s 0) = none then 1 else 0
    simp only [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
  have h2 : ∑ a : Option T, av w 0 (fun s : Tor 3 n → Option T => if s 0 = a then (1 : ℝ) else 0) = 1 := by
    rw [← av_sum]
    simp only [sum_ite_eq, mem_univ, if_true]
    exact av_const hw 0 1
  rw [sum_congr rfl fun a _ => h1 a, sum_const, card_univ, Fintype.card_option, nsmul_eq_mul] at h2
  have h3 : ∀ a : Option T, fav a = if a = none then (1 : ℝ) else 0 := fun a => by rcases a with _ | a <;> simp [fav]
  simp only [h3]
  rw [eq_div_iff (by positivity)]; linarith
end density

/-- **The density exists**, and it is at least `1/q`. -/
theorem exists_density {m : ℕ} {p : ℝ → ℝ → ℝ} (hp : IsPressure (m + 1) p) :
    ∃ θ : ℝ → ℝ, IsDensity p θ ∧ ∀ β, 0 < β → 1 / (m + 1 : ℕ) ≤ θ β := by
  have h : ∀ β, 0 < β → ∃ t, Tendsto (fun ζ => (p β ζ - p β 0) / ζ) (𝓝[>] 0) (𝓝 t) ∧ 1 / (m + 1 : ℕ) ≤ t := by
    intro β hβ
    set w := Real.exp β - 1 with hwdef
    have hw : 0 < w := by have := Real.add_one_lt_exp hβ.ne'; linarith
    let f : ℕ → ℝ → ℝ := fun k ζ => (Vo 3 (2 ^ k))⁻¹ * Real.log (Zp (Fin m) 3 (2 ^ k) w ζ)
    let g : ℕ → ℝ → ℝ := fun k ζ => av w ζ fun s : Tor 3 (2 ^ k) → Option (Fin m) => share s
    have hd : ∀ k ζ, HasDerivAt (f k) (g k ζ) ζ := fun k ζ => deriv_one hw ζ
    have hmono : ∀ k, Monotone (g k) := fun k =>
      monotone_of_hasDerivAt_nonneg (fun ζ => deriv_two hw ζ) fun ζ => mul_nonneg Vo_pos.le (var_nonneg hw ζ)
    have ht : ∀ ζ, Tendsto (fun k => f k ζ) atTop (𝓝 (p β ζ)) := fun ζ => by
      refine ((tendsto_add_atTop_iff_nat 1).2 (hp β ζ)).congr fun k => ?_
      exact press_eq m (2 ^ (k + 1)) (2 ^ k) (pow_succ' 2 k) β ζ
    have mvt : ∀ k {x y : ℝ}, x < y → ∃ c ∈ Set.Ioo x y, g k c = (f k y - f k x) / (y - x) := fun k x y hxy =>
      exists_hasDerivAt_eq_slope (f k) (g k) hxy (fun z _ => (hd k z).continuousAt.continuousWithinAt) fun z _ => hd k z
    have h0 : ∀ k, g k 0 = 1 / (m + 1 : ℕ) := fun k => by
      show av w 0 _ = _
      rw [av_share, av_zero_field hw, Fintype.card_fin]
    have low : ∀ ζ, 0 < ζ → 1 / (m + 1 : ℕ) ≤ (p β ζ - p β 0) / ζ := fun ζ hζ => by
      refine ge_of_tendsto' (((ht ζ).sub (ht 0)).div_const ζ) fun k => ?_
      obtain ⟨c, hc, hc'⟩ := mvt k hζ
      rw [sub_zero] at hc'
      rw [← hc', ← h0 k]; exact hmono k hc.1.le
    have slope : MonotoneOn (fun ζ => (p β ζ - p β 0) / ζ) (Set.Ioi 0) := by
      intro x hx y hy hxy
      have hx0 : 0 < x := hx
      have hy0 : 0 < y := hy
      rcases hxy.eq_or_lt with h | hlt
      · rw [h]
      refine le_of_tendsto_of_tendsto' (((ht x).sub (ht 0)).div_const x) (((ht y).sub (ht 0)).div_const y) fun k => ?_
      obtain ⟨c, hc, hc'⟩ := mvt k hx0
      obtain ⟨e, he, he'⟩ := mvt k hlt
      have hce := hmono k (hc.2.le.trans he.1.le)
      rw [sub_zero] at hc'
      rw [← hc', le_div_iff₀ hy0]
      have e1 : f k x - f k 0 = g k c * x := by rw [hc', div_mul_cancel₀ _ hx0.ne']
      have e2 : f k y - f k x = g k e * (y - x) := by rw [he', div_mul_cancel₀ _ (sub_pos.2 hlt).ne']
      nlinarith [mul_le_mul_of_nonneg_right hce (sub_pos.2 hlt).le]
    have hbdd : BddBelow ((fun ζ => (p β ζ - p β 0) / ζ) '' Set.Ioi 0) := ⟨1 / (m + 1 : ℕ), by rintro _ ⟨ζ, hζ, rfl⟩; exact low ζ hζ⟩
    have hlim := slope.tendsto_nhdsGT hbdd
    exact ⟨_, hlim, ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with ζ hζ using low ζ hζ)⟩
  classical
  refine ⟨fun β => if hβ : 0 < β then (h β hβ).choose else 0, fun β hβ => ?_, fun β hβ => ?_⟩
  · simp only [dif_pos hβ]; exact (h β hβ).choose_spec.1
  · simp only [dif_pos hβ]; exact (h β hβ).choose_spec.2

end Potts
