import Heat.Electron
import Heat.OrderD

/-!
# Order of electron pairs at every temperature `0 < T ≤ 2.5 t` (`K = 0`)

`order_model`: the mean of the squared correlation over all pairs of vertices is at least `Bl u - ...`, `u = T / t`. `pairOrderAboveZero_zero`: the theorem.
For each temperature a positive lower bound; it goes to zero like `T²` for `T → 0`, because only the constant function of the time is used.
-/

open Finset
open scoped ComplexConjugate InnerProductSpace
open PairOrder (Electrons)

namespace Heat

theorem slots_five : (slots 5).length = 17 := rfl
theorem wv_true (J T : ℝ) : wv 5 J T true = (1 / 4) ^ 17 := by unfold wv; rw [if_pos rfl, slots_five]
theorem wv_false (J T : ℝ) : wv 5 J T false = 262143 * (1 / 4) ^ 17 * Real.exp (-(J / T)) := by
  unfold wv; rw [if_neg (by simp), slots_five, card_Cf]; push_cast; norm_num

/-- The order in the model of spins and signs. -/
theorem order_model {r : ℕ} [NeZero r] (hr : 5000000000 ≤ r) {T t J : ℝ} (ht : 0 < t) (hT : 0 < T) (hu : T / t ≤ 5 / 2) (hJ : 40 * t ≤ J) :
    Bl (T / t) ≤ (∑ x : Vertex (2 * r), ∑ y : Vertex (2 * r), Mn 5 (1 / T) (2 * t) (wv 5 J T) fun g c => gg (M := 5) (1 / T) (2 * t) g c x y ^ 2) / (((2 * r : ℕ) : ℝ) ^ 3) ^ 2 := by
  set u := T / t with hud
  have hu0 : 0 < u := by positivity
  have hw1 : 0 < wv 5 J T true := by rw [wv_true]; positivity
  have hw0 : 0 ≤ wv 5 J T false := by rw [wv_false]; positivity
  have hβ : 0 < 1 / T := by positivity
  have hl : 0 < 2 * t := by positivity
  have hs : 1 / T * (2 * t) = 2 / u := by rw [hud]; field_simp
  have hne : ∀ b : Bond 3 (2 * r), b.1 ≠ head b := by
    intro b h
    have h1 := congrFun h b.2
    have h2 : head b b.2 = b.1 b.2 + 1 := by unfold head ev; simp
    rw [h2] at h1
    have h3 : (1 : ZMod (2 * r)) = 0 := by have := h1.symm; simpa using this
    have h4 := congrArg ZMod.val h3
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at h4; exact one_ne_zero h4
  have hW := Potts.LS.green_le_sharp (h := r) hr
  have main := order_sum (M := 5) hw1 hw0 hβ hl hW
  refine le_trans ?_ main
  set e := em 5 (1 / T) (2 * t) (wv 5 J T) (2 * r) with he
  set p := pm 5 (1 / T) (2 * t) (wv 5 J T) (2 * r)
  set G := Gm 5 (1 / T) (2 * t) (wv 5 J T) (2 * r)
  have hp : 2 * e ≤ (1 - p) * (17 / 2) := pm_le hw1 hw0 fun g c x => gg_diag (1 / T) (2 * t) g c x
  -- the energy
  have hE := em_ge (M := 5) (L := 2 * r) (β := 1 / T) (lam := 2 * t) hw1 hw0 hne
  rw [hs, ← he] at hE
  have hJT : 16 ≤ J / T := by
    rw [le_div_iff₀ hT]; have : T ≤ 5 / 2 * t := by rw [hud, div_le_iff₀ ht] at hu; exact hu
    nlinarith
  have hlog : Real.log ((wv 5 J T true + wv 5 J T false) / wv 5 J T true) ≤ 296 / 10000 := by
    have e1 : (wv 5 J T true + wv 5 J T false) / wv 5 J T true = 1 + 262143 * Real.exp (-(J / T)) := by rw [wv_true, wv_false]; field_simp
    rw [e1]; have h1 := Real.log_le_sub_one_of_pos (show 0 < 1 + 262143 * Real.exp (-(J / T)) by positivity)
    have h2 := broken hJT; linarith
  have hV : (1000000 : ℝ) ≤ ((2 * r : ℕ) : ℝ) ^ 3 := by
    have h1 : (100 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 100 ≤ 2 * r)
    calc (1000000 : ℝ) = 100 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) h1 3
  have l2 := Real.log_two_lt_d9
  have l20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hV2 : Real.log 2 / ((2 * r : ℕ) : ℝ) ^ 3 ≤ 1 / 1000000 := by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hem : 3125 / 1000 - 434455 / 1000000 * u ≤ e := by
    have h1 : 75 / u - 1042681 / 100000 ≤ 24 / u * e := by
      push_cast at hE hV2
      have a1 : 3 / 2 * (2 / u) * (5 : ℝ) ^ 2 = 75 / u := by ring
      have a2 : 12 * (2 / u) * e = 24 / u * e := by ring
      rw [a1, a2] at hE; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hu0.le
    have a3 : u * (24 / u * e) = 24 * e := by field_simp
    have a4 : u * (75 / u - 1042681 / 100000) = 75 - 1042681 / 100000 * u := by field_simp
    rw [a3, a4] at h2; linarith
  have e0p : 0 < 3125 / 1000 - 434455 / 1000000 * u := by linarith
  -- the local term, in two cases
  rw [hs]
  have form : G ^ 2 - 25287 / 100000 * ((1 + 2 * p) / (2 / u) ^ 2 + 2 * G / (2 / u)) = G ^ 2 - 25287 / 100000 * ((1 + 2 * p) * (u ^ 2 / 4) + 2 * G * (u / 2)) := by field_simp; ring
  rw [form]
  rcases le_total u 2 with h | h
  · obtain ⟨b1, b2⟩ := piece_low hu0 h (le_refl (3125 / 1000 - 434455 / 1000000 * u))
    have hG : e * (7 * u / 30) ≤ G := by
      have h1 := Gm_ge (M := 5) (L := 2 * r) (β := 1 / T) (lam := 2 * t) hw1 hw0 hne hβ (al := 7 * u / 15) (ka := 7 * u ^ 2 / 90) (by positivity) (by linarith) fun s h0 => by
        have := tangent_high h0 (y := u / 3) (by positivity) (by linarith); linarith
      rw [hs, ← he] at h1
      have a : 7 * u / 15 - 3 / 2 * (7 * u ^ 2 / 90) * (2 / u) = 7 * u / 30 := by field_simp; ring
      rw [a] at h1; exact h1
    exact (min_le_left _ _).trans (b2.trans (reduce hu0 hem hp hG (by positivity) b1))
  · obtain ⟨b0, b1, b2⟩ := piece_high h hu rfl rfl
    have hG : e * (945 / 1000 - 762 / 1000 / u) ≤ G := by
      have h1 := Gm_ge (M := 5) (L := 2 * r) (β := 1 / T) (lam := 2 * t) hw1 hw0 hne hβ (al := 945 / 1000) (ka := 254 / 1000) (by norm_num) (by norm_num) fun s h0 => tangent_low h0
      rw [hs, ← he] at h1
      have a : (945 : ℝ) / 1000 - 3 / 2 * (254 / 1000) * (2 / u) = 945 / 1000 - 762 / 1000 / u := by ring
      rw [a] at h1; exact h1
    exact (min_le_right _ _).trans (b2.trans (reduce hu0 hem hp hG b0 b1))

/-- **The explicit form**: the constant is `(4 / 625) (Bl u / 2)`, `u = T / t`, `Bl u = min (u² / 100) (1 / 100)`, and the side `L` is at least `10¹⁰` and `40 / Bl u + 2`. -/
theorem order_explicit {T t J : ℝ} (ht : 0 < t) (hJ : 40 * t ≤ J) (hT : T / t ∈ Set.Ioc 0 (5 / 2)) {L : ℕ} [NeZero L] (hL : max 10000000000 (⌈40 / Bl (T / t)⌉₊ + 1) ≤ L) (hev : Even L)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] {c : Orb 5 L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac) :
    4 / 625 * (Bl (T / t) / 2) ≤ (∑ x : Vertex L, ∑ y : Vertex L, thermal T (ham c J 0 t) (star (pairOp c x) * pairOp c y)) / ((L : ℝ) ^ 3) ^ 2 := by
  obtain ⟨hT0, hT1⟩ := hT
  have hTp : 0 < T := by have := mul_pos hT0 ht; rwa [div_mul_cancel₀ _ ht.ne'] at this
  have hB := Bl_pos hT0
  obtain ⟨r, hr⟩ := hev
  obtain rfl : L = 2 * r := by omega
  have hL1 : 10000000000 ≤ 2 * r := (le_max_left _ _).trans hL
  have hL2 : ⌈40 / Bl (T / t)⌉₊ + 1 ≤ 2 * r := (le_max_right _ _).trans hL
  haveI : NeZero r := ⟨by omega⟩
  have om := order_model (r := r) (by omega) ht hTp hT1 hJ
  set V : ℝ := ((2 * r : ℕ) : ℝ) ^ 3 with hV
  have hV0 : 0 < V := Lpos3
  have hVB : 40 / Bl (T / t) ≤ V := by
    have h1 : 40 / Bl (T / t) ≤ ((2 * r : ℕ) : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈40 / Bl (T / t)⌉₊ ≤ 2 * r))
    have h2 : (1 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * r)
    refine h1.trans ?_; rw [hV]; nlinarith [mul_self_nonneg (((2 * r : ℕ) : ℝ) - 1), mul_nonneg (sub_nonneg.2 h2) (sub_nonneg.2 h2)]
  rw [le_div_iff₀ (by positivity)] at om
  have hne : ∀ (v : Vertex (2 * r)) (j : Fin 3), v ≠ v + unit j := by
    intro v j h
    have h1 := congrFun h j
    have h3 : (1 : ZMod (2 * r)) = 0 := by
      have h2 : (v + unit j : Vertex (2 * r)) j = v j + 1 := by unfold unit; simp
      rw [h2] at h1; simpa using h1.symm
    have h4 := congrArg ZMod.val h3
    rw [ZMod.val_zero, ZMod.val_one'' (by omega)] at h4; exact one_ne_zero h4
  have hw1 : 0 < wv 5 J T true := by rw [wv_true]; positivity
  have hw0 : 0 ≤ wv 5 J T false := by rw [wv_false]; positivity
  set F : Vertex (2 * r) → Vertex (2 * r) → ℝ := fun x y => Mn 5 (1 / T) (2 * t) (wv 5 J T) fun g s => gg (M := 5) (1 / T) (2 * t) g s x y ^ 2 with hF
  have diag : ∀ x, F x x ≤ 20 := by
    intro x
    have : Mn (L := 2 * r) 5 (1 / T) (2 * t) (wv 5 J T) (fun _ _ => (20 : ℝ)) = 20 := Mn_const hw1 hw0 20
    rw [← this]; refine Mn_mono hw1 hw0 fun g s => ?_
    have a := gg_diag (1 / T) (2 * t) g s x
    have b := (gg_abs (M := 5) (β := 1 / T) (lam := 2 * t) g s x x).2
    nlinarith
  have low : ∀ x y : Vertex (2 * r), 4 / 625 * (F x y - if x = y then 20 else 0) ≤ thermal T (ham c J 0 t) (star (pairOp c x) * pairOp c y) := by
    intro x y
    by_cases h : x = y
    · subst h; rw [if_pos rfl]; have := diag x; have := thermal_diag he J t T (pairOp c x); linarith
    · rw [if_neg h, sub_zero, thermal_eq he hne J t T h]; refine le_of_eq ?_; norm_num [hF]
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ (sum_le_sum fun x (_ : x ∈ univ) => sum_le_sum fun y (_ : y ∈ univ) => low x y)
  simp only [← mul_sum, sum_sub_distrib, sum_ite_eq, mem_univ, if_true]
  rw [sum_const, card_univ, nsmul_eq_mul, card_V, ← hV]
  have h40 : 40 ≤ Bl (T / t) * V := by rw [div_le_iff₀ hB] at hVB; linarith
  have : 40 * V ≤ Bl (T / t) * V ^ 2 := by nlinarith
  linarith

/-- **Order of electron pairs at every temperature `0 < T ≤ 2.5 t`**, for `M = 5`, `J ≥ 40 t`, `K = 0`, in the limit of infinite volume:
for each temperature a positive lower bound. -/
theorem pairOrderAboveZero_zero : PairOrderAboveZero 0 := by
  intro T t J ht hJ hT
  have hB := Bl_pos hT.1
  exact ⟨4 / 625 * (Bl (T / t) / 2), by positivity, max 10000000000 (⌈40 / Bl (T / t)⌉₊ + 1), fun L _ hL hev H _ _ _ _ c vac he => order_explicit ht hJ hT hL hev he⟩

/-- **One number for all temperatures `t ≤ T ≤ 2.5 t`**: `3.2 · 10⁻⁵`, for every even `L ≥ 10¹⁰`. -/
theorem order_interval {T t J : ℝ} (ht : 0 < t) (hJ : 40 * t ≤ J) (hT : T / t ∈ Set.Icc 1 (5 / 2)) {L : ℕ} [NeZero L] (hL : 10000000000 ≤ L) (hev : Even L)
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] {c : Orb 5 L × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac) :
    32 / 1000000 ≤ (∑ x : Vertex L, ∑ y : Vertex L, thermal T (ham c J 0 t) (star (pairOp c x) * pairOp c y)) / ((L : ℝ) ^ 3) ^ 2 := by
  have hBl : Bl (T / t) = 1 / 100 := by
    unfold Bl; refine min_eq_right ?_; have := hT.1; nlinarith
  have hc : ⌈40 / Bl (T / t)⌉₊ = 4000 := by rw [hBl]; norm_num
  have h := order_explicit ht hJ ⟨by linarith [hT.1], hT.2⟩ (L := L) (by rw [hc]; omega) hev he
  rw [hBl] at h; norm_num at h ⊢; exact h

end Heat
