import PairOrder.Statement

/-!
# The proof of the statement
-/

open Finset Filter Topology

namespace PairOrder

variable {d : ℕ} [NeZero d]

/-- The spin pattern up, down, down, up along direction zero. -/
def up (t : ℕ) : Bool := t % 4 == 0 || t % 4 == 3

/-- The pair function of the box, up electrons only on up columns, down electrons only on down columns. -/
def patPair (γ : Fin d → ℂ) (o n : ℕ) (x y : Box d n) : ℂ :=
  if up (val x 0 + o) = true ∧ (!up (val y 0 + o)) = true then boxPair γ n x y else 0

theorem up_edge {t : ℕ} (ht : t % 2 = 1) : up t = up (t + 1) := by
  have : t % 4 = 1 ∨ t % 4 = 3 := by omega
  unfold up
  rcases this with h | h
  · rw [show (t + 1) % 4 = 2 by omega, h]; rfl
  · rw [show (t + 1) % 4 = 0 by omega, h]; rfl

theorem expo_zero_pos {n : ℕ} (hn : 0 < n) : 1 ≤ expo d n 0 := by
  have hd := NeZero.pos d
  refine (Nat.le_div_iff_mul_le hd).mpr ?_
  change 1 * d ≤ n + (d - 1 - ((0 : Fin d) : ℕ))
  rw [Fin.val_zero]; omega

theorem patPair_same (γ : Fin d → ℂ) (o n : ℕ) (b : Bool) (x y : Box d n) :
    patPair γ o (n + 1) (glue n (b, x)) (glue n (b, y))
      = patPair γ (o + if b = true ∧ (0 : Fin d) = dir d n then 2 ^ expo d n 0 else 0) n x y := by
  have e : ∀ z : Box d n, val (glue n (b, z)) 0 + o
      = val z 0 + (o + if b = true ∧ (0 : Fin d) = dir d n then 2 ^ expo d n 0 else 0) := fun z => by
    rw [val_glue]; ring
  unfold patPair
  rw [e, e, boxPair_same]

theorem patPair_cross {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ ≤ 1) {o n : ℕ} (ho : o % 2 = 0) (hn : 0 < n)
    {x y : Box d (n + 1)} {u v : Box d n}
    (h : (x = glue n (false, u) ∧ y = glue n (true, v)) ∨ (y = glue n (false, u) ∧ x = glue n (true, v))) :
    patPair γ o (n + 1) x y = 0 := by
  have hbox : boxPair γ (n + 1) x y = boxPair γ (n + 1) (glue n (false, u)) (glue n (true, v)) := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact edges_symm _ _ _ _ _
  by_cases hw : Wrap (dir d n) u v
  · have hs : up (val (glue n (false, u)) 0 + o) = up (val (glue n (true, v)) 0 + o) := by
      rw [val_glue, val_glue]
      by_cases h0 : (0 : Fin d) = dir d n
      · have h1 := hw.1
        have h2 := hw.2.1
        rw [← h0] at h1 h2
        obtain ⟨t, ht⟩ : ∃ t, 2 ^ expo d n 0 = 2 * t := by
          obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (expo_zero_pos (d := d) hn)
          exact ⟨2 ^ s, by rw [hs, pow_add, pow_one]⟩
        rw [if_neg (show ¬(false = true ∧ (0 : Fin d) = dir d n) from fun h => Bool.false_ne_true h.1),
          if_pos ⟨rfl, h0⟩, h2, show 0 + 2 ^ expo d n 0 + o = (val u 0 + 0 + o) + 1 by omega]
        exact up_edge (by omega)
      · have h1 := hw.2.2 0 h0
        simp [h0, h1]
    unfold patPair
    rw [if_neg]
    rintro ⟨h1, h2⟩
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hs, h1] at h2; simp at h2
    · rw [← hs] at h1; rw [h1] at h2; simp at h2
  · have h1 := norm_boxPair_cross hγ n u v
    rw [if_neg hw] at h1
    unfold patPair
    rw [hbox, norm_le_zero_iff.mp h1, ite_self]

theorem le_wt_patPair {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ = 1) (n : ℕ) :
    ∀ o k : ℕ, o % 2 = 0 → 2 * k ≤ 2 ^ n → (1 / 2 : ℝ) ^ k ≤ wt (patPair γ o n) k := by
  have hγ' : ∀ i, ‖γ i‖ ≤ 1 := fun i => (hγ i).le
  induction n with
  | zero =>
    intro o k _ hk
    have : k = 0 := by rw [pow_zero] at hk; omega
    subst this; rw [wt_zero, pow_zero]
  | succ n ih =>
    intro o k ho hk
    rw [← wt_equiv (glueEquiv n) (patPair γ o (n + 1))]
    change _ ≤ wt (fun x y => patPair γ o (n + 1) (glue n x) (glue n y)) k
    rcases Nat.eq_zero_or_pos n with h0 | hn
    · subst h0
      have hz : ∀ x : Box d 0, ∀ i, val x i = 0 := by
        intro x i; have := val_lt x i; rw [expo_zero, pow_zero] at this; omega
      have sub : ∀ x y : Box d 0, x = y := fun x y =>
        val_injective (funext fun i => by rw [hz, hz])
      have hd0 : (0 : Fin d) = dir d 0 := by
        apply Fin.ext; rw [Fin.val_zero]; change 0 = 0 % d; rw [Nat.zero_mod]
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; rw [wt_zero, pow_zero]
      have hk1 : k = 1 := by rw [zero_add, pow_one] at hk; omega
      subst hk1
      let z : Box d 0 := fun i => ⟨0, by positivity⟩
      have hpos : ∀ (b : Bool) (x : Box d 0), val (glue 0 (b, x)) 0 + o = (if b = true then 1 else 0) + o := by
        intro b x
        rw [val_glue, hz, zero_add]
        cases b
        · simp
        · rw [if_pos ⟨rfl, hd0⟩, expo_zero, pow_zero, if_pos rfl]
      have hedge : ∀ i : Fin d, val (glue 0 (true, z)) = val (glue 0 (false, z)) + Pi.single i 1 ↔ i = 0 := by
        intro i
        constructor
        · intro h; rw [(cross_up h).1, ← hd0]
        · rintro rfl
          funext j
          rw [Pi.add_apply, val_glue, val_glue, hz, Pi.single_apply, ← hd0, expo_zero]
          simp
      have hnot : ∀ i : Fin d, ¬ val (glue 0 (false, z)) = val (glue 0 (true, z)) + Pi.single i 1 :=
        fun i h => cross_down h
      have hval : boxPair γ 1 (glue 0 (false, z)) (glue 0 (true, z)) = γ 0 := by
        unfold boxPair edges
        simp only [hedge, hnot, or_false]
        simp
      have h4 : o % 4 = 0 ∨ o % 4 = 2 := by omega
      rcases h4 with h4 | h4
      · have u0 : up o = true := by unfold up; rw [h4]; rfl
        have u1 : up (1 + o) = false := by unfold up; rw [show (1 + o) % 4 = 1 by omega]; rfl
        rw [wt_single (x₀ := (false, z)) (y₀ := (true, z)) (by simp)]
        · have : patPair γ o 1 (glue 0 (false, z)) (glue 0 (true, z)) = γ 0 := by
            unfold patPair; rw [hpos, hpos]; simp [u0, u1, hval]
          rw [this, hγ]; norm_num
        · rintro ⟨b, x⟩ ⟨b', y⟩ hne
          unfold patPair; rw [hpos, hpos]
          cases b <;> cases b' <;> simp [u0, u1]
          exact (hne (by rw [sub x z, sub y z])).elim
      · have u0 : up o = false := by unfold up; rw [h4]; rfl
        have u1 : up (1 + o) = true := by unfold up; rw [show (1 + o) % 4 = 3 by omega]; rfl
        rw [wt_single (x₀ := (true, z)) (y₀ := (false, z)) (by simp)]
        · have : patPair γ o 1 (glue 0 (true, z)) (glue 0 (false, z)) = γ 0 := by
            unfold patPair; rw [hpos, hpos, show boxPair γ 1 (glue 0 (true, z)) (glue 0 (false, z))
              = boxPair γ 1 (glue 0 (false, z)) (glue 0 (true, z)) from edges_symm _ _ _ _ _]
            simp [u0, u1, hval]
          rw [this, hγ]; norm_num
        · rintro ⟨b, x⟩ ⟨b', y⟩ hne
          unfold patPair; rw [hpos, hpos]
          cases b <;> cases b' <;> simp [u0, u1]
          exact (hne (by rw [sub x z, sub y z])).elim
    · set o' := o + if (0 : Fin d) = dir d n then 2 ^ expo d n 0 else 0 with ho'
      have ev : o' % 2 = 0 := by
        obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (expo_zero_pos (d := d) hn)
        rw [ho']; split_ifs
        · rw [hs, pow_add, pow_one]; omega
        · simpa using ho
      have e : (fun x y : Bool × Box d n => patPair γ o (n + 1) (glue n x) (glue n y))
          = fun x y => if x.1 = y.1 then (if x.1 then patPair γ o' n x.2 y.2 else patPair γ o n x.2 y.2)
            else 0 := by
        funext ⟨b, x⟩ ⟨b', y⟩
        cases b <;> cases b'
        · simp [patPair_same]
        · simp only [Bool.false_eq_true, if_false]
          exact patPair_cross hγ' ho hn (Or.inl ⟨rfl, rfl⟩)
        · simp only [Bool.true_eq_false, if_false]
          exact patPair_cross hγ' ho hn (Or.inr ⟨rfl, rfl⟩)
        · simp [patPair_same, ho']
      rw [e, wt_blocks]
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n from hn)
      have h2n : 2 ^ n = 2 * 2 ^ s := by rw [hs, pow_add, pow_one]
      have hk' : k ≤ 2 * 2 ^ s := by rw [pow_succ] at hk; omega
      have hp : (k / 2, k - k / 2) ∈ antidiagonal k := by rw [mem_antidiagonal]; omega
      have l1 := ih o (k / 2) ho (by omega)
      have l2 := ih o' (k - k / 2) ev (by omega)
      have n1 : ∀ j, 0 ≤ wt (patPair γ o n) j := (weights_wt (patPair γ o n)).nonneg
      have n2 : ∀ j, 0 ≤ wt (patPair γ o' n) j := (weights_wt (patPair γ o' n)).nonneg
      clear_value o'
      clear ih e
      generalize wt (patPair γ o n) = W₁ at l1 n1 ⊢
      generalize wt (patPair γ o' n) = W₂ at l2 n2 ⊢
      have s1 : W₁ (k / 2) * W₂ (k - k / 2) ≤ ∑ p ∈ antidiagonal k, W₁ p.1 * W₂ p.2 :=
        single_le_sum (f := fun p : ℕ × ℕ => W₁ p.1 * W₂ p.2) (fun p _ => mul_nonneg (n1 _) (n2 _)) hp
      refine le_trans ?_ s1
      calc (1 / 2 : ℝ) ^ k = (1 / 2) ^ (k / 2) * (1 / 2) ^ (k - k / 2) := by
            rw [← pow_add]; congr 1; omega
        _ ≤ W₁ (k / 2) * W₂ (k - k / 2) := mul_le_mul l1 l2 (by positivity) (n1 _)

omit [NeZero d] in
theorem summable_half_pow_div (hd : 0 < d) : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n / d) := by
  set r : ℝ := (1 / 2 : ℝ) ^ ((1 : ℝ) / d) with hr
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have r0 : 0 ≤ r := by positivity
  have r1 : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) (by positivity)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    ((summable_geometric_of_lt_one r0 r1).mul_left 2)
  have h1 : (n : ℝ) / d - 1 ≤ ((n / d : ℕ) : ℝ) := by
    have : (n : ℝ) < d * ((n / d : ℕ) + 1) := by exact_mod_cast Nat.lt_mul_div_succ n hd
    rw [sub_le_iff_le_add, div_le_iff₀ hd']; linarith
  calc (1 / 2 : ℝ) ^ (n / d) = (1 / 2 : ℝ) ^ ((n / d : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ ((n : ℝ) / d - 1) :=
        Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) h1
    _ = 2 * r ^ n := by
        rw [Real.rpow_sub (by norm_num), Real.rpow_one, hr, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
          show (1 : ℝ) / d * n = n / d by ring]
        ring

/-- The doubling boxes deliver everything the analysis needs. -/
theorem doubling_box {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ = 1) :
    Doubling (fun n => wt (boxPair γ n)) (Real.log 2 / 2) (2 * √2 * d) where
  weights n := weights_wt _
  upper n := by
    have h : ∑ x : Box d n, ∑ y, ‖boxPair γ n x y‖ ≤ 2 ^ n * (2 * d) := by
      refine (sum_le_sum fun x _ => sum_edges_le _ val_injective (fun i => (hγ i).le) x).trans ?_
      rw [sum_const, card_univ, card_box, nsmul_eq_mul]; push_cast; exact le_rfl
    refine (sum_wt_le n h).trans (le_of_eq ?_)
    congr 1; ring
  lower n k hk := by
    have h1 := le_wt_patPair hγ n 0 k rfl hk
    have h2 : wt (patPair γ 0 n) k ≤ wt (boxPair γ n) k :=
      wt_restrict (fun x => up (val x 0 + 0)) (fun y => !up (val y 0 + 0)) (boxPair γ n) k
    refine le_trans ?_ (h1.trans h2)
    have h3 : (1 / 2 : ℝ) ^ k = Real.exp (-(Real.log 2 * k)) := by
      rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div, inv_pow]
    rw [h3]
    refine Real.exp_le_exp.mpr (neg_le_neg ?_)
    have h4 : (2 * k : ℝ) ≤ 2 ^ n := by exact_mod_cast hk
    have h5 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith
  cut K hK := by
    refine ⟨fun n => √2 * Real.exp (K / 2) * (1 / 2) ^ (n / d),
      (summable_half_pow_div (NeZero.pos d)).mul_left _, fun n => ⟨by positivity, fun y z => ?_⟩⟩
    set g : Bool × Box d n → Bool × Box d n → ℂ := fun x y =>
      if x.1 = y.1 then (if x.1 then boxPair γ n x.2 y.2 else boxPair γ n x.2 y.2) else 0 with hg
    set g' : Bool × Box d n → Bool × Box d n → ℂ := fun x y => boxPair γ (n + 1) (glue n x) (glue n y) with hg'
    have hw : wt (boxPair γ (n + 1)) = wt g' := funext fun k => (wt_equiv (glueEquiv n) _ k).symm
    have cr := sum_wrap_le n (dir d n)
    rw [expo_dir] at cr
    have hF : ∑ x, ∑ y, ‖g' x y - g x y‖ ≤ 2 * (2 ^ n / 2 ^ (n / d)) := by
      have t0 : ∀ b x y, g' (b, x) (b, y) - g (b, x) (b, y) = 0 := by
        intro b x y
        simp only [hg, hg', boxPair_same]
        cases b <;> simp
      have t1 : ∀ x y, ‖g' (false, x) (true, y) - g (false, x) (true, y)‖
          ≤ if Wrap (dir d n) x y then 1 else 0 := by
        intro x y
        simp only [hg, hg', Bool.false_eq_true, if_false, sub_zero]
        exact norm_boxPair_cross (fun i => (hγ i).le) n x y
      have t2 : ∀ x y, ‖g' (true, x) (false, y) - g (true, x) (false, y)‖
          ≤ if Wrap (dir d n) y x then 1 else 0 := by
        intro x y
        simp only [hg, hg', Bool.true_eq_false, if_false, sub_zero]
        rw [show boxPair γ (n + 1) (glue n (true, x)) (glue n (false, y))
          = boxPair γ (n + 1) (glue n (false, y)) (glue n (true, x)) from edges_symm _ _ _ _ _]
        exact norm_boxPair_cross (fun i => (hγ i).le) n y x
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, t0, norm_zero, sum_const_zero, zero_add, add_zero]
      refine (add_le_add (sum_le_sum fun x _ => sum_le_sum fun y _ => t2 x y)
        (sum_le_sum fun x _ => sum_le_sum fun y _ => t1 x y)).trans ?_
      have c2 : ∑ x : Box d n, ∑ y : Box d n, (if Wrap (dir d n) y x then (1 : ℝ) else 0)
          ≤ 2 ^ n / 2 ^ (n / d) := by rw [sum_comm]; exact cr
      linarith
    have h1 := (abs_le.mp (regLog_change hK (n + 1) ((y + z) / 2) hF)).1
    have h2 := regSum_blocks hK n y z (weights_wt (boxPair γ n)) (weights_wt (boxPair γ n))
      (t := wt g) fun k => by rw [hg]; exact wt_blocks _ _ k
    have p1 := (weights_wt (boxPair γ n)).regSum_pos (K := K) n y
    have p2 := (weights_wt (boxPair γ n)).regSum_pos (K := K) n z
    have h3 := Real.log_le_log (mul_pos p1 p2) h2
    rw [Real.log_mul p1.ne' p2.ne'] at h3
    have hV : (0 : ℝ) < 2 ^ n := by positivity
    have h4 : (regLog (wt (boxPair γ n)) K n y + regLog (wt (boxPair γ n)) K n z) / 2
        ≤ regLog (wt g) K (n + 1) ((y + z) / 2) := by
      rw [regLog, regLog, regLog, ← add_div, div_div, pow_succ]
      exact div_le_div_of_nonneg_right h3 (by positivity)
    have h5 : √2 * Real.exp (K / 2) * (2 * (2 ^ n / 2 ^ (n / d))) / 2 ^ (n + 1)
        = √2 * Real.exp (K / 2) * (1 / 2) ^ (n / d) := by
      rw [pow_succ, one_div, inv_pow]; field_simp
    rw [h5] at h1
    change _ ≤ regLog (wt (boxPair γ (n + 1))) K (n + 1) ((y + z) / 2)
    rw [hw]
    linarith

/-- **Long-range pair order of the Gutzwiller-projected nearest-neighbour pair states at every doping.** -/
theorem order_at_every_doping.{u} : OrderAtEveryDoping.{u} := by
  intro d _ γ hγ δ hδ0 hδ1
  have hx0 : 0 < (1 - δ) / 2 := by linarith
  have hx1 : (1 - δ) / 2 < 1 / 2 := by linarith
  have hmin : 0 < min ((1 - δ) / 2) (1 / 2 - (1 - δ) / 2) := lt_min hx0 (by linarith)
  refine ⟨by unfold order orderConst; positivity, ?_⟩
  have hγ' : ∀ i, ‖γ i‖ ≤ 1 := fun i => (hγ i).le
  obtain ⟨K, hK, ρ, hρ, n₀, hmain⟩ := (doubling_box hγ).gain_ge (c := 2 * (2 * d : ℝ) ^ 2) (by positivity) hx0 hx1
  -- a size from which on closing the torus and rounding do not matter
  have t1 : Tendsto (fun m : ℕ => (1 / 2 : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have ev1 : ∀ᶠ m : ℕ in atTop, √2 * Real.exp (K / 2) * (2 * d) * (1 / 2 : ℝ) ^ m < ρ := by
    have := t1.const_mul (√2 * Real.exp (K / 2) * (2 * d))
    rw [mul_zero] at this
    exact this.eventually_lt_const hρ
  have ev2 : ∀ᶠ m : ℕ in atTop, (1 / 2 : ℝ) ^ m < ρ := t1.eventually_lt_const hρ
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.mp ((ev1.and ev2).and (eventually_ge_atTop n₀))
  refine ⟨m₀, fun m hm H _ _ _ _ c vac he => ?_⟩
  obtain ⟨⟨e1, e2⟩, e3⟩ := hm₀ m hm
  have hd : 1 ≤ d := NeZero.pos d
  have hdm : m ≤ d * m := Nat.le_mul_of_pos_left m hd
  have hcard : Fintype.card (Torus d m) = 2 ^ (d * m) := 
    (Fintype.card_congr (rollEquiv m)).symm.trans (card_box d (d * m))
  have hV : ((Fintype.card (Torus d m) : ℕ) : ℝ) = 2 ^ (d * m) := by rw [hcard]; push_cast; rfl
  have hVp : (0 : ℝ) < 2 ^ (d * m) := by positivity
  simp only [hV]
  set T := creator c (torusPair γ m) with hT
  set k := ⌊(1 - δ) * 2 ^ (d * m) / 2⌋₊ with hk
  have hw : ∀ j, weight T vac j = wt (torusPair γ m) j := fun j => by
    rw [hT, he.weight_creator, he.weight_eq_wt]
  have hwb : wt (torusPair γ m) = wt fun x y => torusPair γ m (roll m x) (roll m y) :=
    funext fun j => (wt_equiv (rollEquiv m) _ j).symm
  have hrow : ∀ x, ∑ y, ‖torusPair γ m x y‖ ≤ 2 * d := sum_edges_le _ Function.injective_id hγ'
  have hcol : ∀ y, ∑ x, ‖torusPair γ m x y‖ ≤ 2 * d := fun y => by
    refine le_trans (le_of_eq ?_) (hrow y)
    exact sum_congr rfl fun x _ => by rw [torusPair, edges_symm]
  have hcomm : ‖star T * T - T * star T‖ ≤ 2 * (2 * d : ℝ) ^ 2 * 2 ^ (d * m) := by
    refine (he.norm_comm_creator_le hrow hcol).trans (le_of_eq ?_)
    rw [hV]; ring
  have hround : |(k : ℝ) - (1 - δ) / 2 * 2 ^ (d * m)| ≤ ρ * 2 ^ (d * m) := by
    have f1 : (k : ℝ) ≤ (1 - δ) * 2 ^ (d * m) / 2 :=
      Nat.floor_le (div_nonneg (mul_nonneg (by linarith) hVp.le) (by norm_num))
    have f2 : (1 - δ) * 2 ^ (d * m) / 2 < k + 1 := Nat.lt_floor_add_one _
    have f3 : 1 ≤ ρ * 2 ^ (d * m) := by
      have p1 : (1 / 2 : ℝ) ^ m * 2 ^ m = 1 := by rw [← mul_pow]; norm_num
      have p2 : (2 : ℝ) ^ m ≤ 2 ^ (d * m) := pow_le_pow_right₀ (by norm_num) hdm
      calc (1 : ℝ) = (1 / 2 : ℝ) ^ m * 2 ^ m := p1.symm
        _ ≤ ρ * 2 ^ (d * m) := by gcongr
    rw [abs_le]; constructor <;> linarith
  obtain ⟨hpos, hgain⟩ := hmain (d * m) (e3.trans hdm) (weight T vac)
    (by rw [show weight T vac = wt (torusPair γ m) from funext hw]; exact weights_wt _) (fun y => by
      rw [show weight T vac = wt (torusPair γ m) from funext hw, hwb]
      refine (regLog_change hK (d * m) y (sum_torus_sub_box_le hγ' m)).trans (le_trans (le_of_eq ?_) e1.le)
      rw [one_div, inv_pow]; field_simp)
    (fun j hj => by
      have := gain_step hcomm hj
      simpa only [gain, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] using this) k hround
  refine ⟨(weight_pos_iff T vac k).mp hpos, hgain.trans ?_⟩
  exact gain_le_mean T vac k

/-- Control: for the empty pair function the order is zero, so the bound fails. -/
theorem no_order_without_pairs {Λ : Type*} [Fintype Λ] [DecidableEq Λ] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [FiniteDimensional ℂ H] (c : Λ × Bool → H →L[ℂ] H) (ψ : H) :
    mean (creator c (fun _ _ => 0) * star (creator c fun _ _ => 0)) ψ = 0 := by
  simp [creator, rawCreator, mean]

/-- Control: the order is never larger than the squared norm of the pair creator; on the torus at most
`2 d ^ 2 V ^ 2`, so a bound with a larger constant fails. -/
theorem order_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [FiniteDimensional ℂ H] {m : ℕ} {c : Torus d m × Bool → H →L[ℂ] H} {vac : H} (he : Electrons c vac)
    {γ : Fin d → ℂ} (hγ : ∀ i, ‖γ i‖ = 1) (ψ : H) :
    mean (creator c (torusPair γ m) * star (creator c (torusPair γ m))) ψ
      ≤ 2 * d ^ 2 * (Fintype.card (Torus d m) : ℝ) ^ 2 := by
  have h1 : ‖creator c (torusPair γ m)‖ ≤ (√2)⁻¹ * (Fintype.card (Torus d m) * (2 * d)) := by
    refine (he.norm_creator_le _).trans ?_
    gcongr
    refine (sum_le_sum fun x _ => sum_edges_le _ Function.injective_id (fun i => (hγ i).le) x).trans ?_
    rw [sum_const, card_univ, nsmul_eq_mul]
  set T := creator c (torusPair γ m)
  unfold mean
  rw [re_inner_mul_star]
  have h2 : ‖star T ψ‖ ^ 2 ≤ ‖T‖ ^ 2 * ‖ψ‖ ^ 2 := by
    rw [← mul_pow, ← norm_star T]; gcongr; exact (star T).le_opNorm ψ
  have h3 : ‖T‖ ^ 2 ≤ 2 * d ^ 2 * (Fintype.card (Torus d m) : ℝ) ^ 2 := by
    calc ‖T‖ ^ 2 ≤ ((√2)⁻¹ * (Fintype.card (Torus d m) * (2 * d))) ^ 2 := by gcongr
      _ = ((√2)⁻¹) ^ 2 * 4 * d ^ 2 * (Fintype.card (Torus d m) : ℝ) ^ 2 := by ring
      _ = _ := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; ring
  rcases (sq_nonneg ‖ψ‖).eq_or_lt with h | h
  · rw [← h, div_zero]; positivity
  · rw [div_le_iff₀ h]; exact h2.trans (by gcongr)

end PairOrder
