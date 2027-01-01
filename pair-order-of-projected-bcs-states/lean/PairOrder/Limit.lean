import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# From doubling of the volume to a bound of one ratio of weights

Pure analysis. `w n k` is the weight of `k` pairs in the volume `2 ^ n`.
-/

open Finset Filter Topology

namespace PairOrder

/-- A function that is concave at midpoints, bounded above everywhere and bounded below near `y`, has at most
linear growth away from `y`. -/
theorem slope_bound {f : ℝ → ℝ} {A B h y : ℝ} (hh : 0 < h)
    (mid : ∀ u v, (f u + f v) / 2 ≤ f ((u + v) / 2)) (hB : ∀ u, f u ≤ B)
    (hA : ∀ u, |u - y| ≤ h → -A ≤ f u) (u : ℝ) :
    f u ≤ f y + 2 * (A + B) / h * |u - y| := by
  have hAB : 0 ≤ A + B := by linarith [hA y (by simpa using hh.le), hB y]
  obtain ⟨t, rfl⟩ : ∃ t, u = y + t := ⟨u - y, by ring⟩
  rw [add_sub_cancel_left]
  by_cases ht0 : t = 0
  · subst ht0; simp
  have ht : 0 < |t| := abs_pos.mpr ht0
  by_cases hle : |t| ≤ h
  · -- walk `J` steps to the other side
    have diff : ∀ j : ℕ, f (y + t) - f y ≤ f (y - j * t + t) - f (y - j * t) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have h1 := mid (y - (j + 1 : ℕ) * t) (y - j * t + t)
        rw [show (y - ((j + 1 : ℕ) : ℝ) * t + (y - j * t + t)) / 2 = y - j * t by push_cast; ring] at h1
        have e : y - ((j + 1 : ℕ) : ℝ) * t + t = y - j * t := by push_cast; ring
        rw [e]; linarith
    have walk : ∀ J : ℕ, J * (f (y + t) - f y) ≤ f y - f (y - J * t) := by
      intro J
      induction J with
      | zero => simp
      | succ J ih =>
        have h1 := diff (J + 1)
        have e : y - ((J + 1 : ℕ) : ℝ) * t + t = y - J * t := by push_cast; ring
        rw [e] at h1
        push_cast at h1 ⊢
        linarith
    set J := ⌊h / |t|⌋₊ with hJ
    have hq : 1 ≤ h / |t| := (one_le_div ht).mpr hle
    have hJ1 : (J : ℝ) ≤ h / |t| := Nat.floor_le (by positivity)
    have hJ2 : h / |t| < J + 1 := Nat.lt_floor_add_one _
    have hJ3 : 1 ≤ J := Nat.le_floor (by simpa using hq)
    have hJ3' : (1 : ℝ) ≤ J := by exact_mod_cast hJ3
    have h1 := walk J
    have h2 : -A ≤ f (y - J * t) := by
      refine hA _ ?_
      rw [show y - J * t - y = -(J * t) by ring, abs_neg, abs_mul, Nat.abs_cast]
      exact (le_div_iff₀ ht).mp hJ1
    have h3 : J * (f (y + t) - f y) ≤ A + B := by linarith [hB y]
    have h4 : h / (2 * |t|) ≤ J := by
      have : h / (2 * |t|) = (h / |t|) / 2 := by field_simp
      rw [this]; linarith
    have h5 : f (y + t) - f y ≤ 2 * (A + B) / h * |t| := by
      by_contra hcon
      push Not at hcon
      have h0 : 0 ≤ 2 * (A + B) / h * |t| := by positivity
      have : A + B < J * (f (y + t) - f y) := by
        calc A + B = h / (2 * |t|) * (2 * (A + B) / h * |t|) := by field_simp
          _ ≤ J * (2 * (A + B) / h * |t|) := mul_le_mul_of_nonneg_right h4 h0
          _ < J * (f (y + t) - f y) := mul_lt_mul_of_pos_left hcon (by linarith)
      linarith
    linarith
  · push Not at hle
    have h1 : f (y + t) - f y ≤ A + B := by linarith [hB (y + t), hA y (by simpa using hh.le)]
    have h2 : A + B ≤ 2 * (A + B) / h * |t| := by
      have : 1 ≤ |t| / h := (one_le_div hh).mpr hle.le
      calc A + B ≤ (A + B) * (|t| / h) := le_mul_of_one_le_right hAB this
        _ ≤ 2 * (A + B) * (|t| / h) := by gcongr; linarith
        _ = _ := by ring
    linarith

/-- The regularised sum of the weights `u` at density `y` in the volume `2 ^ n`. -/
noncomputable def regSum (u : ℕ → ℝ) (K : ℝ) (n : ℕ) (y : ℝ) : ℝ :=
  ∑ k ∈ range (2 ^ n + 1), Real.exp (-K * |(k : ℝ) - y * 2 ^ n|) * u k

/-- The regularised logarithm per site. -/
noncomputable def regLog (u : ℕ → ℝ) (K : ℝ) (n : ℕ) (y : ℝ) : ℝ := Real.log (regSum u K n y) / 2 ^ n

/-- Weights of states with `0, 1, 2, ...` pairs: once zero, always zero. -/
structure Weights (u : ℕ → ℝ) : Prop where
  nonneg : ∀ k, 0 ≤ u k
  zero_pos : 0 < u 0
  down : ∀ k, 0 < u (k + 1) → 0 < u k

/-- What the electrons have to deliver, for a family of boxes with `2 ^ n` sites. -/
structure Doubling (w : ℕ → ℕ → ℝ) (A B : ℝ) : Prop where
  weights : ∀ n, Weights (w n)
  /-- upper bound -/
  upper : ∀ n, ∑ k ∈ range (2 ^ n + 1), w n k ≤ Real.exp (B * 2 ^ n)
  /-- lower bound up to half filling -/
  lower : ∀ n k, 2 * k ≤ 2 ^ n → Real.exp (-(A * 2 ^ n)) ≤ w n k
  /-- cutting a box into two halves costs a summable amount per site -/
  cut : ∀ K : ℝ, 0 ≤ K → ∃ e : ℕ → ℝ, Summable e ∧ ∀ n, 0 ≤ e n ∧ ∀ y z : ℝ,
    (regLog (w n) K n y + regLog (w n) K n z) / 2 - e n ≤ regLog (w (n + 1)) K (n + 1) ((y + z) / 2)

/-- The explicit constant of the order at pair density `x`. -/
noncomputable def orderConst (A B x : ℝ) : ℝ :=
  x ^ 2 * Real.exp (-(4 * (A + B) / min x (1 / 2 - x) + 1)) / 8

theorem exists_ratio_log {W : ℕ → ℝ} {p q : ℕ} {S : ℝ} (hpq : p < q) (hW : ∀ i, p ≤ i → i ≤ q → 0 < W i)
    (h : Real.log (W p) - S * ((q : ℝ) - p) ≤ Real.log (W q)) :
    ∃ i, p < i ∧ i ≤ q ∧ Real.exp (-S) ≤ W i / W (i - 1) := by
  by_contra hcon
  push Not at hcon
  have key : ∀ j, p + j ≤ q → 0 < j → Real.log (W (p + j)) < Real.log (W p) - S * j := by
    intro j
    induction j with
    | zero => intro _ h; exact absurd h (lt_irrefl _)
    | succ j ih =>
      intro hj _
      have h1 := hcon (p + (j + 1)) (by omega) hj
      rw [show p + (j + 1) - 1 = p + j by omega] at h1
      have p1 := hW (p + (j + 1)) (by omega) hj
      have p0 := hW (p + j) (by omega) (by omega)
      have h2 : Real.log (W (p + (j + 1))) - Real.log (W (p + j)) < -S := by
        rw [← Real.log_div p1.ne' p0.ne']
        exact (Real.log_lt_iff_lt_exp (div_pos p1 p0)).mpr h1
      have h3 : Real.log (W (p + j)) ≤ Real.log (W p) - S * j := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · subst h0; simp
        · exact (ih (by omega) h0).le
      push_cast
      linarith
  have h1 := key (q - p) (by omega) (by omega)
  rw [show p + (q - p) = q by omega, Nat.cast_sub hpq.le] at h1
  linarith

namespace Weights

variable {u : ℕ → ℝ} (U : Weights u) {K : ℝ}
include U

theorem pos_of_le {k : ℕ} (hk : 0 < u k) : ∀ i, i ≤ k → 0 < u i := by
  induction k with
  | zero => intro i hi; rwa [Nat.le_zero.mp hi]
  | succ k ih =>
    intro i hi
    rcases Nat.lt_or_ge i (k + 1) with h | h
    · exact ih (U.down k hk) i (by omega)
    · rwa [show i = k + 1 by omega]

theorem regSum_pos (n : ℕ) (y : ℝ) : 0 < regSum u K n y :=
  sum_pos' (fun k _ => mul_nonneg (Real.exp_pos _).le (U.nonneg k))
    ⟨0, by simp, mul_pos (Real.exp_pos _) U.zero_pos⟩

/-- One weight is bounded by the regularised logarithm at its own density. -/
theorem log_weight_le {n k : ℕ} (hk : k ≤ 2 ^ n) (hw : 0 < u k) (y : ℝ) :
    Real.log (u k) ≤ 2 ^ n * regLog u K n y + K * |(k : ℝ) - y * 2 ^ n| := by
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  have h1 : Real.exp (-K * |(k : ℝ) - y * 2 ^ n|) * u k ≤ regSum u K n y :=
    single_le_sum (f := fun k : ℕ => Real.exp (-K * |(k : ℝ) - y * 2 ^ n|) * u k)
      (fun j _ => mul_nonneg (Real.exp_pos _).le (U.nonneg j)) (by simp; omega)
  have h2 := Real.log_le_log (mul_pos (Real.exp_pos _) hw) h1
  rw [Real.log_mul (Real.exp_pos _).ne' hw.ne', Real.log_exp] at h2
  rw [regLog, mul_div_cancel₀ _ hV.ne']
  linarith

/-- Some weight carries the regularised sum. -/
theorem exists_weight_ge (n : ℕ) (y : ℝ) : ∃ k ≤ 2 ^ n, 0 < u k ∧
    2 ^ n * regLog u K n y + K * |(k : ℝ) - y * 2 ^ n| - Real.log (2 ^ n + 1) ≤ Real.log (u k) := by
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  have hZ := U.regSum_pos (K := K) n y
  obtain ⟨k, hk, hmax⟩ := exists_le_of_sum_le (s := range (2 ^ n + 1)) (by simp)
    (f := fun _ => regSum u K n y / (2 ^ n + 1))
    (g := fun k : ℕ => Real.exp (-K * |(k : ℝ) - y * 2 ^ n|) * u k) (by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      rw [mul_div_cancel₀ _ (by positivity)]; exact le_of_eq rfl)
  have hp : 0 < Real.exp (-K * |(k : ℝ) - y * 2 ^ n|) * u k := lt_of_lt_of_le (by positivity) hmax
  have hw : 0 < u k := by
    rcases (U.nonneg k).lt_or_eq with h | h
    · exact h
    · rw [← h, mul_zero] at hp; exact absurd hp (lt_irrefl _)
  refine ⟨k, by simpa [Nat.lt_succ_iff] using hk, hw, ?_⟩
  have h2 := Real.log_le_log (by positivity) hmax
  rw [Real.log_mul (Real.exp_pos _).ne' hw.ne', Real.log_exp, Real.log_div hZ.ne' (by positivity)] at h2
  rw [regLog, mul_div_cancel₀ _ hV.ne']
  linarith

end Weights

namespace Doubling

variable {w : ℕ → ℕ → ℝ} {A B : ℝ} (D : Doubling w A B) {K : ℝ}
include D

theorem regLog_le (hK : 0 ≤ K) (n : ℕ) (y : ℝ) : regLog (w n) K n y ≤ B := by
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  rw [regLog, div_le_iff₀ hV, Real.log_le_iff_le_exp ((D.weights n).regSum_pos n y)]
  refine le_trans (sum_le_sum fun k _ => ?_) (D.upper n)
  refine mul_le_of_le_one_left ((D.weights n).nonneg k) (Real.exp_le_one_iff.mpr ?_)
  nlinarith [abs_nonneg ((k : ℝ) - y * 2 ^ n)]

theorem le_regLog (hK : 0 ≤ K) (n : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 2) :
    -A - K / 2 ^ n ≤ regLog (w n) K n y := by
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  set k := ⌊y * 2 ^ n⌋₊ with hk
  have f1 : (k : ℝ) ≤ y * 2 ^ n := Nat.floor_le (by positivity)
  have f2 : y * 2 ^ n < k + 1 := Nat.lt_floor_add_one _
  have hk2 : 2 * k ≤ 2 ^ n := by
    have : (2 * k : ℝ) ≤ 2 ^ n := by nlinarith
    exact_mod_cast this
  have hw := D.lower n k hk2
  have hwp : 0 < w n k := lt_of_lt_of_le (Real.exp_pos _) hw
  have h2 := (D.weights n).log_weight_le (K := K) (n := n) (k := k) (by omega) hwp y
  have h3 : -(A * 2 ^ n) ≤ Real.log (w n k) := (Real.le_log_iff_exp_le hwp).mpr hw
  have h4 : |(k : ℝ) - y * 2 ^ n| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h5 : K * |(k : ℝ) - y * 2 ^ n| ≤ K := by nlinarith
  have h6 : (-A - K / 2 ^ n) * 2 ^ n ≤ regLog (w n) K n y * 2 ^ n := by
    rw [sub_mul, div_mul_cancel₀ _ hV.ne']; linarith
  exact le_of_mul_le_mul_right h6 hV

/-- The regularised logarithms converge, from below up to a null sequence; the limit is concave at midpoints. -/
theorem exists_limit (hK : 0 ≤ K) : ∃ (M : ℝ → ℝ) (τ : ℕ → ℝ), Tendsto τ atTop (𝓝 0) ∧
    (∀ y, Tendsto (fun n => regLog (w n) K n y) atTop (𝓝 (M y))) ∧
    (∀ n y, regLog (w n) K n y ≤ M y + τ n) ∧ (∀ u v, (M u + M v) / 2 ≤ M ((u + v) / 2)) := by
  obtain ⟨e, hs, he⟩ := D.cut K hK
  set T : ℕ → ℝ := fun n => ∑ i ∈ range n, e i with hT
  have hTlim : Tendsto T atTop (𝓝 (∑' i, e i)) := hs.hasSum.tendsto_sum_nat
  have hTle : ∀ n, T n ≤ ∑' i, e i := fun n => hs.sum_le_tsum _ fun i _ => (he i).1
  have mono : ∀ y, Monotone fun n => regLog (w n) K n y + T n := by
    intro y
    refine monotone_nat_of_le_succ fun n => ?_
    have h1 := (he n).2 y y
    rw [show (y + y) / 2 = y by ring] at h1
    simp only [hT, sum_range_succ]
    linarith
  have bdd : ∀ y, BddAbove (Set.range fun n => regLog (w n) K n y + T n) := by
    intro y
    refine ⟨B + ∑' i, e i, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact add_le_add (D.regLog_le hK n y) (hTle n)
  have lim : ∀ y, Tendsto (fun n => regLog (w n) K n y) atTop
      (𝓝 ((⨆ n, (regLog (w n) K n y + T n)) - ∑' i, e i)) := by
    intro y
    have h1 := (tendsto_atTop_ciSup (mono y) (bdd y)).sub hTlim
    refine h1.congr fun n => by ring
  refine ⟨fun y => (⨆ n, (regLog (w n) K n y + T n)) - ∑' i, e i, fun n => (∑' i, e i) - T n, ?_, lim, ?_, ?_⟩
  · have := (tendsto_const_nhds (x := ∑' i, e i)).sub hTlim
    rwa [sub_self] at this
  · intro n y
    have := le_ciSup (bdd y) n
    simp only at this ⊢
    linarith
  · intro u v
    have h1 := ((lim u).add (lim v)).div_const 2
    have h2 := (lim ((u + v) / 2)).comp (tendsto_add_atTop_nat 1)
    have h3 := h1.sub hs.tendsto_atTop_zero
    rw [sub_zero] at h3
    exact le_of_tendsto_of_tendsto' h3 h2 fun n => (he n).2 u v

set_option maxHeartbeats 2000000 in
/-- **Every density strictly between zero and one half.** Let `u` be the weights of any system with `2 ^ n` sites
whose regularised logarithm is close to that of the box. If the gain of `u` cannot drop suddenly, then near density `x`
all weights are positive and the gain is at least `orderConst A B x` times the squared volume. -/
theorem gain_ge {c : ℝ} (hc : 0 ≤ c) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    ∃ K ≥ 0, ∃ ρ > 0, ∃ n₀, ∀ n ≥ n₀, ∀ u : ℕ → ℝ, Weights u →
      (∀ y, |regLog u K n y - regLog (w n) K n y| ≤ ρ) →
      (∀ k : ℕ, 0 < u k → (k : ℝ) ^ 2 * (u k / u (k - 1)) - c * 2 ^ n
        ≤ ((k : ℝ) + 1) ^ 2 * (u (k + 1) / u k)) →
      ∀ k : ℕ, |(k : ℝ) - x * 2 ^ n| ≤ ρ * 2 ^ n →
        0 < u k ∧ orderConst A B x * (2 ^ n) ^ 2 ≤ (k : ℝ) ^ 2 * (u k / u (k - 1)) := by
  -- the constants
  have hmin : 0 < min x (1 / 2 - x) := lt_min hx0 (by linarith)
  have hAB : 0 ≤ A + B := by
    have h1 := D.lower 0 0 (by norm_num)
    have h2 := D.upper 0
    have h3 : w 0 0 ≤ ∑ k ∈ range (2 ^ 0 + 1), w 0 k :=
      single_le_sum (f := fun k => w 0 k) (fun j _ => (D.weights 0).nonneg j) (by simp)
    have h4 := Real.exp_le_exp.mp (h1.trans (h3.trans h2))
    norm_num at h4; linarith
  set h := min x (1 / 2 - x) / 2 with hh
  have hh0 : 0 < h := by rw [hh]; linarith
  have hhx : 2 * h ≤ x := by rw [hh]; linarith [min_le_left x (1 / 2 - x)]
  have hhx' : 2 * h ≤ 1 / 2 - x := by rw [hh]; linarith [min_le_right x (1 / 2 - x)]
  set S := 4 * (A + B) / min x (1 / 2 - x) with hS
  have hSh : 2 * (A + B) / h = S := by rw [hS, hh]; field_simp; ring
  have hS0 : 0 ≤ S := by rw [hS]; positivity
  have hK : 0 ≤ S + 1 := by linarith
  obtain ⟨M, τ, hτ, hlim, hup, hmid⟩ := D.exists_limit hK
  have hMB : ∀ u, M u ≤ B := fun u => le_of_tendsto' (hlim u) fun n => D.regLog_le hK n u
  have hMA : ∀ u, 0 ≤ u → u ≤ 1 / 2 → -A ≤ M u := by
    intro u h0 h1
    have t1 : Tendsto (fun n : ℕ => -A - (S + 1) / 2 ^ n) atTop (𝓝 (-A - 0)) := by
      refine tendsto_const_nhds.sub ?_
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul (S + 1)
      rw [mul_zero] at this
      refine this.congr fun n => by rw [div_pow, one_pow]; ring
    rw [sub_zero] at t1
    exact le_of_tendsto_of_tendsto' t1 (hlim u) fun n => D.le_regLog hK n h0 h1
  have slope : ∀ y, |y - x| ≤ h → ∀ u, M u ≤ M y + S * |u - y| := by
    intro y hy u
    have hy' := abs_le.mp hy
    rw [← hSh]
    refine slope_bound hh0 hmid hMB (A := A) (fun v hv => ?_) u
    have hv' := abs_le.mp hv
    exact hMA v (by linarith) (by linarith)
  set a := orderConst A B x with ha
  have ha' : a = x ^ 2 * Real.exp (-(S + 1)) / 8 := by rw [ha, orderConst]
  have ha0 : 0 < a := by rw [ha']; positivity
  set δ := min (h / 4) (a / (3 * c + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδh : δ ≤ h / 4 := min_le_left _ _
  have hδc : 3 * c * δ ≤ a := by
    have h1 : δ ≤ a / (3 * c + 1) := min_le_right _ _
    have h2 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  set ε := δ / (24 * (S + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hεe : 24 * (S + 1) * ε = δ := by rw [hε]; field_simp
  have hε1 : 24 * ε ≤ δ := by nlinarith
  have ev1 : ∀ y, ∀ᶠ n in atTop, M y - ε < regLog (w n) (S + 1) n y := fun y =>
    (hlim y).eventually_const_lt (by linarith)
  have ev2 : ∀ᶠ n in atTop, τ n < ε := hτ.eventually_lt_const hε0
  have ev3 : ∀ᶠ n : ℕ in atTop, Real.log (2 ^ n + 1) ≤ ε * 2 ^ n := by
    have t1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ n + 1) atTop atTop :=
      tendsto_atTop_add_const_right _ _ (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
    have t2 := (Real.isLittleO_log_id_atTop.comp_tendsto t1).def (half_pos hε0)
    filter_upwards [t2] with n hn
    simp only [Function.comp, id, Real.norm_eq_abs] at hn
    have p1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    rw [abs_of_pos (by linarith : (0 : ℝ) < 2 ^ n + 1)] at hn
    have h1 := (le_abs_self _).trans hn
    nlinarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp
    ((((ev1 (x - δ)).and (ev1 (x - 2 * δ))).and (ev1 (x + δ))).and (ev2.and ev3))
  refine ⟨S + 1, hK, ε, hε0, n₀, fun n hn u U hclose hstep k hk => ?_⟩
  obtain ⟨⟨⟨m1, m2⟩, m0⟩, m3, m4⟩ := hn₀ n hn
  have hV : (0 : ℝ) < 2 ^ n := by positivity
  -- a weight near each of the three densities
  have near : ∀ y, |y - x| ≤ h → M y - ε < regLog (w n) (S + 1) n y → ∃ j ≤ 2 ^ n, 0 < u j ∧
      |(j : ℝ) - y * 2 ^ n| ≤ 5 * ε * 2 ^ n ∧ 2 ^ n * (M y - 3 * ε) ≤ Real.log (u j) := by
    intro y hy hM
    obtain ⟨j, hj, hwj, h1⟩ := U.exists_weight_ge (K := S + 1) n y
    have h2 := U.log_weight_le (K := S + 1) hj hwj ((j : ℝ) / 2 ^ n)
    rw [div_mul_cancel₀ _ hV.ne', sub_self, abs_zero, mul_zero, add_zero] at h2
    have h3 := hup n ((j : ℝ) / 2 ^ n)
    have h3' := (abs_le.mp (hclose ((j : ℝ) / 2 ^ n))).2
    have h0' := (abs_le.mp (hclose y)).1
    have h4 := slope y hy ((j : ℝ) / 2 ^ n)
    have h5 : |(j : ℝ) / 2 ^ n - y| * 2 ^ n = |(j : ℝ) - y * 2 ^ n| := by
      conv_lhs => rw [← abs_of_pos hV, ← abs_mul, abs_of_pos hV, sub_mul, div_mul_cancel₀ _ hV.ne']
    have h6 : 2 ^ n * regLog u (S + 1) n ((j : ℝ) / 2 ^ n)
        ≤ 2 ^ n * (M y + 2 * ε) + S * |(j : ℝ) - y * 2 ^ n| := by
      rw [← h5]
      have : regLog u (S + 1) n ((j : ℝ) / 2 ^ n) ≤ M y + S * |(j : ℝ) / 2 ^ n - y| + 2 * ε := by linarith
      calc _ ≤ 2 ^ n * (M y + S * |(j : ℝ) / 2 ^ n - y| + 2 * ε) := by gcongr
        _ = _ := by ring
    have h7 : 2 ^ n * (M y - 2 * ε) ≤ 2 ^ n * regLog u (S + 1) n y := by gcongr; linarith
    have h8 := abs_nonneg ((j : ℝ) - y * 2 ^ n)
    refine ⟨j, hj, hwj, by linarith, ?_⟩
    have h9 : 0 ≤ (S + 1) * |(j : ℝ) - y * 2 ^ n| := by positivity
    linarith
  have ad : |x - δ - x| ≤ h := by rw [abs_le]; constructor <;> linarith
  have ad2 : |x - 2 * δ - x| ≤ h := by rw [abs_le]; constructor <;> linarith
  have ad0 : |x + δ - x| ≤ h := by rw [abs_le]; constructor <;> linarith
  obtain ⟨q, hq, hwq, q1, q2⟩ := near (x - δ) ad m1
  obtain ⟨p, hp, hwp, p1, p2⟩ := near (x - 2 * δ) ad2 m2
  obtain ⟨r, hr, hwr, r1, r2⟩ := near (x + δ) ad0 m0
  have q1' := abs_le.mp q1
  have p1' := abs_le.mp p1
  have r1' := abs_le.mp r1
  have hk' := abs_le.mp hk
  have v1 : 24 * ε * 2 ^ n ≤ δ * 2 ^ n := by gcongr
  have hδV : 0 < δ * 2 ^ n := by positivity
  have hpq : p < q := by
    have : (p : ℝ) < q := by linarith
    exact_mod_cast this
  have hqk : q ≤ k := by
    have : (q : ℝ) ≤ k := by linarith
    exact_mod_cast this
  have hkr : k ≤ r := by
    have : (k : ℝ) ≤ r := by linarith
    exact_mod_cast this
  have hwk : 0 < u k := U.pos_of_le hwr k hkr
  have posAll : ∀ i, i ≤ k → 0 < u i := U.pos_of_le hwk
  refine ⟨hwk, ?_⟩
  -- the growth between the two weights
  have growth : Real.log (u p) - (S + 1) * ((q : ℝ) - p) ≤ Real.log (u q) := by
    have h2 := U.log_weight_le (K := S + 1) hp hwp ((p : ℝ) / 2 ^ n)
    rw [div_mul_cancel₀ _ hV.ne', sub_self, abs_zero, mul_zero, add_zero] at h2
    have h3 := hup n ((p : ℝ) / 2 ^ n)
    have h3' := (abs_le.mp (hclose ((p : ℝ) / 2 ^ n))).2
    have h4 := slope (x - δ) ad ((p : ℝ) / 2 ^ n)
    have h5 : |(p : ℝ) / 2 ^ n - (x - δ)| * 2 ^ n ≤ (q : ℝ) - p + 5 * ε * 2 ^ n := by
      conv_lhs => rw [← abs_of_pos hV, ← abs_mul, abs_of_pos hV, sub_mul, div_mul_cancel₀ _ hV.ne']
      rw [abs_le]
      constructor <;> linarith
    have h6 : 2 ^ n * regLog u (S + 1) n ((p : ℝ) / 2 ^ n)
        ≤ 2 ^ n * (M (x - δ) + 2 * ε) + S * (|(p : ℝ) / 2 ^ n - (x - δ)| * 2 ^ n) := by
      calc _ ≤ 2 ^ n * (M (x - δ) + S * |(p : ℝ) / 2 ^ n - (x - δ)| + 2 * ε) := by gcongr; linarith
        _ = _ := by ring
    have h7 : S * (|(p : ℝ) / 2 ^ n - (x - δ)| * 2 ^ n) ≤ S * ((q : ℝ) - p + 5 * ε * 2 ^ n) := by gcongr
    have h8 : 5 * (S + 1) * ε * 2 ^ n ≤ δ / 2 * 2 ^ n := by gcongr; nlinarith
    linarith
  obtain ⟨i, hpi, hiq, hi⟩ := exists_ratio_log hpq (fun i _ h => posAll i (h.trans hqk)) growth
  have steps : ∀ d, i + d ≤ k → (i : ℝ) ^ 2 * (u i / u (i - 1)) - c * 2 ^ n * d
      ≤ ((i + d : ℕ) : ℝ) ^ 2 * (u (i + d) / u (i + d - 1)) := by
    intro d
    induction d with
    | zero => intro _; simp
    | succ d ih =>
      intro hd
      have h1 := hstep (i + d) (posAll _ (by omega))
      have h2 := ih (by omega)
      rw [show i + (d + 1) - 1 = i + d by omega, show i + (d + 1) = i + d + 1 by ring]
      push_cast at h1 h2 ⊢
      linarith
  have h1 := steps (k - i) (by omega)
  rw [show i + (k - i) = k by omega, Nat.cast_sub (by omega : i ≤ k)] at h1
  refine le_trans ?_ h1
  have hip : (p : ℝ) ≤ i := by exact_mod_cast hpi.le
  have hxV : 8 * δ * 2 ^ n ≤ x * 2 ^ n := by gcongr; linarith
  have i1 : x / 2 * 2 ^ n ≤ i := by linarith
  have i2 : (x / 2 * 2 ^ n) ^ 2 * Real.exp (-(S + 1)) ≤ (i : ℝ) ^ 2 * (u i / u (i - 1)) := by
    gcongr
  have i3 : (k : ℝ) - i ≤ 3 * δ * 2 ^ n := by linarith
  have i4 : c * 2 ^ n * ((k : ℝ) - i) ≤ c * 2 ^ n * (3 * δ * 2 ^ n) := by gcongr
  have i5 : c * 2 ^ n * (3 * δ * 2 ^ n) ≤ a * (2 ^ n) ^ 2 := by
    calc _ = (3 * c * δ) * (2 ^ n) ^ 2 := by ring
      _ ≤ _ := by gcongr
  have i6 : (x / 2 * 2 ^ n) ^ 2 * Real.exp (-(S + 1)) = 2 * a * (2 ^ n) ^ 2 := by rw [ha']; ring
  linarith

end Doubling

end PairOrder
