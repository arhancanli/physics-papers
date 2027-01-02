import Heat.OrderA
import Heat.Fourier
import Mathlib.Algebra.Order.Chebyshev

/-!
# The order from the infrared bound

`Mn f`: the mean over the good vertices and the signs for the total spin of `M` spins `1/2`, `K = 0`. With `V = L³`, `s = β λ`,
`em = (1/3V) ∑_b ⟨c_b gg_b⟩`, `pm = (1/3V) ∑_b Prob(c_b = 0)`, `Gm = (1/V) ∑_x ⟨GG_xx⟩`:
`order_sum`: `(1/V²) ∑ ⟨gg²⟩ ≥ Gm² - w ((1 + 2 pm)/s² + 2 Gm/s)`, `w` a bound of `(1/V) ∑_{p ≠ 0} 1/ε_p`; `Gm_ge`: `Gm ≥ em (α - (3/2) κ s)` for a tangent `α - κ q`.
-/

open Finset Matrix

namespace Heat

section Mean
variable {L M : ℕ} [NeZero L] (β lam : ℝ) (w : Bool → ℝ)

/-- The mean with the weights of the statement. -/
noncomputable def Mn (M : ℕ) (β lam : ℝ) (w : Bool → ℝ) (f : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ) : ℝ :=
  mean (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w f

/-- The weights, normalised. -/
noncomputable def nw (M : ℕ) (β lam : ℝ) (w : Bool → ℝ) (p : (Vertex L → Bool) × (Bond 3 L → SignType)) : ℝ :=
  weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 / ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2

variable {β lam w} (hw1 : 0 < w true) (hw0 : 0 ≤ w false)
include hw1 hw0

theorem weight_eq (g : Vertex L → Bool) (c : Bond 3 L → SignType) : weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w g c
    = ((∏ x, w (g x)) * ∏ b : Bond 3 L, signProb (c b)) * Zone (spin₁ M) (spin₂ M) β lam g c ^ 2 := by
  unfold weight; rw [mul_zero, zero_div, zero_mul, Real.exp_zero, mul_one]
omit hw1 hw0 in
theorem sp_pos (a : SignType) : 0 < signProb a := by unfold signProb; split_ifs <;> norm_num
theorem w_nonneg (e : Bool) : 0 ≤ w e := by cases e; exacts [hw0, hw1.le]
theorem weight_nonneg (g : Vertex L → Bool) (c : Bond 3 L → SignType) : 0 ≤ weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w g c := by
  rw [weight_eq hw1 hw0]; exact mul_nonneg (mul_nonneg (prod_nonneg fun _ _ => w_nonneg hw1 hw0 _) (prod_nonneg fun _ _ => (sp_pos _).le)) (sq_nonneg _)
theorem weight_sum_pos : 0 < ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 := by
  refine sum_pos' (fun p _ => weight_nonneg hw1 hw0 _ _) ⟨(fun _ => true, fun _ => 0), mem_univ _, ?_⟩
  rw [weight_eq hw1 hw0]; exact mul_pos (mul_pos (prod_pos fun _ _ => hw1) (prod_pos fun _ _ => sp_pos _)) (pow_pos (Zone_pos' β lam _ _) 2)
theorem nw_nonneg (p : (Vertex L → Bool) × (Bond 3 L → SignType)) : 0 ≤ nw M β lam w p := div_nonneg (weight_nonneg hw1 hw0 _ _) (weight_sum_pos hw1 hw0).le
theorem nw_sum : ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), nw M β lam w p = 1 := by unfold nw; rw [← sum_div, div_self (weight_sum_pos hw1 hw0).ne']
omit hw1 hw0 in
theorem Mn_eq (f : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ) : Mn M β lam w f = ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), nw M β lam w p * f p.1 p.2 := by
  unfold Mn mean nw; simp only [← Fintype.sum_prod_type']; rw [sum_div]; exact sum_congr rfl fun p _ => by ring

theorem Mn_mono {f f' : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ} (h : ∀ g c, f g c ≤ f' g c) : Mn M β lam w f ≤ Mn M β lam w f' := by
  rw [Mn_eq, Mn_eq]; exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h _ _) (nw_nonneg hw1 hw0 p)
omit hw1 hw0 in
theorem Mn_add (f f' : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ) : Mn M β lam w (fun g c => f g c + f' g c) = Mn M β lam w f + Mn M β lam w f' := by
  rw [Mn_eq, Mn_eq, Mn_eq, ← sum_add_distrib]; exact sum_congr rfl fun p _ => by ring
omit hw1 hw0 in
theorem Mn_sub (f f' : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ) : Mn M β lam w (fun g c => f g c - f' g c) = Mn M β lam w f - Mn M β lam w f' := by
  rw [Mn_eq, Mn_eq, Mn_eq, ← sum_sub_distrib]; exact sum_congr rfl fun p _ => by ring
omit hw1 hw0 in
theorem Mn_mul (r : ℝ) (f : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ) : Mn M β lam w (fun g c => r * f g c) = r * Mn M β lam w f := by
  rw [Mn_eq, Mn_eq, mul_sum]; exact sum_congr rfl fun p _ => by ring
omit hw1 hw0 in
theorem Mn_sum {E : Type} (S : Finset E) (f : E → (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ) : Mn M β lam w (fun g c => ∑ e ∈ S, f e g c) = ∑ e ∈ S, Mn M β lam w (f e) := by
  simp only [Mn_eq]; rw [sum_comm]; exact sum_congr rfl fun p _ => by rw [mul_sum]
theorem Mn_const (r : ℝ) : Mn (L := L) M β lam w (fun _ _ => r) = r := by rw [Mn_eq, ← sum_mul, nw_sum hw1 hw0, one_mul]
theorem Mn_sq (f : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ) : Mn M β lam w f ^ 2 ≤ Mn M β lam w fun g c => f g c ^ 2 := by
  set r := Mn M β lam w f with hr
  have h : 0 ≤ Mn M β lam w fun g c => (f g c ^ 2 - 2 * r * f g c) + r ^ 2 := by
    rw [← Mn_const (L := L) (M := M) (β := β) (lam := lam) hw1 hw0 0]; refine Mn_mono hw1 hw0 fun g c => ?_; nlinarith [sq_nonneg (f g c - r)]
  rw [Mn_add, Mn_const hw1 hw0, Mn_sub, Mn_mul, ← hr] at h; linarith

theorem Mn_nonneg {f : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ} (h : ∀ g c, 0 ≤ f g c) : 0 ≤ Mn M β lam w f := by
  rw [Mn_eq]; exact sum_nonneg fun p _ => mul_nonneg (nw_nonneg hw1 hw0 p) (h _ _)

/-! ### The infrared bound for the mean over the time -/

/-- The mean energy of a bond. -/
noncomputable def em (M : ℕ) (β lam : ℝ) (w : Bool → ℝ) (L : ℕ) [NeZero L] : ℝ := (∑ b : Bond 3 L, Mn M β lam w fun g c => (c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) / (3 * (L : ℝ) ^ 3)
/-- The mean probability of an edge without a sign. -/
noncomputable def pm (M : ℕ) (β lam : ℝ) (w : Bool → ℝ) (L : ℕ) [NeZero L] : ℝ := (∑ b : Bond 3 L, Mn M β lam w fun _ c => if c b = 0 then 1 else 0) / (3 * (L : ℝ) ^ 3)
/-- The mean local term. -/
noncomputable def Gm (M : ℕ) (β lam : ℝ) (w : Bool → ℝ) (L : ℕ) [NeZero L] : ℝ := (∑ x : Vertex L, Mn M β lam w fun g c => GG (M := M) β lam g c x x) / (L : ℝ) ^ 3

omit hw1 hw0 in
theorem card_V : (Fintype.card (Vertex L) : ℝ) = (L : ℝ) ^ 3 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; push_cast; rfl
omit hw1 hw0 in
theorem Lpos3 : 0 < (L : ℝ) ^ 3 := pow_pos (Nat.cast_pos.2 (NeZero.pos L)) 3

/-- The infrared bound with simplified numbers on the bonds. -/
theorem infra {r : ℕ} [NeZero r] (hβ : 0 < β) (hl : 0 < lam) (h : Bond 3 (2 * r) → ℝ) :
    ∑ b, ∑ b', h b * h b' * ((fun x y => Mn M β lam w fun g c => (β * GG (M := M) β lam g c x y) ^ 2) b.1 b'.1 - (fun x y => Mn M β lam w fun g c => (β * GG (M := M) β lam g c x y) ^ 2) b.1 (head b')
        - (fun x y => Mn M β lam w fun g c => (β * GG (M := M) β lam g c x y) ^ 2) (head b) b'.1 + (fun x y => Mn M β lam w fun g c => (β * GG (M := M) β lam g c x y) ^ 2) (head b) (head b'))
      ≤ ∑ b, h b ^ 2 * ((1 + 2 * Mn M β lam w (fun _ c => if c b = 0 then 1 else 0)) / lam ^ 2
        + 2 * β / lam * Mn M β lam w fun g c => (GG (M := M) β lam g c b.1 b.1 + GG (M := M) β lam g c (head b) (head b)) / 2) := by
  have hs : ∫ u in (0 : ℝ)..β, (fun _ : ℝ => 1 / Real.sqrt β) u ^ 2 = 1 := by
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, div_pow, one_pow, Real.sq_sqrt hβ.le]; field_simp
  have key := infraredBound_zero 3 r (Fin M → Bool) (spin₁ M) (spin₂ M) (spin₁_herm M) (spin₂_herm M) (spin_real M) β lam w (fun _ => 1 / Real.sqrt β) (fun _ => 1 / Real.sqrt β) hβ hl hw1 hw0
    continuous_const continuous_const hs hs h
  have t : ∀ g c (x y : Vertex (2 * r)), two (spin₁ M) (spin₂ M) β lam (fun _ => 1 / Real.sqrt β) g c x y = β * GG (M := M) β lam g c x y := by
    intro g c x y; unfold GG; field_simp
  unfold pair at key; simp only [t] at key
  refine le_trans (le_of_eq ?_) (key.trans ?_)
  · change _ = Mn M β lam w _
    rw [Mn_sum]; refine sum_congr rfl fun b _ => ?_
    rw [Mn_sum]; refine sum_congr rfl fun b' _ => ?_
    simp only; rw [← Mn_sub, ← Mn_sub, ← Mn_add, ← Mn_mul]; congr 1; funext g c; ring
  · refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    change (1 + 2 * Mn M β lam w _) / lam ^ 2 + 1 / lam * Mn M β lam w _ - Mn M β lam w _ ≤ _
    have h1 : 0 ≤ Mn (L := 2 * r) M β lam w fun g c => if c b = 0 then β * GG (M := M) β lam g c b.1 (head b) * (β * GG (M := M) β lam g c b.1 (head b)) else 0 := by
      refine Mn_nonneg hw1 hw0 fun g c => ?_
      by_cases h0 : c b = 0
      · simp only [if_pos h0]; exact mul_self_nonneg _
      · simp only [if_neg h0]; exact le_refl (0 : ℝ)
    have h2 : Mn M β lam w (fun g c => (c b : ℝ) * (β * GG (M := M) β lam g c b.1 (head b) + β * GG (M := M) β lam g c b.1 (head b)))
        ≤ 2 * β * Mn M β lam w fun g c => (GG (M := M) β lam g c b.1 b.1 + GG (M := M) β lam g c (head b) (head b)) / 2 := by
      rw [← Mn_mul]; refine Mn_mono hw1 hw0 fun g c => ?_
      have := mul_le_mul_of_nonneg_left (bond_GG (M := M) (lam := lam) g c hβ b) (by positivity : 0 ≤ 2 * β)
      linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / lam)
    have e : 1 / lam * (2 * β * Mn M β lam w fun g c => (GG (M := M) β lam g c b.1 b.1 + GG (M := M) β lam g c (head b) (head b)) / 2)
        = 2 * β / lam * Mn M β lam w fun g c => (GG (M := M) β lam g c b.1 b.1 + GG (M := M) β lam g c (head b) (head b)) / 2 := by ring
    rw [e] at h3; linarith

omit hw1 hw0 in
/-- The algebra of the last step. -/
theorem order_alg {V S P A A' Q W b l : ℝ} (hV0 : 0 < V) (hb : 0 < b) (hl : 0 < l) (c1 : S ^ 2 ≤ V * Q) (c2 : A' ≤ A)
    (F : V * (b ^ 2 * Q) ≤ b ^ 2 * A' + 1 / 3 * (W * V) * ((3 * V + 2 * P) / l ^ 2 + 2 * b / l * (3 * S))) :
    (S / V) ^ 2 - W * ((1 + 2 * (P / (3 * V))) / (b * l) ^ 2 + 2 * (S / V) / (b * l)) ≤ A / V ^ 2 := by
  have a1 := mul_le_mul_of_nonneg_left c1 (sq_nonneg b)
  have a2 := mul_le_mul_of_nonneg_left c2 (sq_nonneg b)
  have c3 : b ^ 2 * S ^ 2 ≤ b ^ 2 * A + 1 / 3 * (W * V) * ((3 * V + 2 * P) / l ^ 2 + 2 * b / l * (3 * S)) := by linarith
  have hb' := hb.ne'
  have hl' := hl.ne'
  have hV' := hV0.ne'
  rw [le_div_iff₀ (by positivity)]
  have e : ((S / V) ^ 2 - W * ((1 + 2 * (P / (3 * V))) / (b * l) ^ 2 + 2 * (S / V) / (b * l))) * V ^ 2
      = (b ^ 2 * S ^ 2 - 1 / 3 * (W * V) * ((3 * V + 2 * P) / l ^ 2 + 2 * b / l * (3 * S))) / b ^ 2 := by field_simp
  rw [e, div_le_iff₀ (by positivity)]; linarith

omit hw1 hw0 in
/-- The sum over the momenta is replaced by its bound. -/
theorem raw_alg {V S P X Y w b l g : ℝ} (hV0 : 0 < V) (hb : 0 < b) (hl : 0 < l) (hP : 0 ≤ P) (hS : 0 ≤ S) (hg : g ≤ w * V)
    (F : V * X ≤ Y + 1 / 3 * g * ((3 * V + 2 * P) / l ^ 2 + 2 * b / l * (3 * S))) : V * X ≤ Y + 1 / 3 * (w * V) * ((3 * V + 2 * P) / l ^ 2 + 2 * b / l * (3 * S)) := by
  have h : 0 ≤ (3 * V + 2 * P) / l ^ 2 + 2 * b / l * (3 * S) := by positivity
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 1 / 3)) h
  linarith

omit hw1 hw0 in
/-- The sum of the numbers on the bonds. -/
theorem bond_numbers : ∑ b : Bond 3 L, ((1 + 2 * Mn M β lam w (fun _ c => if c b = 0 then (1 : ℝ) else 0)) / lam ^ 2
      + 2 * β / lam * Mn M β lam w fun g c => (GG (M := M) β lam g c b.1 b.1 + GG (M := M) β lam g c (head b) (head b)) / 2)
    = (3 * (L : ℝ) ^ 3 + 2 * ∑ b : Bond 3 L, Mn M β lam w fun _ c => if c b = 0 then (1 : ℝ) else 0) / lam ^ 2
      + 2 * β / lam * (3 * ∑ x : Vertex L, Mn M β lam w fun g c => GG (M := M) β lam g c x x) := by
  rw [sum_add_distrib, ← sum_div, sum_add_distrib, ← mul_sum, ← mul_sum]; congr 2
  · congr 1; rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]; push_cast
    have := card_V (L := L); rw [this]; ring
  · rw [← Mn_sum, ← Mn_sum, ← Mn_mul]; congr 1; funext g c; exact bond_sum fun x => GG (M := M) β lam g c x x

/-- The bound in the form in which the sums over the momenta have been done. -/
theorem order_raw {r : ℕ} [NeZero r] (hβ : 0 < β) (hl : 0 < lam) {W : ℝ} (hW : ∑ p ∈ univ.erase (0 : Site 3 (2 * r)), 1 / Potts.LS.eps p ≤ W * ((2 * r : ℕ) : ℝ) ^ 3) :
    ((2 * r : ℕ) : ℝ) ^ 3 * (β ^ 2 * ∑ x : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x x ^ 2)
      ≤ β ^ 2 * (∑ x : Vertex (2 * r), ∑ y : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x y ^ 2) + 1 / 3 * (W * ((2 * r : ℕ) : ℝ) ^ 3) *
        ((3 * ((2 * r : ℕ) : ℝ) ^ 3 + 2 * ∑ b : Bond 3 (2 * r), Mn M β lam w fun _ c => if c b = 0 then (1 : ℝ) else 0) / lam ^ 2
          + 2 * β / lam * (3 * ∑ x : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x x)) := by
  have F := fourier (L := 2 * r) (Q := fun x y => Mn M β lam w fun g c => (β * GG (M := M) β lam g c x y) ^ 2)
    (K := fun b => (1 + 2 * Mn M β lam w (fun _ c => if c b = 0 then (1 : ℝ) else 0)) / lam ^ 2
      + 2 * β / lam * Mn M β lam w fun g c => (GG (M := M) β lam g c b.1 b.1 + GG (M := M) β lam g c (head b) (head b)) / 2) (infra (M := M) hw1 hw0 hβ hl)
  rw [bond_numbers] at F
  beta_reduce at F
  have e1 : ∀ x y : Vertex (2 * r), Mn M β lam w (fun g c => (β * GG (M := M) β lam g c x y) ^ 2) = β ^ 2 * Mn M β lam w fun g c => GG (M := M) β lam g c x y ^ 2 := by
    intro x y; rw [← Mn_mul]; congr 1; funext g c; ring
  have e2 : ∑ x : Vertex (2 * r), Mn M β lam w (fun g c => (β * GG (M := M) β lam g c x x) ^ 2) = β ^ 2 * ∑ x : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x x ^ 2 := by
    rw [mul_sum]; exact sum_congr rfl fun x _ => e1 x x
  have e3 : ∑ x : Vertex (2 * r), ∑ y : Vertex (2 * r), Mn M β lam w (fun g c => (β * GG (M := M) β lam g c x y) ^ 2)
      = β ^ 2 * ∑ x : Vertex (2 * r), ∑ y : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x y ^ 2 := by
    rw [mul_sum]; refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]; exact sum_congr rfl fun y _ => e1 x y
  rw [e2, e3] at F
  have hP0 : 0 ≤ ∑ b : Bond 3 (2 * r), Mn M β lam w fun _ c => if c b = 0 then (1 : ℝ) else 0 := sum_nonneg fun b _ => Mn_nonneg hw1 hw0 fun g c => by split_ifs <;> norm_num
  have hS0 : 0 ≤ ∑ x : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x x := sum_nonneg fun x _ => Mn_nonneg hw1 hw0 fun g c => (GG_abs (M := M) (lam := lam) g c hβ x x).2
  have hV0 : 0 < ((2 * r : ℕ) : ℝ) ^ 3 := Lpos3
  exact raw_alg hV0 hβ hl hP0 hS0 hW F

/-- **The sum over all pairs.** -/
theorem order_sum {r : ℕ} [NeZero r] (hβ : 0 < β) (hl : 0 < lam) {W : ℝ} (hW : ∑ p ∈ univ.erase (0 : Site 3 (2 * r)), 1 / Potts.LS.eps p ≤ W * ((2 * r : ℕ) : ℝ) ^ 3) :
    Gm M β lam w (2 * r) ^ 2 - W * ((1 + 2 * pm M β lam w (2 * r)) / (β * lam) ^ 2 + 2 * Gm M β lam w (2 * r) / (β * lam))
      ≤ (∑ x : Vertex (2 * r), ∑ y : Vertex (2 * r), Mn M β lam w fun g c => gg (M := M) β lam g c x y ^ 2) / (((2 * r : ℕ) : ℝ) ^ 3) ^ 2 := by
  have F := order_raw (M := M) hw1 hw0 hβ hl hW
  have c1 : (∑ x : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x x) ^ 2 ≤ ((2 * r : ℕ) : ℝ) ^ 3 * ∑ x : Vertex (2 * r), Mn M β lam w fun g c => GG (M := M) β lam g c x x ^ 2 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Vertex (2 * r)))) (f := fun x => Mn M β lam w fun g c => GG (M := M) β lam g c x x)
    rw [card_univ, card_V] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => Mn_sq hw1 hw0 _) Lpos3.le)
  have c2 : ∑ x : Vertex (2 * r), ∑ y : Vertex (2 * r), Mn M β lam w (fun g c => GG (M := M) β lam g c x y ^ 2) ≤ ∑ x : Vertex (2 * r), ∑ y : Vertex (2 * r), Mn M β lam w fun g c => gg (M := M) β lam g c x y ^ 2 := by
    simp only [← Mn_sum]; exact Mn_mono hw1 hw0 fun g c => GG_sq (M := M) (lam := lam) g c hβ
  exact order_alg Lpos3 hβ hl c1 c2 F

/-- **The local term from below.** -/
theorem Gm_ge (hb : ∀ b : Bond 3 L, b.1 ≠ head b) (hβ : 0 < β) {al ka : ℝ} (h0 : 0 ≤ al) (h1 : al ≤ 1)
    (ht : ∀ s, 0 ≤ s → al * s - ka * (s ^ 2 * Real.tanh s) ≤ Real.tanh s) : em M β lam w L * (al - 3 / 2 * ka * (β * lam)) ≤ Gm M β lam w L := by
  have hV0 : 0 < (L : ℝ) ^ 3 := Lpos3
  unfold em Gm; rw [← Mn_sum, ← Mn_sum, le_div_iff₀ hV0]
  set E := Mn M β lam w fun g c => ∑ b : Bond 3 L, (c b : ℝ) * gg (M := M) β lam g c b.1 (head b) with hE
  have key : Mn M β lam w (fun g c => (al / 3 - ka * (β * lam / 2)) * ∑ b : Bond 3 L, (c b : ℝ) * gg (M := M) β lam g c b.1 (head b)) ≤ Mn M β lam w fun g c => ∑ x : Vertex L, GG (M := M) β lam g c x x := by
    refine Mn_mono hw1 hw0 fun g c => ?_
    have a1 := local_bound (M := M) (lam := lam) g c hb hβ h1 ht
    have a2 := mul_le_mul_of_nonneg_left (bond_gg (M := M) (β := β) (lam := lam) g c) h0
    linarith
  rw [Mn_mul, ← hE] at key
  refine le_trans (le_of_eq ?_) key
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
  field_simp

end Mean
end Heat
