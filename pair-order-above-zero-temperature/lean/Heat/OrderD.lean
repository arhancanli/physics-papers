import Heat.OrderB
import Heat.OrderC

/-!
# The partition function from below, and the mean energy

`zone_lower`: for signs of the form `c_b = ε_x ε_y` a product state gives `Z ≥ exp(3 V s M²/4)`. `fiber`: at most two `ε` give the same signs, because the
torus is connected. `em_ge`: the lower bound of the mean energy of a bond. `pm_le`: the probability of an edge without a sign.
-/

open Finset Matrix

namespace Heat

/-! ### Product states -/
section Product
variable {V s : Type} [Fintype V] [DecidableEq V] [Fintype s] [DecidableEq s]

/-- The quadratic form of a tensor product in a product vector. -/
theorem form_ten (w : V → s → ℂ) (F : V → Matrix s s ℂ) : ∑ η : V → s, ∑ ζ : V → s, (∏ x, w x (η x)) * ten F η ζ * ∏ x, w x (ζ x) = ∏ x, ∑ a, ∑ b, w x a * F x a b * w x b := by
  have h1 := Finset.prod_univ_sum (fun _ : V => (univ : Finset s)) fun x a => ∑ b, w x a * F x a b * w x b
  rw [Fintype.piFinset_univ] at h1; rw [h1]; refine sum_congr rfl fun η _ => ?_
  have h2 := Finset.prod_univ_sum (fun _ : V => (univ : Finset s)) fun x b => w x (η x) * F x (η x) b * w x b
  rw [Fintype.piFinset_univ] at h2; rw [h2]; refine sum_congr rfl fun ζ _ => ?_
  unfold ten; rw [← prod_mul_distrib, ← prod_mul_distrib]

/-- One factor. -/
theorem form_site (w : V → s → ℂ) {N : ℂ} (hN : ∀ x, ∑ a, w x a * w x a = N) (x : V) (A : Matrix s s ℂ) {α : ℂ} (hA : ∑ a, ∑ b, w x a * A a b * w x b = N * α) :
    ∑ η : V → s, ∑ ζ : V → s, (∏ x, w x (η x)) * site x A η ζ * ∏ x, w x (ζ x) = N ^ Fintype.card V * α := by
  rw [site_ten, form_ten]
  have one : ∀ z, ∑ a, ∑ b, w z a * (1 : Matrix s s ℂ) a b * w z b = N := fun z => by
    rw [← hN z]; refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb)]; ring) (by simp), Matrix.one_apply_eq, mul_one]
  have e : ∀ z, ∑ a, ∑ b, w z a * (if z = x then A else 1) a b * w z b = N * if z = x then α else 1 := by
    intro z; by_cases h : z = x
    · subst h; simp only [if_true]; exact hA
    · simp only [if_neg h, one z, mul_one]
  simp only [e]; rw [prod_mul_distrib, prod_const, card_univ, prod_ite_eq']; simp
/-- Two factors. -/
theorem form_two (w : V → s → ℂ) {N : ℂ} (hN : ∀ x, ∑ a, w x a * w x a = N) {x y : V} (hxy : x ≠ y) (A B : Matrix s s ℂ) {α β : ℂ}
    (hA : ∑ a, ∑ b, w x a * A a b * w x b = N * α) (hB : ∑ a, ∑ b, w y a * B a b * w y b = N * β) :
    ∑ η : V → s, ∑ ζ : V → s, (∏ x, w x (η x)) * (site x A * site y B) η ζ * ∏ x, w x (ζ x) = N ^ Fintype.card V * (α * β) := by
  have e0 : site x A * site y B = ten fun z => if z = x then A else if z = y then B else 1 := by
    rw [site_ten, site_ten, ten_mul]; congr 1; funext z; rw [Pi.mul_apply]
    by_cases h1 : z = x
    · rw [if_pos h1, if_neg fun h2 => hxy (h1.symm.trans h2), if_pos h1, Matrix.mul_one]
    · rw [if_neg h1, if_neg h1, Matrix.one_mul]
  rw [e0, form_ten]
  have one : ∀ z, ∑ a, ∑ b, w z a * (1 : Matrix s s ℂ) a b * w z b = N := fun z => by
    rw [← hN z]; refine sum_congr rfl fun a _ => ?_
    rw [sum_eq_single a (fun b _ hb => by rw [Matrix.one_apply_ne (Ne.symm hb)]; ring) (by simp), Matrix.one_apply_eq, mul_one]
  have e : ∀ z, ∑ a, ∑ b, w z a * (if z = x then A else if z = y then B else 1) a b * w z b = N * ((if z = x then α else 1) * if z = y then β else 1) := by
    intro z; by_cases h : z = x
    · subst h; simp only [if_true, if_neg hxy, mul_one]; exact hA
    · by_cases h' : z = y
      · subst h'; simp only [if_neg h, if_true, one_mul]; exact hB
      · simp only [if_neg h, if_neg h', one z, mul_one]
  simp only [e]; rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_univ, prod_ite_eq', prod_ite_eq']; simp
end Product

section Lower
variable {L M : ℕ} [NeZero L]

/-- `± 1`. -/
def sgn (e : Bool) : ℝ := if e = true then 1 else -1
/-- The state of one spin along `± ` the first axis. -/
def st (e b : Bool) : ℂ := if e = true ∨ b = false then 1 else -1

theorem st_sq (e : Bool) : ∑ a, st e a * st e a = 2 := by rw [Fintype.sum_bool]; cases e <;> simp [st] <;> norm_num
theorem st_one (e : Bool) : ∑ a, ∑ b, st e a * half₁ a b * st e b = 2 * ((sgn e : ℝ) / 2 : ℂ) := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; cases e <;> simp [st, half₁, sgn] <;> norm_num
theorem st_two (e : Bool) : ∑ a, ∑ b, st e a * half₂ a b * st e b = 2 * 0 := by
  rw [Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]; cases e <;> simp [st, half₂]

/-- The state of one vertex. -/
def stv (e : Bool) (η : Sp M) : ℂ := ∏ i, st e (η i)
theorem stv_sq (e : Bool) : ∑ a : Sp M, stv e a * stv e a = (2 : ℂ) ^ M := by
  have h := Finset.prod_univ_sum (fun _ : Fin M => (univ : Finset Bool)) fun _ a => st e a * st e a
  rw [Fintype.piFinset_univ] at h; simp only [st_sq, prod_const, card_univ, Fintype.card_fin] at h
  rw [h]; exact sum_congr rfl fun a _ => by unfold stv; rw [← prod_mul_distrib]
theorem stv_sum (e : Bool) (h : Matrix Bool Bool ℂ) {α : ℂ} (hA : ∑ a, ∑ b, st e a * h a b * st e b = 2 * α) :
    ∑ a : Sp M, ∑ b : Sp M, stv e a * (∑ i, site i h : Matrix (Sp M) (Sp M) ℂ) a b * stv e b = (2 : ℂ) ^ M * (M * α) := by
  have one : ∀ i : Fin M, ∑ a : Sp M, ∑ b : Sp M, stv e a * site i h a b * stv e b = (2 : ℂ) ^ M * α := by
    intro i; have := form_site (fun _ : Fin M => st e) (fun _ => st_sq e) i h hA; rw [Fintype.card_fin] at this; exact this
  simp only [Matrix.sum_apply, mul_sum, sum_mul]
  rw [sum_congr rfl fun a _ => sum_comm, sum_comm]; simp only [one]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The signs of a field of `± 1` on the vertices. -/
def cs (ε : Vertex L → Bool) (b : Bond 3 L) : SignType := if ε b.1 = ε (head b) then 1 else -1

theorem cs_sgn (ε : Vertex L → Bool) (b : Bond 3 L) : ((cs ε b : SignType) : ℝ) * (sgn (ε b.1) * sgn (ε (head b))) = 1 := by
  unfold cs; cases ε b.1 <;> cases ε (head b) <;> simp [sgn]

/-- **The partition function from below.** -/
theorem zone_lower (hb : ∀ b : Bond 3 L, b.1 ≠ head b) (β lam : ℝ) (ε : Vertex L → Bool) :
    Real.exp (3 * (L : ℝ) ^ 3 * (β * lam) * ((M : ℝ) ^ 2 / 4)) ≤ Zone (spin₁ M) (spin₂ M) β lam (fun _ : Vertex L => true) (cs ε) := by
  have hh : (((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) (fun _ : Vertex L => true) (cs ε)).IsHermitian := Ah_herm (M := M) (β * lam) _ _
  obtain ⟨U, a, he⟩ := exists_eig hh
  set ψ : (Vertex L → Sp M) → ℝ := fun η => ∏ x, ∏ i, (if ε x = true ∨ η x i = false then (1 : ℝ) else -1) with hψ
  have ψc : ∀ η, ((ψ η : ℝ) : ℂ) = ∏ x, stv (ε x) (η x) := by
    intro η; rw [hψ]; unfold stv st; push_cast
    exact prod_congr rfl fun x _ => prod_congr rfl fun i _ => by split_ifs <;> simp
  set N : ℝ := ((2 : ℝ) ^ M) ^ Fintype.card (Vertex L) with hN
  have hN0 : 0 < N := by positivity
  have h1 : ∑ η, ψ η ^ 2 = N := by
    have : ∀ η, ψ η ^ 2 = 1 := by
      intro η; rw [hψ]; simp only; rw [← prod_pow]; refine prod_eq_one fun x _ => ?_
      rw [← prod_pow]; exact prod_eq_one fun i _ => by split_ifs <;> norm_num
    simp only [this]; rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; push_cast; rfl
  have bond : ∀ b : Bond 3 L, ∑ η : Vertex L → Sp M, ∑ ζ : Vertex L → Sp M, (∏ x, stv (ε x) (η x)) * (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)) η ζ * ∏ x, stv (ε x) (ζ x)
      = ((N * (sgn (ε b.1) * sgn (ε (head b)) * ((M : ℝ) ^ 2 / 4)) : ℝ) : ℂ) := by
    intro b
    have f1 := form_two (fun x => stv (M := M) (ε x)) (fun x => stv_sq (ε x)) (hb b) (spin₁ M) (spin₁ M) (stv_sum (ε b.1) half₁ (st_one _)) (stv_sum (ε (head b)) half₁ (st_one _))
    have f2 := form_two (fun x => stv (M := M) (ε x)) (fun x => stv_sq (ε x)) (hb b) (spin₂ M) (spin₂ M) (stv_sum (ε b.1) half₂ (st_two _)) (stv_sum (ε (head b)) half₂ (st_two _))
    simp only [Matrix.add_apply, mul_add, add_mul, sum_add_distrib]
    rw [f1, f2, hN]; push_cast; ring
  have h2 : ∑ η, ∑ ζ, ψ η * ((((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) (fun _ : Vertex L => true) (cs ε)) η ζ).re * ψ ζ = N * (3 * (L : ℝ) ^ 3 * (β * lam) * ((M : ℝ) ^ 2 / 4)) := by
    have c1 : ∑ η, ∑ ζ, ((ψ η : ℝ) : ℂ) * (((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) (fun _ : Vertex L => true) (cs ε)) η ζ * ((ψ ζ : ℝ) : ℂ)
        = ((N * (3 * (L : ℝ) ^ 3 * (β * lam) * ((M : ℝ) ^ 2 / 4)) : ℝ) : ℂ) := by
      simp only [ψc]; unfold hop
      have e : ∀ η ζ : Vertex L → Sp M, (∏ x, stv (ε x) (η x)) * (((β * lam : ℝ) : ℂ) • ∑ b : Bond 3 L, ((((cs ε b : SignType) : ℝ) * on (fun _ : Vertex L => true) b.1 * on (fun _ : Vertex L => true) (head b) : ℝ) : ℂ) •
          (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M))) η ζ * (∏ x, stv (ε x) (ζ x))
          = ∑ b : Bond 3 L, ((β * lam * ((cs ε b : SignType) : ℝ) : ℝ) : ℂ) * ((∏ x, stv (ε x) (η x)) * (site b.1 (spin₁ M) * site (head b) (spin₁ M) + site b.1 (spin₂ M) * site (head b) (spin₂ M)) η ζ * ∏ x, stv (ε x) (ζ x)) := by
        intro η ζ; rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum, mul_sum, sum_mul]; refine sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_apply, smul_eq_mul]; unfold on; simp only [if_true, mul_one]; push_cast; ring
      simp only [e]; rw [sum_congr rfl fun η _ => sum_comm, sum_comm]
      simp only [← mul_sum, bond]
      have e2 : ∀ b : Bond 3 L, ((β * lam * ((cs ε b : SignType) : ℝ) : ℝ) : ℂ) * ((N * (sgn (ε b.1) * sgn (ε (head b)) * ((M : ℝ) ^ 2 / 4)) : ℝ) : ℂ) = ((β * lam * N * ((M : ℝ) ^ 2 / 4) : ℝ) : ℂ) := by
        intro b; rw [← Complex.ofReal_mul]; congr 1
        linear_combination (β * lam * N * ((M : ℝ) ^ 2 / 4)) * cs_sgn ε b
      simp only [e2]; rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      have := card_V (L := L); push_cast; rw [show ((Fintype.card (Vertex L) : ℕ) : ℂ) = (((L : ℝ) ^ 3 : ℝ) : ℂ) from by rw [← this]; push_cast; rfl]; push_cast; ring
    have c2 := congrArg Complex.re c1
    rw [Complex.ofReal_re, Complex.re_sum] at c2; rw [← c2]; refine sum_congr rfl fun η _ => ?_
    rw [Complex.re_sum]; refine sum_congr rfl fun ζ _ => ?_
    generalize (((β * lam : ℝ) : ℂ) • hop (spin₁ M) (spin₂ M) (fun _ : Vertex L => true) (cs ε)) η ζ = z
    have e : ((ψ η : ℝ) : ℂ) * z * ((ψ ζ : ℝ) : ℂ) = ((ψ η * ψ ζ : ℝ) : ℂ) * z := by push_cast; ring
    rw [e, Complex.re_ofReal_mul]; ring
  have h := he.pb_lower ψ hN0 h1
  rw [h2, mul_comm N, mul_div_assoc, div_self hN0.ne', mul_one] at h
  exact h

/-! ### At most two fields give the same signs -/
theorem const_of_step {F : Vertex L → Bool} (h : ∀ x j, F (x + ev j) = F x) (x : Vertex L) : F x = F 0 := by
  have h1 : ∀ (n : ℕ) (x : Vertex L) (j : Fin 3), F (x + n • ev j) = F x := by
    intro n; induction n with
    | zero => intro x j; rw [zero_smul, add_zero]
    | succ n ih => intro x j; rw [succ_nsmul, ← add_assoc, h, ih]
  have e : x = 0 + (x 0).val • (ev 0 : Vertex L) + (x 1).val • (ev 1 : Vertex L) + (x 2).val • (ev 2 : Vertex L) := by
    have s : ∀ (n : ℕ) (j k : Fin 3), (n • (ev j : Vertex L)) k = if k = j then (n : ZMod L) else 0 := by
      intro n j k; rw [Pi.smul_apply]; unfold ev; rw [Pi.single_apply]; split_ifs <;> simp
    have v : ∀ j, (((x j).val : ℕ) : ZMod L) = x j := fun j => ZMod.natCast_zmod_val _
    funext k; simp only [Pi.add_apply, Pi.zero_apply, s, v]; fin_cases k <;> simp
  rw [e, h1, h1, h1]

theorem fiber (F : (Bond 3 L → SignType) → ℝ) (hF : ∀ c, 0 ≤ F c) : ∑ ε : Vertex L → Bool, F (cs ε) ≤ 2 * ∑ c, F c := by
  have e : ∑ ε : Vertex L → Bool, F (cs ε) = ∑ c, (#(univ.filter fun ε : Vertex L → Bool => cs ε = c) : ℝ) * F c := by
    have : ∀ ε : Vertex L → Bool, F (cs ε) = ∑ c, if cs ε = c then F c else 0 := fun ε => by simp
    simp only [this]; rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  rw [e, mul_sum]; refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right ?_ (hF c)
  have : #(univ.filter fun ε : Vertex L → Bool => cs ε = c) ≤ 2 := by
    by_cases hne : (univ.filter fun ε : Vertex L → Bool => cs ε = c).Nonempty
    · obtain ⟨ε₀, h0⟩ := hne
      rw [mem_filter] at h0
      refine (card_le_card (t := {ε₀, fun x => !ε₀ x}) fun ε hε => ?_).trans card_le_two
      rw [mem_filter] at hε
      have hs : ∀ x j, (ε (x + ev j) == ε₀ (x + ev j)) = (ε x == ε₀ x) := by
        intro x j
        have := congrFun (hε.2.trans h0.2.symm) (x, j)
        unfold cs at this; change (if ε x = ε (x + ev j) then (1 : SignType) else -1) = if ε₀ x = ε₀ (x + ev j) then 1 else -1 at this
        revert this
        generalize ε x = p; generalize ε (x + ev j) = q; generalize ε₀ x = p'; generalize ε₀ (x + ev j) = q'
        revert p q p' q'; decide
      have hc := const_of_step (F := fun x => ε x == ε₀ x) hs
      rw [mem_insert, mem_singleton]
      by_cases h : (ε 0 == ε₀ 0) = true
      · left; funext x; have := (hc x).trans h; simpa using this
      · right; funext x; have h' : (ε x == ε₀ x) = false := (hc x).trans (by simpa using h)
        cases h1 : ε x <;> cases h2 : ε₀ x <;> simp_all
    · rw [not_nonempty_iff_eq_empty] at hne; rw [hne]; simp
  exact_mod_cast this

/-! ### The mean energy -/
variable {β lam : ℝ} {w : Bool → ℝ} (hw1 : 0 < w true) (hw0 : 0 ≤ w false)
include hw1 hw0

theorem sum_w : ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), (∏ x, w (p.1 x)) * ∏ b : Bond 3 L, signProb (p.2 b) = (w true + w false) ^ Fintype.card (Vertex L) := by
  rw [Fintype.sum_prod_type]; dsimp only; rw [← Finset.sum_mul_sum]
  have h1 := Finset.prod_univ_sum (fun _ : Vertex L => (univ : Finset Bool)) fun _ a => w a
  have h2 := Finset.prod_univ_sum (fun _ : Bond 3 L => (univ : Finset SignType)) fun _ a => signProb a
  rw [Fintype.piFinset_univ] at h1 h2
  rw [← h1, ← h2]; simp only [Fintype.sum_bool, sum_sign]
  have : signProb 0 + signProb (-1) + signProb 1 = 1 := by unfold signProb; rw [if_pos rfl, if_neg m1_ne, if_neg p1_ne]; norm_num
  rw [this, prod_const_one, mul_one, prod_const, card_univ]

theorem upper_all : (∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2) * Real.exp (-(12 * (β * lam) * (L : ℝ) ^ 3 * em M β lam w L))
    ≤ (((2 : ℝ) ^ M) ^ Fintype.card (Vertex L)) ^ 2 * (w true + w false) ^ Fintype.card (Vertex L) := by
  set D := ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 with hD
  have hD0 : 0 < D := weight_sum_pos hw1 hw0
  set K : ℝ := ((2 : ℝ) ^ M) ^ Fintype.card (Vertex L) with hK
  have hK0 : 0 < K := by positivity
  set q : (Vertex L → Bool) → (Bond 3 L → SignType) → ℝ := fun g c => 2 * (β * lam) * ∑ b : Bond 3 L, (c b : ℝ) * gg (M := M) β lam g c b.1 (head b) with hq
  set m := Mn M β lam w q with hm
  have hV := (Lpos3 (L := L)).ne'
  have em_eq : 12 * (β * lam) * (L : ℝ) ^ 3 * em M β lam w L = 2 * m := by
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne L)
    rw [hm, hq]; rw [Mn_mul, Mn_sum]; unfold em; field_simp; ring
  rw [em_eq, ← sum_w hw1 hw0, mul_sum]
  have h1 : ∀ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 * (Real.exp (-(2 * m)) * (1 - 2 * (q p.1 p.2 - m)))
      ≤ K ^ 2 * ((∏ x, w (p.1 x)) * ∏ b : Bond 3 L, signProb (p.2 b)) := by
    intro p
    have hw := weight_nonneg (L := L) (M := M) (β := β) (lam := lam) hw1 hw0 p.1 p.2
    have t := Real.add_one_le_exp (-(2 * (q p.1 p.2 - m)))
    have t2 : Real.exp (-(2 * m)) * (1 - 2 * (q p.1 p.2 - m)) ≤ Real.exp (-(2 * q p.1 p.2)) := by
      have := mul_le_mul_of_nonneg_left t (Real.exp_pos (-(2 * m))).le
      rw [← Real.exp_add, show -(2 * m) + -(2 * (q p.1 p.2 - m)) = -(2 * q p.1 p.2) by ring] at this; linarith
    refine (mul_le_mul_of_nonneg_left t2 hw).trans ?_
    rw [weight_eq hw1 hw0, mul_comm (K ^ 2), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (prod_nonneg fun _ _ => w_nonneg hw1 hw0 _) (prod_nonneg fun _ _ => (sp_pos _).le))
    have z := zone_upper (M := M) (β := β) (lam := lam) p.1 p.2
    have z0 := (Zone_pos' (M := M) β lam p.1 p.2).le
    have z2 := pow_le_pow_left₀ z0 z 2
    have e : (K * Real.exp (q p.1 p.2)) ^ 2 * Real.exp (-(2 * q p.1 p.2)) = K ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add, show ((2 : ℕ) : ℝ) * q p.1 p.2 + -(2 * q p.1 p.2) = 0 by push_cast; ring, Real.exp_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right z2 (Real.exp_pos _).le).trans (le_of_eq e)
  refine le_trans (le_of_eq ?_) (sum_le_sum fun p _ => h1 p)
  have h2 : ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 * q p.1 p.2 = m * D := by
    have : m = (∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 * q p.1 p.2) / D := by
      rw [hm, Mn_eq, sum_div]; exact sum_congr rfl fun p _ => by unfold nw; ring
    rw [this]; field_simp
  have e : ∀ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 * (Real.exp (-(2 * m)) * (1 - 2 * (q p.1 p.2 - m)))
      = Real.exp (-(2 * m)) * ((1 + 2 * m) * weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 - 2 * (weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 * q p.1 p.2)) := fun p => by ring
  simp only [e, ← mul_sum, sum_sub_distrib]; rw [h2, ← hD]; ring

theorem lower_all (hb : ∀ b : Bond 3 L, b.1 ≠ head b) : w true ^ Fintype.card (Vertex L) * (1 / 4) ^ (3 * Fintype.card (Vertex L)) * 2 ^ Fintype.card (Vertex L) * Real.exp (3 * (L : ℝ) ^ 3 * (β * lam) * ((M : ℝ) ^ 2 / 2))
    ≤ 2 * ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 := by
  have h1 : ∑ c : Bond 3 L → SignType, weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w (fun _ => true) c
      ≤ ∑ p : (Vertex L → Bool) × (Bond 3 L → SignType), weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    exact single_le_sum (f := fun g : Vertex L → Bool => ∑ c : Bond 3 L → SignType, weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w g c)
      (fun g _ => sum_nonneg fun c _ => weight_nonneg hw1 hw0 g c) (mem_univ fun _ => true)
  have h2 := fiber (L := L) (fun c => weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w (fun _ => true) c) fun c => weight_nonneg hw1 hw0 _ c
  refine le_trans ?_ (h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num)))
  have h3 : ∀ ε : Vertex L → Bool, w true ^ Fintype.card (Vertex L) * (1 / 4) ^ (3 * Fintype.card (Vertex L)) * Real.exp (3 * (L : ℝ) ^ 3 * (β * lam) * ((M : ℝ) ^ 2 / 2))
      ≤ weight (d := 3) (L := L) (spin₁ M) (spin₂ M) β lam 0 w (fun _ => true) (cs ε) := by
    intro ε
    rw [weight_eq hw1 hw0]
    have e1 : ∏ b : Bond 3 L, signProb (cs ε b) = (1 / 4) ^ (3 * Fintype.card (Vertex L)) := by
      have : ∀ b : Bond 3 L, signProb (cs ε b) = 1 / 4 := fun b => by
        unfold cs; by_cases h : ε b.1 = ε (head b)
        · rw [if_pos h]; unfold signProb; rw [if_neg p1_ne]
        · rw [if_neg h]; unfold signProb; rw [if_neg m1_ne]
      simp only [this]; rw [prod_const, card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]
    rw [e1, prod_const, card_univ]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have z := pow_le_pow_left₀ (Real.exp_pos _).le (zone_lower (M := M) hb β lam ε) 2
    refine le_trans (le_of_eq ?_) z
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 := sum_le_sum fun ε (_ : ε ∈ (univ : Finset (Vertex L → Bool))) => h3 ε
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul] at h4
  refine le_trans (le_of_eq ?_) h4; push_cast; ring

/-- **The mean energy of a bond from below.** -/
theorem em_ge (hb : ∀ b : Bond 3 L, b.1 ≠ head b) : 3 / 2 * (β * lam) * (M : ℝ) ^ 2 - (2 * M + 5) * Real.log 2 - Real.log ((w true + w false) / w true) - Real.log 2 / (L : ℝ) ^ 3
    ≤ 12 * (β * lam) * em M β lam w L := by
  set V : ℝ := (L : ℝ) ^ 3 with hV
  have hV0 : 0 < V := Lpos3
  set n := Fintype.card (Vertex L) with hn
  have hnV : (n : ℝ) = V := card_V
  have u := upper_all (L := L) (M := M) (β := β) (lam := lam) hw1 hw0
  have l := lower_all (L := L) (M := M) (β := β) (lam := lam) hw1 hw0 hb
  have hE := Real.exp_pos (-(12 * (β * lam) * V * em M β lam w L))
  have h := (mul_le_mul_of_nonneg_right l hE.le).trans (le_of_eq (mul_assoc _ _ _)) |>.trans (mul_le_mul_of_nonneg_left u (by norm_num : (0 : ℝ) ≤ 2))
  have w2 : 0 < w true + w false := by linarith
  have h5 := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_exp, Real.log_exp, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow] at h5
  rw [Real.log_div w2.ne' hw1.ne']
  push_cast at h5; rw [hnV] at h5
  have key : V * (3 / 2 * (β * lam) * (M : ℝ) ^ 2 - (2 * M + 5) * Real.log 2 - (Real.log (w true + w false) - Real.log (w true)) - Real.log 2 / V) ≤ V * (12 * (β * lam) * em M β lam w L) := by
    have e : V * (Real.log 2 / V) = Real.log 2 := by field_simp
    rw [mul_sub, e]; nlinarith
  exact le_of_mul_le_mul_left key hV0

/-- **The probability of an edge without a sign.** -/
theorem pm_le {κ : ℝ} (hκ : ∀ (g : Vertex L → Bool) (c : Bond 3 L → SignType) x, 2 * gg (M := M) β lam g c x x ≤ κ) : 2 * em M β lam w L ≤ (1 - pm M β lam w L) * κ := by
  have hV0 : 0 < (L : ℝ) ^ 3 := Lpos3
  have h1 : ∑ b : Bond 3 L, Mn M β lam w (fun g c => 2 * ((c b : ℝ) * gg (M := M) β lam g c b.1 (head b))) ≤ ∑ b : Bond 3 L, (κ - κ * Mn M β lam w fun _ c => if c b = 0 then 1 else 0) := by
    refine sum_le_sum fun b _ => ?_
    have : κ - κ * Mn M β lam w (fun (_ : Vertex L → Bool) (c : Bond 3 L → SignType) => if c b = 0 then (1 : ℝ) else 0) = Mn M β lam w fun _ c => κ - κ * if c b = 0 then (1 : ℝ) else 0 := by
      rw [Mn_sub, Mn_mul, Mn_const hw1 hw0]
    rw [this]; refine Mn_mono hw1 hw0 fun g c => ?_
    have a1 := abs_le.1 (gg_abs (M := M) (β := β) (lam := lam) g c b.1 (head b)).1
    have a2 := hκ g c b.1; have a3 := hκ g c (head b)
    rcases sign_cases (c b) with e | e | e <;> rw [e]
    · simp
    · rw [if_neg m1_ne]; simp only [SignType.coe_neg_one]; linarith [a1.1]
    · rw [if_neg p1_ne]; simp only [SignType.coe_one]; linarith [a1.2]
  simp only [Mn_mul, ← mul_sum, sum_sub_distrib] at h1
  rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul] at h1
  push_cast at h1; rw [card_V] at h1
  unfold em pm
  rw [mul_div_assoc', div_le_iff₀ (by positivity), sub_mul, one_mul, sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ (by positivity)]
  linarith

end Lower
end Heat
