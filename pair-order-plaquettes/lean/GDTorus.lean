import GDTheoremF

/-!
# Gaussian domination in discrete time on the torus of blocks (Theorem 4.1 of the paper)

Blocks are the points of `∏_μ ZMod (2 n_μ)`, `n_μ ≥ 1`; the bond `(B, μ)` joins `B` to `B + e_μ`; the signs are (2.4).
`mirT μ j` is the pair of planes of Section 4.2; its gauge is written explicitly (Lemma 4.3).
-/

open Finset

noncomputable section

namespace GD

/-! ## Signs on a ring of even length -/

section Ring
variable {n : ℕ} [NeZero n]

instance : NeZero (2 * n) := ⟨by have := NeZero.ne n; omega⟩

/-- `(-1)^x`, `0 ≤ x < 2 n`. -/
def σ (x : ZMod (2 * n)) : ℝ := (-1) ^ x.val

/-- The closing factor `(-1)^(n-1)` on the bond from `2 n - 1` to `0`. -/
def cl (x : ZMod (2 * n)) : ℝ := if x = -1 then (-1) ^ (n - 1) else 1

theorem pow_mod_even (m : ℕ) : ((-1 : ℝ)) ^ (m % (2 * n)) = (-1) ^ m := by
  conv_rhs => rw [← Nat.mod_add_div m (2 * n)]
  rw [pow_add, mul_assoc 2 n, pow_mul]; simp

theorem σ_add (x y : ZMod (2 * n)) : σ (x + y) = σ x * σ y := by
  unfold σ; rw [ZMod.val_add, pow_mod_even, pow_add]

theorem σ_sq (x : ZMod (2 * n)) : σ x * σ x = 1 := by unfold σ; rw [← mul_pow]; norm_num

theorem σ_one : σ (1 : ZMod (2 * n)) = -1 := by
  unfold σ
  have h : (1 : ZMod (2 * n)).val = 1 % (2 * n) := by
    have := ZMod.val_natCast (2 * n) 1; simpa using this
  rw [h, pow_mod_even]; norm_num

theorem σ_zero : σ (0 : ZMod (2 * n)) = 1 := by unfold σ; simp

theorem σ_neg (x : ZMod (2 * n)) : σ (-x) = σ x := by
  have h1 : σ x * σ (-x) = 1 := by rw [← σ_add, add_neg_cancel, σ_zero]
  have h2 := σ_sq x
  calc σ (-x) = (σ x * σ x) * σ (-x) := by rw [h2, one_mul]
    _ = σ x * (σ x * σ (-x)) := by ring
    _ = σ x := by rw [h1, mul_one]

theorem cl_sq (x : ZMod (2 * n)) : cl x * cl x = 1 := by
  unfold cl; split_ifs
  · rw [← mul_pow]; norm_num
  · norm_num

theorem val_reflect (z : ZMod (2 * n)) : (-z - 1).val = 2 * n - 1 - z.val := by
  have h := ZMod.val_lt z
  have hn := NeZero.ne n
  have e : (-z - 1 : ZMod (2 * n)) = ((2 * n - 1 - z.val : ℕ) : ZMod (2 * n)) := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self, ZMod.natCast_zmod_val]
    push_cast; ring
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem val_succ (z : ZMod (2 * n)) (h : z.val ≠ 2 * n - 1) : (z + 1).val = z.val + 1 := by
  have h1 := ZMod.val_lt z
  have e : (z + 1 : ZMod (2 * n)) = ((z.val + 1 : ℕ) : ZMod (2 * n)) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast_of_lt (by omega)]

theorem eq_neg_one_iff (z : ZMod (2 * n)) : z.val = 2 * n - 1 ↔ z = -1 := by
  have h := val_reflect (0 : ZMod (2 * n))
  simp only [neg_zero, zero_sub, ZMod.val_zero, Nat.sub_zero] at h
  rw [← h]
  exact ⟨fun h' => ZMod.val_injective _ h', fun h' => by rw [h']⟩

theorem val_reflect2 (z : ZMod (2 * n)) (h : z.val ≠ 2 * n - 1) : (-z - 2).val = 2 * n - 2 - z.val := by
  have e : (-z - 2 : ZMod (2 * n)) = -(z + 1) - 1 := by ring
  rw [e, val_reflect, val_succ z h]; omega

/-- The gauge along the direction of the reflection. -/
def Fg (j : ZMod (2 * n)) (m : ℕ) : ℝ :=
  (-1) ^ m * (cl j * ∏ i ∈ range m, (cl (j + 1 + (i : ZMod (2 * n))) * cl (j - 1 - (i : ZMod (2 * n)))))

theorem Fg_zero (j : ZMod (2 * n)) : Fg j 0 = cl j := by simp [Fg]

theorem Fg_sq (j : ZMod (2 * n)) (m : ℕ) : Fg j m * Fg j m = 1 := by
  unfold Fg
  have h1 : (∏ i ∈ range m, (cl (j + 1 + (i : ZMod (2 * n))) * cl (j - 1 - (i : ZMod (2 * n)))))
      * (∏ i ∈ range m, (cl (j + 1 + (i : ZMod (2 * n))) * cl (j - 1 - (i : ZMod (2 * n))))) = 1 := by
    rw [← prod_mul_distrib]
    refine prod_eq_one fun i _ => ?_
    have h2 := cl_sq (j + 1 + (i : ZMod (2 * n)))
    have h3 := cl_sq (j - 1 - (i : ZMod (2 * n)))
    linear_combination (cl (j - 1 - (i : ZMod (2 * n))) * cl (j - 1 - (i : ZMod (2 * n)))) * h2 + h3
  have h4 : ((-1 : ℝ) ^ m) * (-1) ^ m = 1 := by rw [← mul_pow]; norm_num
  have h5 := cl_sq j
  generalize (∏ i ∈ range m, (cl (j + 1 + (i : ZMod (2 * n))) * cl (j - 1 - (i : ZMod (2 * n))))) = X at *
  linear_combination (cl j * cl j * (X * X)) * h4 + (X * X) * h5 + h1

theorem Fg_succ (j : ZMod (2 * n)) (m : ℕ) :
    Fg j m * Fg j (m + 1) = - (cl (j + 1 + (m : ZMod (2 * n))) * cl (j - 1 - (m : ZMod (2 * n)))) := by
  have h : Fg j (m + 1) = - (Fg j m * (cl (j + 1 + (m : ZMod (2 * n))) * cl (j - 1 - (m : ZMod (2 * n))))) := by
    unfold Fg; rw [prod_range_succ, pow_succ]; ring
  rw [h]
  linear_combination (- (cl (j + 1 + (m : ZMod (2 * n))) * cl (j - 1 - (m : ZMod (2 * n))))) * Fg_sq j m

/-- One turn around the ring: the closing factor makes the two crossing bonds compatible. -/
theorem Fg_last (j : ZMod (2 * n)) : Fg j (n - 1) = cl (j + (n : ZMod (2 * n))) := by
  obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by have := NeZero.ne n; omega⟩
  have total : ∏ x : ZMod (2 * n), cl x = (-1) ^ (n - 1) := by
    unfold cl; rw [prod_ite_eq']; simp
  have shift : ∏ x : ZMod (2 * n), cl x = ∏ x : ZMod (2 * n), cl (j + x) :=
    (Equiv.prod_comp (Equiv.addLeft j) cl).symm
  have rg : ∏ x : ZMod (2 * n), cl (j + x) = ∏ m ∈ range (2 * n), cl (j + (m : ZMod (2 * n))) := by
    refine prod_nbij' (fun x => x.val) (fun m => (m : ZMod (2 * n))) ?_ ?_ ?_ ?_ ?_
    · intro x _; exact mem_range.2 (ZMod.val_lt x)
    · intro m _; exact mem_univ _
    · intro x _; exact ZMod.natCast_zmod_val x
    · intro m hm; exact ZMod.val_natCast_of_lt (mem_range.1 hm)
    · intro x _; rw [ZMod.natCast_zmod_val]
  have hc : ((n : ZMod (2 * n))) = (k : ZMod (2 * n)) + 1 := by
    have : ((n : ℕ) : ZMod (2 * n)) = ((k + 1 : ℕ) : ZMod (2 * n)) := by rw [← hk]
    rw [this]; push_cast; ring
  have hz : (2 : ZMod (2 * n)) * (n : ZMod (2 * n)) = 0 := by
    have := ZMod.natCast_self (2 * n); push_cast at this; exact this
  have split : ∏ m ∈ range (2 * n), cl (j + (m : ZMod (2 * n)))
      = (∏ i ∈ range k, cl (j + 1 + (i : ZMod (2 * n)))) * cl j *
        ((∏ i ∈ range k, cl (j - 1 - (i : ZMod (2 * n)))) * cl (j + (n : ZMod (2 * n)))) := by
    have h2n : 2 * n = (k + 1) + (k + 1) := by omega
    have e0 : range (2 * n) = range ((k + 1) + (k + 1)) := by rw [h2n]
    rw [e0, prod_range_add, prod_range_succ', prod_range_succ']
    congr 1
    · congr 1
      · refine prod_congr rfl fun i _ => ?_
        congr 1; push_cast; ring
      · simp
    · congr 1
      · rw [← prod_range_reflect]
        refine prod_congr rfl fun i hi => ?_
        have hi' := mem_range.1 hi
        congr 1
        have : ((k + 1 + (k - 1 - i + 1) : ℕ) : ZMod (2 * n)) = 2 * (n : ZMod (2 * n)) - 1 - (i : ZMod (2 * n)) := by
          have h3 : k + 1 + (k - 1 - i + 1) = 2 * k + 1 - i := by omega
          rw [h3, Nat.cast_sub (by omega), hc]; push_cast; ring
        rw [this, hz]; ring
      · congr 1; rw [hc]; push_cast; ring
  have hn1 : n - 1 = k := by omega
  have key : (∏ i ∈ range k, cl (j + 1 + (i : ZMod (2 * n)))) * cl j *
        ((∏ i ∈ range k, cl (j - 1 - (i : ZMod (2 * n)))) * cl (j + (n : ZMod (2 * n)))) = (-1) ^ k := by
    rw [← split, ← rg, ← shift, total, hn1]
  have h1 := Fg_sq j k
  rw [hn1]
  have hF : Fg j k = (-1) ^ k * (cl j * ((∏ i ∈ range k, cl (j + 1 + (i : ZMod (2 * n)))) *
      ∏ i ∈ range k, cl (j - 1 - (i : ZMod (2 * n))))) := by unfold Fg; rw [prod_mul_distrib]
  have hs : ((-1 : ℝ) ^ k) * (-1) ^ k = 1 := by rw [← mul_pow]; norm_num
  have hF2 : Fg j k * cl (j + (n : ZMod (2 * n))) = 1 := by
    rw [hF]; linear_combination ((-1 : ℝ) ^ k) * key + hs
  have h3 := cl_sq (j + (n : ZMod (2 * n)))
  calc Fg j k = Fg j k * (cl (j + (n : ZMod (2 * n))) * cl (j + (n : ZMod (2 * n)))) := by rw [h3, mul_one]
    _ = (Fg j k * cl (j + (n : ZMod (2 * n)))) * cl (j + (n : ZMod (2 * n))) := by ring
    _ = _ := by rw [hF2, one_mul]

end Ring

/-! ## The torus of blocks -/

/-- Blocks: points of the torus with sides `2 n_μ`. -/
def Blk {d : ℕ} (n : Fin d → ℕ) : Type := ∀ μ, ZMod (2 * n μ)
/-- Bonds: `(B, μ)` joins `B` to `B + e_μ`. -/
structure Bnd {d : ℕ} (n : Fin d → ℕ) where
  B : Blk n
  μ : Fin d

variable {d : ℕ} {n : Fin d → ℕ} [hn : ∀ μ, NeZero (n μ)]

instance : Fintype (Blk n) := inferInstanceAs (Fintype (∀ μ, ZMod (2 * n μ)))
instance : Fintype (Bnd n) := Fintype.ofInjective (fun b : Bnd n => (b.B, b.μ)) (by
  rintro ⟨B, μ⟩ ⟨B', μ'⟩ h; cases h; rfl)
/-- Any enumeration of the blocks; it only fixes the order of the modes in the Fock space. -/
instance : LinearOrder (Blk n) := LinearOrder.lift' (Fintype.equivFin (Blk n)) (Fintype.equivFin (Blk n)).injective
instance : LinearOrder (Bnd n) := LinearOrder.lift' (Fintype.equivFin (Bnd n)) (Fintype.equivFin (Bnd n)).injective

/-- `B` with the coordinate `μ` replaced by `x`. -/
def upd (B : Blk n) (μ : Fin d) (x : ZMod (2 * n μ)) : Blk n := Function.update (β := fun μ => ZMod (2 * n μ)) B μ x

omit hn in
@[simp] theorem upd_same (B : Blk n) (μ : Fin d) (x : ZMod (2 * n μ)) : upd B μ x μ = x := Function.update_self _ _ _
omit hn in
theorem upd_ne (B : Blk n) {μ ν : Fin d} (h : ν ≠ μ) (x : ZMod (2 * n μ)) : upd B μ x ν = B ν :=
  Function.update_of_ne h _ _
omit hn in
@[simp] theorem upd_upd (B : Blk n) (μ : Fin d) (x y : ZMod (2 * n μ)) : upd (upd B μ x) μ y = upd B μ y :=
  Function.update_idem _ _ _
omit hn in
@[simp] theorem upd_self (B : Blk n) (μ : Fin d) : upd B μ (B μ) = B := Function.update_eq_self _ _
omit hn in
theorem upd_comm (B : Blk n) {μ ν : Fin d} (h : ν ≠ μ) (x : ZMod (2 * n μ)) (y : ZMod (2 * n ν)) :
    upd (upd B μ x) ν y = upd (upd B ν y) μ x := Function.update_comm h.symm _ _ _

/-- `B + e_μ`. -/
def shift (B : Blk n) (μ : Fin d) : Blk n := upd B μ (B μ + 1)

/-- `∏_{κ ∈ T} (-1)^{B_κ}`. -/
def prT (T : Finset (Fin d)) (B : Blk n) : ℝ := ∏ κ ∈ T, σ (B κ)

theorem prT_sq (T : Finset (Fin d)) (B : Blk n) : prT T B * prT T B = 1 := by
  unfold prT; rw [← prod_mul_distrib]; exact prod_eq_one fun κ _ => σ_sq _

theorem prT_upd (T : Finset (Fin d)) (B : Blk n) (μ : Fin d) (x : ZMod (2 * n μ)) :
    prT T (upd B μ x) = (if μ ∈ T then σ x * σ (B μ) else 1) * prT T B := by
  unfold prT
  split_ifs with h
  · rw [← mul_prod_erase T _ h, ← mul_prod_erase T (fun κ => σ (B κ)) h, upd_same]
    have e : ∏ κ ∈ T.erase μ, σ (upd B μ x κ) = ∏ κ ∈ T.erase μ, σ (B κ) :=
      prod_congr rfl fun κ hκ => by rw [upd_ne B (ne_of_mem_erase hκ)]
    rw [e]
    linear_combination (- (σ x * ∏ κ ∈ T.erase μ, σ (B κ))) * σ_sq (B μ)
  · rw [one_mul]
    exact prod_congr rfl fun κ hκ => by rw [upd_ne B (fun h' => h (by rw [← h']; exact hκ))]

/-- The parity of a block, `ε_B = (-1)^{|B|}`. -/
def evT (B : Blk n) : Bool := decide (Even (∑ ν, (B ν).val))

omit hn in
theorem eps_evT (B : Blk n) : (if evT B then (1 : ℝ) else -1) = prT univ B := by
  unfold evT prT σ
  rw [prod_pow_eq_pow_sum]
  by_cases h : Even (∑ ν, (B ν).val)
  · simp [h, h.neg_one_pow]
  · have h' := Nat.not_even_iff_odd.1 h
    simp [h, h'.neg_one_pow]

omit hn in
theorem evT_of (B : Blk n) (h : prT univ B = 1) : evT B = true := by
  have h1 := eps_evT B; rw [h] at h1
  by_contra h2; rw [ite_eq_right h2] at h1; norm_num at h1
omit hn in
theorem evT_of' (B : Blk n) (h : prT univ B = -1) : evT B = false := by
  have h1 := eps_evT B; rw [h] at h1
  by_contra h2
  have h3 : evT B = true := by simpa using h2
  rw [ite_eq_left h3] at h1; norm_num at h1

theorem evT_flip (B B' : Blk n) (h : prT univ B' = - prT univ B) : evT B' = !evT B := by
  cases hB : evT B
  · have h1 := eps_evT B; rw [hB] at h1
    exact evT_of _ (by rw [h, ← h1]; simp)
  · have h1 := eps_evT B; rw [hB] at h1
    exact evT_of' _ (by rw [h, ← h1]; simp)

theorem prT_shift (T : Finset (Fin d)) (B : Blk n) (μ : Fin d) :
    prT T (shift B μ) = (if μ ∈ T then -1 else 1) * prT T B := by
  unfold shift; rw [prT_upd]
  congr 1
  split_ifs
  · rw [σ_add, σ_one]; linear_combination (-1 : ℝ) * σ_sq (B μ)
  · rfl

theorem evT_shift (B : Blk n) (μ : Fin d) : evT (shift B μ) = !evT B :=
  evT_flip _ _ (by rw [prT_shift]; simp)

/-- The even end of the bond `(B, μ)`. -/
def pT (b : Bnd n) : Blk n := if evT b.1 then b.1 else shift b.1 b.2
/-- The odd end of the bond `(B, μ)`. -/
def qT (b : Bnd n) : Blk n := if evT b.1 then shift b.1 b.2 else b.1

/-- The signs (2.4): `s_b = (-1)^{B_1+...+B_{μ-1}}`, times `(-1)^{L_μ/2 - 1}` on the bonds that close the torus. -/
def sT (b : Bnd n) : ℝ := prT (univ.filter (· < b.2)) b.1 * cl (b.1 b.2)

/-- **The system of Section 4.1 on the torus.** -/
def torus (n : Fin d → ℕ) [∀ μ, NeZero (n μ)] {A K : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (a : K → A)
    (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k) (G : K → Bil A) : Sys (Blk n) (Bnd n) A K where
  ev := evT
  p := pT
  q := qT
  hp b := by
    unfold pT; split_ifs with h
    · exact h
    · rw [evT_shift]; simpa using h
  hq b := by
    unfold qT; split_ifs with h
    · rw [evT_shift, h]; rfl
    · simpa using h
  s := sT
  e := e
  e_sq := e_sq
  a := a
  ty := ty
  g := g
  g_nonneg := g_nonneg
  G := G

/-! ## The pairs of planes -/

/-- Distance to the first layer of the left half: `B_μ = j + 1 + y`. -/
def yT (μ : Fin d) (j : ZMod (2 * n μ)) (B : Blk n) : ZMod (2 * n μ) := B μ - (j + 1)

/-- The reflection of blocks: `B_μ ↦ 2 j + 1 - B_μ`. -/
def rT (μ : Fin d) (j : ZMod (2 * n μ)) (B : Blk n) : Blk n := upd B μ (2 * j + 1 - B μ)

/-- The left half: `B_μ = j + 1, ..., j + n_μ`. -/
def leftT (μ : Fin d) (j : ZMod (2 * n μ)) (B : Blk n) : Bool := decide ((yT μ j B).val < n μ)

/-- The reflection of bonds. -/
def θT (μ : Fin d) (j : ZMod (2 * n μ)) (b : Bnd n) : Bnd n :=
  if b.2 = μ then ⟨rT μ j (shift b.1 μ), b.2⟩ else ⟨rT μ j b.1, b.2⟩

/-- The side of a bond. -/
def sideT (μ : Fin d) (j : ZMod (2 * n μ)) (b : Bnd n) : SignType :=
  if b.2 = μ then
    (if (yT μ j b.1).val = n μ - 1 ∨ (yT μ j b.1).val = 2 * n μ - 1 then 0
      else if (yT μ j b.1).val < n μ then -1 else 1)
  else if (yT μ j b.1).val < n μ then -1 else 1

/-- The gauge of Lemma 4.3 on the mirror blocks (it is `1` on the left half). -/
def ηT (μ : Fin d) (j : ZMod (2 * n μ)) (B : Blk n) : ℝ :=
  prT univ B * prT (univ.filter (· < μ)) B * Fg j (yT μ j B).val

section Planes
variable (μ : Fin d) (j : ZMod (2 * n μ))

omit hn in
theorem rT_rT (B : Blk n) : rT μ j (rT μ j B) = B := by
  unfold rT; rw [upd_same, upd_upd]
  have : 2 * j + 1 - (2 * j + 1 - B μ) = B μ := by ring
  rw [this, upd_self]

omit hn in
theorem yT_rT (B : Blk n) : yT μ j (rT μ j B) = - yT μ j B - 1 := by
  unfold yT rT; rw [upd_same]; ring

omit hn in
theorem yT_shift (B : Blk n) : yT μ j (shift B μ) = yT μ j B + 1 := by
  unfold yT shift; rw [upd_same]; ring

omit hn in
theorem yT_shift_ne (B : Blk n) {ν : Fin d} (h : ν ≠ μ) : yT μ j (shift B ν) = yT μ j B := by
  unfold yT shift; rw [upd_ne _ h.symm]

theorem prT_rT (T : Finset (Fin d)) (B : Blk n) : prT T (rT μ j B) = (if μ ∈ T then -1 else 1) * prT T B := by
  unfold rT; rw [prT_upd]
  congr 1
  split_ifs
  · have e : (2 * j + 1 - B μ : ZMod (2 * n μ)) = (j + j) + 1 + (- B μ) := by ring
    rw [e, σ_add, σ_add, σ_add, σ_neg, σ_one]
    linear_combination (- (σ (B μ) * σ (B μ))) * σ_sq j - σ_sq (B μ)
  · rfl

omit hn in
theorem rT_shift_ne (B : Blk n) {ν : Fin d} (h : ν ≠ μ) : rT μ j (shift B ν) = shift (rT μ j B) ν := by
  unfold rT shift
  rw [upd_ne _ h.symm, upd_ne _ h, upd_comm B h.symm]

omit hn in
/-- `r(B + e_μ) + e_μ = r B`. -/
theorem shift_rT_shift (B : Blk n) : shift (rT μ j (shift B μ)) μ = rT μ j B := by
  unfold shift rT
  simp only [upd_same, upd_upd]
  congr 1; ring

theorem evT_rT (B : Blk n) : evT (rT μ j B) = !evT B := evT_flip _ _ (by rw [prT_rT]; simp)

theorem leftT_rT (B : Blk n) : leftT μ j (rT μ j B) = !leftT μ j B := by
  unfold leftT
  rw [yT_rT, val_reflect]
  have h1 := ZMod.val_lt (yT μ j B)
  by_cases h : (yT μ j B).val < n μ
  · have : ¬ 2 * n μ - 1 - (yT μ j B).val < n μ := by omega
    simp [h, this]
  · have : 2 * n μ - 1 - (yT μ j B).val < n μ := by omega
    simp [h, this]

/-- The crossing condition: `B + e_μ = r B`. -/
theorem shift_eq_rT (B : Blk n) (h : (yT μ j B).val = n μ - 1 ∨ (yT μ j B).val = 2 * n μ - 1) :
    shift B μ = rT μ j B := by
  have hz : (2 : ZMod (2 * n μ)) * (n μ : ZMod (2 * n μ)) = 0 := by
    have := ZMod.natCast_self (2 * n μ); push_cast at this; exact this
  have h0 := NeZero.ne (n μ)
  have h1 : 2 * yT μ j B = -2 := by
    have h2 : ((yT μ j B).val : ZMod (2 * n μ)) = yT μ j B := ZMod.natCast_zmod_val _
    rcases h with h | h
    · rw [← h2, h, Nat.cast_sub (by omega), mul_sub, hz]; push_cast; ring
    · rw [← h2, h, Nat.cast_sub (by omega)]; push_cast; rw [hz]; ring
  unfold shift rT
  congr 1
  unfold yT at h1
  linear_combination h1

/-- The reflection of the bonds.  Orientation even minus odd is reversed: `s = -1`. -/
def RT : Reflection (Bnd n) where
  side := sideT μ j
  θ := θT μ j
  s _ := -1
  invol b := by
    obtain ⟨B, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      simp only [θT, ite_true]
      rw [shift_rT_shift, rT_rT]
    · simp only [θT, h, ite_false]
      rw [rT_rT]
  side_θ b := by
    obtain ⟨B, ν⟩ := b
    have h1 := ZMod.val_lt (yT μ j B)
    have h0 := NeZero.ne (n μ)
    by_cases h : ν = μ
    · subst h
      simp only [θT, sideT, ite_true]
      rw [yT_rT, yT_shift]
      have e : - (yT ν j B + 1) - 1 = - yT ν j B - 2 := by ring
      rw [e]
      by_cases h2 : (yT ν j B).val = 2 * n ν - 1
      · have h3 := (eq_neg_one_iff _).1 h2
        have h4 : - yT ν j B - 2 = yT ν j B := by rw [h3]; ring
        rw [h4]; simp [h2]
      · rw [val_reflect2 _ h2]
        by_cases h3 : (yT ν j B).val = n ν - 1
        · have : 2 * n ν - 2 - (yT ν j B).val = n ν - 1 := by omega
          rw [ite_eq_left (Or.inl this), ite_eq_left (Or.inl h3)]; decide
        · by_cases h4 : (yT ν j B).val < n ν
          · have g1 : ¬ (2 * n ν - 2 - (yT ν j B).val = n ν - 1 ∨ 2 * n ν - 2 - (yT ν j B).val = 2 * n ν - 1) := by
              omega
            have g2 : ¬ 2 * n ν - 2 - (yT ν j B).val < n ν := by omega
            rw [ite_eq_right g1, ite_eq_right g2, ite_eq_right (by omega), ite_eq_left h4]; decide
          · have g1 : ¬ (2 * n ν - 2 - (yT ν j B).val = n ν - 1 ∨ 2 * n ν - 2 - (yT ν j B).val = 2 * n ν - 1) := by
              omega
            have g2 : 2 * n ν - 2 - (yT ν j B).val < n ν := by omega
            rw [ite_eq_right g1, ite_eq_left g2, ite_eq_right (by omega), ite_eq_right h4]
    · simp only [θT, sideT, h, ite_false]
      rw [yT_rT, val_reflect]
      by_cases h4 : (yT μ j B).val < n μ
      · rw [ite_eq_right (by omega), ite_eq_left h4]; decide
      · rw [ite_eq_left (by omega), ite_eq_right h4]
  s_sq _ := by norm_num
  s_θ _ := rfl

/-- A left bond has both ends in the left half. -/
theorem side_left_T (b : Bnd n) (hb : sideT μ j b = -1) : leftT μ j b.1 = true ∧ leftT μ j (shift b.1 b.2) = true := by
  obtain ⟨B, ν⟩ := b
  have h1 := ZMod.val_lt (yT μ j B)
  have h0 := NeZero.ne (n μ)
  by_cases h : ν = μ
  · subst h
    simp only [sideT, ite_true] at hb
    by_cases h2 : (yT ν j B).val = n ν - 1 ∨ (yT ν j B).val = 2 * n ν - 1
    · rw [ite_eq_left h2] at hb; exact absurd hb (by decide)
    · rw [ite_eq_right h2] at hb
      by_cases h3 : (yT ν j B).val < n ν
      · simp only [leftT, yT_shift, decide_eq_true_eq]
        rw [val_succ _ (by omega)]; omega
      · rw [ite_eq_right h3] at hb; exact absurd hb (by decide)
  · simp only [sideT, h, ite_false] at hb
    by_cases h3 : (yT μ j B).val < n μ
    · simp only [leftT, yT_shift_ne μ j B h, decide_eq_true_eq]; exact ⟨h3, h3⟩
    · rw [ite_eq_right h3] at hb; exact absurd hb (by decide)

theorem side_zero_T (b : Bnd n) (hb : sideT μ j b = 0) :
    b.2 = μ ∧ ((yT μ j b.1).val = n μ - 1 ∨ (yT μ j b.1).val = 2 * n μ - 1) := by
  obtain ⟨B, ν⟩ := b
  by_cases h : ν = μ
  · refine ⟨h, ?_⟩
    simp only [sideT, h, ite_true] at hb
    by_contra h2
    rw [ite_eq_right h2] at hb
    split_ifs at hb <;> exact absurd hb (by decide)
  · simp only [sideT, h, ite_false] at hb
    split_ifs at hb <;> exact absurd hb (by decide)

theorem ηT_sq (B : Blk n) : ηT μ j B * ηT μ j B = 1 := by
  unfold ηT
  have h1 := prT_sq univ B
  have h2 := prT_sq (univ.filter (· < μ)) B
  have h3 := Fg_sq j (yT μ j B).val
  linear_combination (prT (univ.filter (· < μ)) B * prT (univ.filter (· < μ)) B *
    (Fg j (yT μ j B).val * Fg j (yT μ j B).val)) * h1
    + (Fg j (yT μ j B).val * Fg j (yT μ j B).val) * h2 + h3

/-- Lemma 4.3 on the uncrossed bonds. -/
theorem gauge_left_T (b : Bnd n) (hb : sideT μ j b = -1) :
    sT (θT μ j b) * (ηT μ j b.1 * ηT μ j (shift b.1 b.2)) = sT b := by
  obtain ⟨B, ν⟩ := b
  have h1 := ZMod.val_lt (yT μ j B)
  have h0 := NeZero.ne (n μ)
  have q1 := prT_sq univ B
  have q2 := prT_sq (univ.filter (· < μ)) B
  have q3 := Fg_sq j (yT μ j B).val
  by_cases h : ν = μ
  · subst h
    have hy : (yT ν j B).val < n ν ∧ (yT ν j B).val ≠ n ν - 1 := by
      simp only [sideT, ite_true] at hb
      by_cases h2 : (yT ν j B).val = n ν - 1 ∨ (yT ν j B).val = 2 * n ν - 1
      · rw [ite_eq_left h2] at hb; exact absurd hb (by decide)
      · rw [ite_eq_right h2] at hb
        by_cases h3 : (yT ν j B).val < n ν
        · exact ⟨h3, fun h => h2 (Or.inl h)⟩
        · rw [ite_eq_right h3] at hb; exact absurd hb (by decide)
    have F := Fg_succ j (yT ν j B).val
    rw [ZMod.natCast_zmod_val] at F
    have x1 : j + 1 + yT ν j B = B ν := by unfold yT; ring
    have x2 : j - 1 - yT ν j B = 2 * j - B ν := by unfold yT; ring
    rw [x1, x2] at F
    have x3 : rT ν j (shift B ν) ν = 2 * j - B ν := by unfold rT shift; rw [upd_same, upd_same]; ring
    have hnot : ν ∉ univ.filter (· < ν) := by simp
    have t : θT ν j ⟨B, ν⟩ = ⟨rT ν j (shift B ν), ν⟩ := by simp [θT]
    rw [t]
    simp only [sT, ηT]
    rw [x3, prT_rT, prT_shift, prT_shift, yT_shift, val_succ _ (by omega), ite_eq_right hnot,
      ite_eq_left (mem_univ ν)]
    have c1 := cl_sq (2 * j - B ν)
    generalize Fg j (yT ν j B).val = f1 at *
    generalize Fg j ((yT ν j B).val + 1) = f2 at *
    generalize prT univ B = X at *
    generalize prT (univ.filter (· < ν)) B = Y at *
    generalize cl (B ν) = c at *
    generalize cl (2 * j - B ν) = c' at *
    have : f1 * f2 = - (c * c') := F
    calc _ = - (c' * Y * (Y * Y) * (X * X) * (f1 * f2)) := by ring
      _ = Y * c * (c' * c') := by rw [q1, q2, this]; ring
      _ = Y * c := by rw [c1, mul_one]
  · have x3 : rT μ j B ν = B ν := by unfold rT; exact upd_ne _ h _
    have t : θT μ j ⟨B, ν⟩ = ⟨rT μ j B, ν⟩ := by simp [θT, h]
    rw [t]
    simp only [sT, ηT]
    rw [x3, prT_rT, prT_shift, prT_shift, yT_shift_ne μ j B h, ite_eq_left (mem_univ ν)]
    have e : (if μ ∈ univ.filter (· < ν) then (-1 : ℝ) else 1) * (if ν ∈ univ.filter (· < μ) then (-1 : ℝ) else 1) = -1 := by
      simp only [mem_filter, mem_univ, true_and]
      rcases lt_or_gt_of_ne h with h2 | h2
      · simp [h2, h2.not_gt]
      · simp [h2, h2.not_gt]
    generalize (if μ ∈ univ.filter (· < ν) then (-1 : ℝ) else 1) = i1 at *
    generalize (if ν ∈ univ.filter (· < μ) then (-1 : ℝ) else 1) = i2 at *
    generalize Fg j (yT μ j B).val = f1 at *
    generalize prT univ B = X at *
    generalize prT (univ.filter (· < μ)) B = Y at *
    calc _ = - (prT (univ.filter (· < ν)) B * cl (B ν) * (i1 * i2) * (X * X) * (Y * Y) * (f1 * f1)) := by ring
      _ = _ := by rw [q1, q2, q3, e]; ring

/-- Lemma 4.3 on the crossing bonds: `s_b η(B) = ε_B`, `B` the left end. -/
theorem gauge_cross_T (b : Bnd n) (hb : sideT μ j b = 0) (C : Blk n) (hC : C = b.1 ∨ C = shift b.1 b.2)
    (hl : leftT μ j C = true) : sT b * ηT μ j C = prT univ C := by
  obtain ⟨hν, hy⟩ := side_zero_T μ j b hb
  obtain ⟨B, ν⟩ := b
  simp only at hν hy hC
  subst hν
  have h0 := NeZero.ne (n ν)
  have hnot : ν ∉ univ.filter (· < ν) := by simp
  have q2 := prT_sq (univ.filter (· < ν)) B
  have hl' : (yT ν j C).val < n ν := by simpa [leftT] using hl
  rcases hy with hy | hy
  · rcases hC with rfl | rfl
    · have x1 : C ν = j + (n ν : ZMod (2 * n ν)) := by
        have h2 : ((yT ν j C).val : ZMod (2 * n ν)) = yT ν j C := ZMod.natCast_zmod_val _
        rw [hy, Nat.cast_sub (by omega)] at h2
        unfold yT at h2; push_cast at h2
        linear_combination - h2
      simp only [sT, ηT]
      rw [hy, Fg_last, x1]
      have c1 := cl_sq (j + (n ν : ZMod (2 * n ν)))
      linear_combination (prT univ C * (cl (j + (n ν : ZMod (2 * n ν))) * cl (j + (n ν : ZMod (2 * n ν))))) * q2
        + prT univ C * c1
    · exfalso
      rw [yT_shift, val_succ _ (by omega)] at hl'; omega
  · have hm1 := (eq_neg_one_iff _).1 hy
    rcases hC with rfl | rfl
    · exfalso; omega
    · have x1 : B ν = j := by unfold yT at hm1; linear_combination hm1
      simp only [sT, ηT]
      rw [yT_shift, hm1, neg_add_cancel, ZMod.val_zero, Fg_zero, x1, prT_shift (univ.filter (· < ν)), ite_eq_right hnot]
      have c1 := cl_sq j
      linear_combination (prT univ (shift B ν) * (cl j * cl j)) * q2 + prT univ (shift B ν) * c1

end Planes

/-- **The pairs of planes of the torus** satisfy all requirements of `Mir`. -/
def mirT {A K : Type} (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (a : K → A)
    (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k) (G : K → Bil A) (μ : Fin d) (j : ZMod (2 * n μ)) :
    Mir (torus n e e_sq a ty g g_nonneg G) where
  left := leftT μ j
  r := rT μ j
  rr := rT_rT μ j
  left_r := leftT_rT μ j
  ev_r := evT_rT μ j
  R := RT μ j
  s_neg _ := rfl
  side_left b hb := by
    obtain ⟨h1, h2⟩ := side_left_T μ j b hb
    show leftT μ j (pT b) = true ∧ leftT μ j (qT b) = true
    unfold pT qT; split_ifs
    · exact ⟨h1, h2⟩
    · exact ⟨h2, h1⟩
  side_zero b hb := by
    obtain ⟨hν, hy⟩ := side_zero_T μ j b hb
    have h1 : shift b.1 b.2 = rT μ j b.1 := by rw [hν]; exact shift_eq_rT μ j b.1 hy
    show qT b = rT μ j (pT b)
    unfold pT qT; split_ifs
    · exact h1
    · rw [h1, rT_rT]
  θp b hb := by
    show pT (θT μ j b) = rT μ j (qT b)
    obtain ⟨B, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      simp only [θT, pT, qT, ite_true]
      rw [evT_rT, evT_shift, Bool.not_not]
      split_ifs
      · rfl
      · exact shift_rT_shift ν j B
    · simp only [θT, pT, qT, h, ite_false]
      rw [evT_rT]
      cases evT B
      · simp
      · simp [rT_shift_ne μ j B h]
  θq b hb := by
    show qT (θT μ j b) = rT μ j (pT b)
    obtain ⟨B, ν⟩ := b
    by_cases h : ν = μ
    · subst h
      simp only [θT, pT, qT, ite_true]
      rw [evT_rT, evT_shift, Bool.not_not]
      split_ifs
      · exact shift_rT_shift ν j B
      · rfl
    · simp only [θT, pT, qT, h, ite_false]
      rw [evT_rT]
      cases evT B
      · simp [rT_shift_ne μ j B h]
      · simp
  η := ηT μ j
  η_sq := ηT_sq μ j
  gauge_left b hb := by
    show sT (θT μ j b) * (ηT μ j (pT b) * ηT μ j (qT b)) = sT b
    rw [← gauge_left_T μ j b hb]
    unfold pT qT; split_ifs
    · rfl
    · rw [mul_comm (ηT μ j (shift b.1 b.2))]
  gauge_p b hb hl := by
    show sT b * ηT μ j (pT b) = 1
    have h1 : pT b = b.1 ∨ pT b = shift b.1 b.2 := by
      unfold pT; split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    rw [gauge_cross_T μ j b hb _ h1 hl, ← eps_evT]
    have h2 : evT (pT b) = true := (torus n e e_sq a ty g g_nonneg G).hp b
    rw [h2]; rfl
  gauge_q b hb hl := by
    show sT b * ηT μ j (qT b) = -1
    have h1 : qT b = b.1 ∨ qT b = shift b.1 b.2 := by
      unfold qT; split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    rw [gauge_cross_T μ j b hb _ h1 hl, ← eps_evT]
    have h2 : evT (qT b) = false := (torus n e e_sq a ty g g_nonneg G).hq b
    rw [h2]; rfl

/-- `𝒯[K_h²]`, `K_h = ∑_b h_b (X_B - X_{B'})`, for bonds `b = (B, μ)`, `B' = B + e_μ`, in this orientation. -/
def TKh {A K : Type} [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K] (S : Sys (Blk n) (Bnd n) A K)
    (w : K → K → ℝ) (h : Bnd n → ℝ) : ℝ :=
  ∑ b : Bnd n, ∑ b' : Bnd n, h b * h b' * (S.XX w b.1 b'.1 - S.XX w b.1 (shift b'.1 b'.2)
    - S.XX w (shift b.1 b.2) b'.1 + S.XX w (shift b.1 b.2) (shift b'.1 b'.2))

/-- **Gaussian domination in discrete time** (Theorem 4.1 of the paper with `P_* = 1`).  Torus with sides `2 n_μ ≥ 2`, `d ≥ 1`; any finite set of modes `A` with signs
`e_a`; any finite number of time steps with modes, types, weights `g_k ≥ 0` and even operators `G_k`; any real antisymmetric
`w`; any real `h` on the bonds: `Z ≥ 0` and `𝒯[K_h²] ≤ (1/2) |w|² (∑ h_b²) Z`. -/
theorem theorem_F [NeZero d] {A K : Type} [Fintype A] [LinearOrder A] [Fintype K] [LinearOrder K]
    (e : A → ℝ) (e_sq : ∀ a, e a * e a = 1) (a : K → A) (ty : K → Bool) (g : K → ℝ) (g_nonneg : ∀ k, 0 ≤ g k)
    (G : K → Bil A) (w : K → K → ℝ) (hw : ∀ k l, w k l = - w l k) (h : Bnd n → ℝ) :
    0 ≤ (torus n e e_sq a ty g g_nonneg G).Z ∧
      TKh (torus n e e_sq a ty g g_nonneg G) w h
        ≤ (1 / 2 : ℝ) * (torus n e e_sq a ty g g_nonneg G).wn w * (∑ b, h b ^ 2) * (torus n e e_sq a ty g g_nonneg G).Z := by
  set S := torus n e e_sq a ty g g_nonneg G
  haveI : Nonempty (Σ μ : Fin d, ZMod (2 * n μ)) := ⟨⟨0, 0⟩⟩
  have hcov : ∀ b : Bnd n, ∃ p : Σ μ : Fin d, ZMod (2 * n μ),
      (mirT (n := n) e e_sq a ty g g_nonneg G p.1 p.2).R.side b = 0 := by
    rintro ⟨B, ν⟩
    refine ⟨⟨ν, B ν⟩, ?_⟩
    show sideT ν (B ν) ⟨B, ν⟩ = 0
    have h1 : yT ν (B ν) B = -1 := by unfold yT; ring
    have h2 : (yT ν (B ν) B).val = 2 * n ν - 1 := (eq_neg_one_iff _).2 h1
    simp only [sideT, ite_true, h2, or_true]
  -- orientation: `X_B - X_{B'}` is `ε_B` times `X_even - X_odd`
  let o : Bnd n → ℝ := fun b => if evT b.1 then 1 else -1
  have ho : ∀ b, o b * o b = 1 := fun b => by simp only [o]; split_ifs <;> norm_num
  have main := finite_gaussian_domination S (fun p : Σ μ : Fin d, ZMod (2 * n μ) =>
    mirT (n := n) e e_sq a ty g g_nonneg G p.1 p.2) hcov w hw (fun b => o b * h b)
  refine ⟨main.1, ?_⟩
  have e1 : ∑ b, (o b * h b) ^ 2 = ∑ b, h b ^ 2 := sum_congr rfl fun b _ => by
    rw [mul_pow, sq (o b), ho, one_mul]
  have e2 : TKh S w h = ∑ b, ∑ b', o b * h b * (o b' * h b') * S.KK w b b' := by
    unfold TKh
    refine sum_congr rfl fun b _ => sum_congr rfl fun b' _ => ?_
    have hend : ∀ (F : Blk n → ℝ) (b : Bnd n), F (S.p b) - F (S.q b) = o b * (F b.1 - F (shift b.1 b.2)) := by
      intro F b
      show F (pT b) - F (qT b) = _
      simp only [pT, qT, o]; split_ifs <;> ring
    have k1 : S.KK w b b' = (S.XX w (S.p b) (S.p b') - S.XX w (S.q b) (S.p b'))
        - (S.XX w (S.p b) (S.q b') - S.XX w (S.q b) (S.q b')) := by unfold Sys.KK; ring
    rw [k1, hend (fun C => S.XX w C (S.p b')) b, hend (fun C => S.XX w C (S.q b')) b]
    have k2 := hend (S.XX w b.1) b'
    have k3 := hend (S.XX w (shift b.1 b.2)) b'
    have h1 := ho b
    have h2 := ho b'
    linear_combination (- (o b * o b * h b * o b' * h b')) * k2 + (o b * o b * h b * o b' * h b') * k3
      - (h b * h b' * (o b' * o b') * (S.XX w b.1 b'.1 - S.XX w b.1 (shift b'.1 b'.2)
        - S.XX w (shift b.1 b.2) b'.1 + S.XX w (shift b.1 b.2) (shift b'.1 b'.2))) * h1
      - (h b * h b' * (S.XX w b.1 b'.1 - S.XX w b.1 (shift b'.1 b'.2)
        - S.XX w (shift b.1 b.2) b'.1 + S.XX w (shift b.1 b.2) (shift b'.1 b'.2))) * h2
  rw [e2, ← e1]; exact main.2

end GD
