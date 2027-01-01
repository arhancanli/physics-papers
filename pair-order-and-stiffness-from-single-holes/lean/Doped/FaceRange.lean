import Doped.Symmetry

/-!
# `G_p` is the projection onto "four good corners, one electron on each of the four bonds"

`faceOne_range`: `faceOne c v i j x = x` if and only if `good` fixes `x` at the four corners and the number of electrons on each of the four bonds is one.
So `faceOne` is the product of the projections `R_l` and `P_v` of the paper, and `faceTurn` is zero outside its range (`faceTurn_range`).
-/

open Finset
open scoped ComplexConjugate InnerProductSpace symmDiff
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

/-- `1` if the slot is occupied. -/
def oc (A : Finset Slot) (s : Slot) : ℂ := if s ∈ A then 1 else 0

section
variable (he : Electrons c vac)
include he

theorem good_swap (v : Site L) {A : Finset Slot} (hA : A ∈ evens) : good c v * swap c v A A = swap c v A A := by
  rw [swap_eq he, ← mul_assoc, good_eq he, (siteFrame he v).mv_mul subset_rfl id hA, if_pos hA, id, X_vacant he]

theorem num_swap (v : Site L) {A : Finset Slot} (hA : A ∈ evens) (s : Slot) : num c (v, s) * swap c v A A = oc A s • swap c v A A := by
  rw [swap_eq he, ← mul_assoc, num_X he v hA, oc]; split_ifs <;> simp

/-- An operator on the site `w` passes the factors at other sites. -/
theorem slide {Z : H →L[ℂ] H} {w : Site L} (hZ : On c (at' w) Z) {u : Site L} (h : w ≠ u) (A B : Finset Slot) : Z * swap c u A B = swap c u A B * Z :=
  (hZ.comm (on_swap he u A B) (at_disj h)).eq

/-- The product of the four local projections. -/
noncomputable def quad (c : Orb L × Bool → H →L[ℂ] H) (v w x y : Site L) (A B C D : Finset Slot) : H →L[ℂ] H :=
  swap c v A A * swap c w B B * swap c x C C * swap c y D D

section
variable {v w x y : Site L} (h1 : v ≠ w) (h2 : v ≠ x) (h3 : w ≠ x) (h4 : v ≠ y) (h5 : w ≠ y) (h6 : x ≠ y) {A B C D : Finset Slot}
  (hA : A ∈ evens) (hB : B ∈ evens) (hC : C ∈ evens) (hD : D ∈ evens)
include h1 h2 h3 h4 h5 h6 hA hB hC hD

theorem good_four : good c v * quad c v w x y A B C D = quad c v w x y A B C D ∧ good c w * quad c v w x y A B C D = quad c v w x y A B C D ∧
    good c x * quad c v w x y A B C D = quad c v w x y A B C D ∧ good c y * quad c v w x y A B C D = quad c v w x y A B C D := by
  have g := fun u => on_good he (c := c) u
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [quad]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, good_swap he v hA]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, slide he (g w) h1.symm, mul_assoc (swap c v A A), good_swap he w hB]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, slide he (g x) h2.symm, mul_assoc (swap c v A A), slide he (g x) h3.symm, ← mul_assoc,
      mul_assoc (swap c v A A * swap c w B B), good_swap he x hC]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, slide he (g y) h4.symm, mul_assoc (swap c v A A), slide he (g y) h5.symm, ← mul_assoc,
      mul_assoc (swap c v A A * swap c w B B), slide he (g y) h6.symm, ← mul_assoc, mul_assoc _ (good c y), good_swap he y hD]

theorem num_four (s : Slot) : num c (v, s) * quad c v w x y A B C D = oc A s • quad c v w x y A B C D ∧ num c (w, s) * quad c v w x y A B C D = oc B s • quad c v w x y A B C D ∧
    num c (x, s) * quad c v w x y A B C D = oc C s • quad c v w x y A B C D ∧ num c (y, s) * quad c v w x y A B C D = oc D s • quad c v w x y A B C D := by
  have g := fun u => on_num he (c := c) (T := at' u) (a := (u, s)) rfl
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [quad]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, num_swap he v hA]; simp only [smul_mul_assoc]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, slide he (g w) h1.symm, mul_assoc (swap c v A A), num_swap he w hB]; simp only [smul_mul_assoc, mul_smul_comm]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, slide he (g x) h2.symm, mul_assoc (swap c v A A), slide he (g x) h3.symm, ← mul_assoc,
      mul_assoc (swap c v A A * swap c w B B), num_swap he x hC]; simp only [smul_mul_assoc, mul_smul_comm]
  · rw [← mul_assoc, ← mul_assoc, ← mul_assoc, slide he (g y) h4.symm, mul_assoc (swap c v A A), slide he (g y) h5.symm, ← mul_assoc,
      mul_assoc (swap c v A A * swap c w B B), slide he (g y) h6.symm, ← mul_assoc, mul_assoc _ (num c (y, s)), num_swap he y hD]; simp only [mul_smul_comm]

omit h1 h2 h3 h4 h5 h6 in
theorem comm_four (a : Orb L) : Commute (num c a) (quad c v w x y A B C D) := by
  have k : ∀ (u : Site L) {E : Finset Slot}, E ∈ evens → Commute (num c a) (swap c u E E) := fun u E hE => by
    by_cases h : a.1 = u
    · have e : a = (u, a.2) := Prod.ext h rfl
      have g1 := num_swap he u hE a.2
      have g2 := congrArg star g1
      have g3 : star (swap c u E E) = swap c u E E := by rw [swap_eq he, star_mul, star_star]
      have g4 : star (oc E a.2) = oc E a.2 := by rw [oc]; split_ifs <;> simp
      rw [star_mul, star_num, star_smul, g3, g4, ← g1, ← e] at g2
      exact g2.symm
    · exact (on_num he (T := at' a.1) rfl).comm (on_swap he u E E) (at_disj h)
  exact (((k v hA).mul_right (k w hB)).mul_right (k x hC)).mul_right (k y hD)
end

omit he in
theorem oc_ne {A B : Finset Slot} {s t : Slot} (h : ¬ (s ∈ A ↔ t ∉ B)) : oc A s + oc B t ≠ 1 := by
  rw [oc, oc]; by_cases p : s ∈ A <;> by_cases q : t ∈ B <;> simp_all
omit he in
theorem oc_one {A B : Finset Slot} {s t : Slot} (h : s ∈ A ↔ t ∉ B) : oc A s + oc B t = 1 := by
  rw [oc, oc]; by_cases p : s ∈ A <;> by_cases q : t ∈ B <;> simp_all

/-- **The range of `G_p`**: four good corners, and one electron on each of the four bonds. -/
theorem faceOne_range (hL : 3 ≤ L) (v : Site L) {i j : Fin 3} (hij : i ≠ j) (x : H) : faceOne c v i j x = x ↔
    (good c v x = x ∧ good c (v + step i) x = x ∧ good c (v + step i + step j) x = x ∧ good c (v + step j) x = x) ∧
      bond c v i x = x ∧ bond c (v + step i) j x = x ∧ bond c (v + step j) i x = x ∧ bond c v j x = x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := corners hL hij v
  have e0 : v + step j + step i = v + step i + step j := add_right_comm _ _ _
  have ex : faceOne c v i j x = ∑ A ∈ evens, ∑ B ∈ evens, ∑ C ∈ evens, ∑ D ∈ evens,
      if Closed i j A B C D then quad c v (v + step i) (v + step i + step j) (v + step j) A B C D x else 0 := by
    have : ∀ (p : Prop) [Decidable p] (Z : H →L[ℂ] H), (if p then Z else 0) x = if p then Z x else 0 := fun p _ Z => by by_cases h : p <;> simp [h]
    rw [faceOne]; simp only [ContinuousLinearMap.sum_apply, this]; rfl
  constructor
  · intro hx
    have key : ∀ Z : H →L[ℂ] H, (∀ A ∈ evens, ∀ B ∈ evens, ∀ C ∈ evens, ∀ D ∈ evens, Closed i j A B C D →
        Z * quad c v (v + step i) (v + step i + step j) (v + step j) A B C D = quad c v (v + step i) (v + step i + step j) (v + step j) A B C D) → Z x = x := fun Z hZ => by
      have h7 : Z (faceOne c v i j x) = faceOne c v i j x := by
        rw [ex, map_sum]; refine sum_congr rfl fun A hA => ?_
        rw [map_sum]; refine sum_congr rfl fun B hB => ?_
        rw [map_sum]; refine sum_congr rfl fun C hC => ?_
        rw [map_sum]; refine sum_congr rfl fun D hD => ?_
        by_cases h : Closed i j A B C D
        · rw [if_pos h, ← ContinuousLinearMap.mul_apply, hZ A hA B hB C hC D hD h]
        · rw [if_neg h, map_zero]
      rwa [hx] at h7
    have n := fun {A B C D : Finset Slot} (hA : A ∈ evens) (hB : B ∈ evens) (hC : C ∈ evens) (hD : D ∈ evens) => num_four he h1 h2 h3 h4 h5 h6 hA hB hC hD
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> refine key _ fun A hA B hB C hC D hD hcl => ?_
    · exact (good_four he h1 h2 h3 h4 h5 h6 hA hB hC hD).1
    · exact (good_four he h1 h2 h3 h4 h5 h6 hA hB hC hD).2.1
    · exact (good_four he h1 h2 h3 h4 h5 h6 hA hB hC hD).2.2.1
    · exact (good_four he h1 h2 h3 h4 h5 h6 hA hB hC hD).2.2.2
    · rw [bond, add_mul, (n hA hB hC hD _).1, (n hA hB hC hD _).2.1, ← add_smul, oc_one hcl.1, one_smul]
    · rw [bond, add_mul, (n hA hB hC hD _).2.1, (n hA hB hC hD _).2.2.1, ← add_smul, oc_one hcl.2.1, one_smul]
    · rw [bond, e0, add_mul, (n hA hB hC hD _).2.2.2, (n hA hB hC hD _).2.2.1, ← add_smul, oc_one hcl.2.2.1, one_smul]
    · rw [bond, add_mul, (n hA hB hC hD _).1, (n hA hB hC hD _).2.2.2, ← add_smul, oc_one hcl.2.2.2, one_smul]
  · rintro ⟨⟨g1, g2, g3, g4⟩, b1, b2, b3, b4⟩
    have gs : ∀ u, good c u x = x → ∑ E ∈ evens, swap c u E E x = x := fun u h => by rw [good, ContinuousLinearMap.sum_apply] at h; exact h
    have all : ∑ A ∈ evens, ∑ B ∈ evens, ∑ C ∈ evens, ∑ D ∈ evens, quad c v (v + step i) (v + step i + step j) (v + step j) A B C D x = x := by
      have h7 : ∑ A ∈ evens, swap c v A A (∑ B ∈ evens, swap c (v + step i) B B (∑ C ∈ evens, swap c (v + step i + step j) C C (∑ D ∈ evens, swap c (v + step j) D D x))) = x := by
        rw [gs _ g4, gs _ g3, gs _ g2, gs _ g1]
      simp only [map_sum] at h7
      exact h7
    rw [ex]
    conv_rhs => rw [← all]
    refine sum_congr rfl fun A hA => sum_congr rfl fun B hB => sum_congr rfl fun C hC => sum_congr rfl fun D hD => ?_
    by_cases h : Closed i j A B C D
    · rw [if_pos h]
    rw [if_neg h]
    have n := num_four he h1 h2 h3 h4 h5 h6 hA hB hC hD
    have cm := fun a => comm_four he (v := v) (w := v + step i) (x := v + step i + step j) (y := v + step j) hA hB hC hD a
    have zero : ∀ (Z : H →L[ℂ] H) (r : ℂ), Z x = x → Commute Z (quad c v (v + step i) (v + step i + step j) (v + step j) A B C D) →
        Z * quad c v (v + step i) (v + step i + step j) (v + step j) A B C D = r • quad c v (v + step i) (v + step i + step j) (v + step j) A B C D → r ≠ 1 →
        0 = quad c v (v + step i) (v + step i + step j) (v + step j) A B C D x := fun Z r hZ hc hr h1 => by
      have h8 : quad c v (v + step i) (v + step i + step j) (v + step j) A B C D x = r • quad c v (v + step i) (v + step i + step j) (v + step j) A B C D x := by
        conv_lhs => rw [← hZ, ← ContinuousLinearMap.mul_apply, ← hc.eq, hr]
        rfl
      have h9 : (1 - r) • quad c v (v + step i) (v + step i + step j) (v + step j) A B C D x = 0 := by rw [sub_smul, one_smul, ← h8, sub_self]
      exact ((smul_eq_zero.mp h9).resolve_left (sub_ne_zero.mpr h1.symm)).symm
    rw [Closed] at h
    by_cases k1 : fwd i ∈ A ↔ bwd i ∉ B
    · by_cases k2 : fwd j ∈ B ↔ bwd j ∉ C
      · by_cases k3 : fwd i ∈ D ↔ bwd i ∉ C
        · have k4 : ¬ (fwd j ∈ A ↔ bwd j ∉ D) := fun k4 => h ⟨k1, k2, k3, k4⟩
          exact zero _ _ b4 ((cm _).add_left (cm _)) (by rw [bond, add_mul, (n _).1, (n _).2.2.2, ← add_smul]) (oc_ne k4)
        · refine zero _ _ b3 ((cm _).add_left (cm _)) (by rw [bond, e0, add_mul, (n _).2.2.2, (n _).2.2.1, ← add_smul]) (oc_ne k3)
      · exact zero _ _ b2 ((cm _).add_left (cm _)) (by rw [bond, add_mul, (n _).2.1, (n _).2.2.1, ← add_smul]) (oc_ne k2)
    · exact zero _ _ b1 ((cm _).add_left (cm _)) (by rw [bond, add_mul, (n _).1, (n _).2.1, ← add_smul]) (oc_ne k1)

omit he in
theorem mv_range {ι : Type*} [DecidableEq ι] {T : Set (Orb L)} {I S : Finset ι} {Y : ι → H →L[ℂ] H} {P : H →L[ℂ] H} (F : Frame c T I Y P) (hS : S ⊆ I) (m : ι → ι)
    (hm : ∀ q ∈ S, m q ∈ S) : mv S Y id * mv S Y m = mv S Y m ∧ mv S Y m * mv S Y id = mv S Y m := by
  constructor
  · rw [F.mv_mv hS hS m id fun q hq => hS (hm q hq), filter_true_of_mem hm]; rfl
  · rw [F.mv_mv hS hS id m fun q hq => hS hq, filter_true_of_mem (p := fun q => id q ∈ S) fun q hq => hq]; rfl

/-- `B_p` lives on the range of `G_p`. -/
theorem faceTurn_range (hL : 3 ≤ L) (v : Site L) {i j : Fin 3} (hij : i ≠ j) : faceOne c v i j * faceTurn c v i j = faceTurn c v i j ∧
    faceTurn c v i j * faceOne c v i j = faceTurn c v i j := by
  obtain ⟨Y, ⟨P, F⟩, h1, h2⟩ := face_eq hL he v hij
  have sub : Face i j ⊆ ((evens ×ˢ evens) ×ˢ evens) ×ˢ evens := filter_subset _ _
  have m1 : ∀ q ∈ Face i j, turnFace i j q ∈ Face i j := @turnFace_mem i j hij
  rw [h1, h2]
  generalize turnFace i j = m at m1 ⊢
  generalize Face i j = S at m1 sub ⊢
  exact mv_range F sub m m1
end

end Doped
