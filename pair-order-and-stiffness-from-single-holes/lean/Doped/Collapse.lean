import Doped.Diagonal
import Doped.Exchange
import Doped.Smear

/-!
# The lower bound for all states

`lower`: for every state `x` of `Ne` electrons, `⟨x, H x⟩ ≥ t E(Nh) ‖x‖² + (min J U - 6 t) ⟨x, Dg x⟩`, where `E` is the lowest energy of hard-core bosons,
`Nh` the number of missing electrons and `Dg` counts bad sites and bonds. Every state is compared with the boson states `hB c x B`: `hB c x B S` is the
norm of the part of `x` with the bad sites `B` and the holes `S`.
-/

open Finset BoseHubbard
open scoped ComplexConjugate InnerProductSpace symmDiff Pointwise
open PairOrder (Electrons occ hole)

set_option linter.constructorNameAsVariable false
set_option maxRecDepth 4000

namespace Doped
open Slot

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {L : ℕ} [NeZero L] {c : Orb L × Bool → H →L[ℂ] H} {vac : H}

def mk (B S : Finset (Site L)) : Site L → Fin 3 := fun v => if v ∈ B then 0 else if v ∈ S then 1 else 2

theorem mem_Cl {κ : Site L → Fin 3} {k : Fin 3} {v : Site L} : v ∈ Cl κ k ↔ κ v = k := by rw [Cl, mem_filter]; exact and_iff_right (mem_univ _)
theorem mk0 (B S : Finset (Site L)) (v : Site L) : mk B S v = 0 ↔ v ∈ B := by
  rw [mk]; by_cases h1 : v ∈ B
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]; by_cases h2 : v ∈ S
    · rw [if_pos h2]; simp [h1]
    · rw [if_neg h2]; simp [h1]
theorem mk1 (B S : Finset (Site L)) (v : Site L) : mk B S v = 1 ↔ v ∉ B ∧ v ∈ S := by
  rw [mk]; by_cases h1 : v ∈ B
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]; by_cases h2 : v ∈ S
    · rw [if_pos h2]; simp [h1, h2]
    · rw [if_neg h2]; simp [h1, h2]
theorem mk2 (B S : Finset (Site L)) (v : Site L) : mk B S v = 2 ↔ v ∉ B ∧ v ∉ S := by
  rw [mk]; by_cases h1 : v ∈ B
  · rw [if_pos h1]; simp [h1]
  · rw [if_neg h1]; by_cases h2 : v ∈ S
    · rw [if_pos h2]; simp [h1, h2]
    · rw [if_neg h2]; simp [h1, h2]

theorem mk_cl {B S : Finset (Site L)} (h : Disjoint S B) : Cl (mk B S) 0 = B ∧ Cl (mk B S) 1 = S := by
  constructor <;> ext v <;> rw [mem_Cl]
  · exact mk0 B S v
  · rw [mk1]; exact ⟨fun h1 => h1.2, fun h1 => ⟨disjoint_left.mp h h1, h1⟩⟩

/-- A colouring is a set of bad sites and a set of holes. -/
theorem colour_sum {M : Type*} [AddCommMonoid M] (F : (Site L → Fin 3) → M) :
    ∑ κ, F κ = ∑ B : Finset (Site L), ∑ S : Finset (Site L), if Disjoint S B then F (mk B S) else 0 := by
  rw [← Fintype.sum_prod_type', ← sum_filter]
  refine sum_nbij' (fun κ => (Cl κ 0, Cl κ 1)) (fun q => mk q.1 q.2) ?_ ?_ ?_ ?_ ?_
  · intro κ _
    refine mem_filter.mpr ⟨mem_univ _, disjoint_left.mpr fun v h1 h2 => ?_⟩
    have a1 := (mem_filter.mp h1).2
    have a2 := (mem_filter.mp h2).2
    rw [a1] at a2; exact absurd a2 (by decide)
  · intro _ _; exact mem_univ _
  · intro κ _
    funext v
    simp only [mk, Cl, mem_filter, mem_univ, true_and]
    rcases (by omega : κ v = 0 ∨ κ v = 1 ∨ κ v = 2) with h | h | h <;> simp [h]
  · intro q hq
    have := mk_cl (mem_filter.mp hq).2
    exact Prod.ext this.1 this.2
  · intro κ _
    congr 1
    funext v
    simp only [mk, Cl, mem_filter, mem_univ, true_and]
    rcases (by omega : κ v = 0 ∨ κ v = 1 ∨ κ v = 2) with h | h | h <;> simp [h]

noncomputable def hB (c : Orb L × Bool → H →L[ℂ] H) (x : H) (B S : Finset (Site L)) : ℝ := if Disjoint S B then ‖Q c (mk B S) x‖ else 0

theorem hB_nonneg (x : H) (B S : Finset (Site L)) : 0 ≤ hB c x B S := by rw [hB]; split_ifs; exacts [norm_nonneg _, le_rfl]

theorem K_sum (x : H) {v w : Site L} (h : v ≠ w) : ∑ B, K (hB c x B) v w
    = ∑ κ : Site L → Fin 3, if κ v = 1 ∧ κ w = 2 then ‖Q c κ x‖ * ‖Q c (κ ∘ Equiv.swap v w) x‖ else 0 := by
  rw [colour_sum]
  refine sum_congr rfl fun B _ => ?_
  rw [K_half _ h, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  by_cases d : Disjoint S B
  · rw [if_pos d]
    have e1 : mk B S v = 1 ↔ v ∈ S := by rw [mk1]; exact ⟨fun h1 => h1.2, fun h1 => ⟨disjoint_left.mp d h1, h1⟩⟩
    rw [if_congr (and_congr e1 (mk2 B S w)) rfl rfl]
    by_cases a1 : v ∈ S
    · by_cases a2 : w ∈ S
      · rw [if_neg (by tauto), if_neg (by tauto)]
      · have hv : v ∉ B := disjoint_left.mp d a1
        rw [if_pos ⟨a1, a2⟩, hB, if_pos d]
        by_cases a3 : w ∈ B
        · rw [if_neg (by tauto), hB, if_neg, mul_zero]
          intro d2
          exact disjoint_left.mp d2 ((mem_sw v w w S).mpr (by rw [Equiv.swap_apply_right]; exact a1)) a3
        · rw [if_pos ⟨a1, a3, a2⟩]
          have fixB : ∀ u, Equiv.swap v w u ∈ B ↔ u ∈ B := fun u => by
            by_cases u1 : u = v
            · rw [u1, Equiv.swap_apply_left]; simp [a3, hv]
            by_cases u2 : u = w
            · rw [u2, Equiv.swap_apply_right]; simp [a3, hv]
            · rw [Equiv.swap_apply_of_ne_of_ne u1 u2]
          have d2 : Disjoint (Equiv.swap v w • S) B := disjoint_left.mpr fun u h1 h2 =>
            disjoint_left.mp d ((mem_sw v w u S).mp h1) ((fixB u).mpr h2)
          have e3 : mk B (Equiv.swap v w • S) = mk B S ∘ Equiv.swap v w := by
            funext u; simp only [mk, Function.comp_apply, fixB, mem_sw]
          rw [hB, if_pos d2, e3]
    · rw [if_neg (by tauto), if_neg (by tauto)]
  · rw [if_neg d]
    split_ifs
    · rw [hB, if_neg d, zero_mul]
    · rfl

variable (hL : 3 ≤ L)

theorem ends_sum (u : Finset (Site L) → ℝ) : ∑ x, ∑ y, (xy hL).t x y * K u x y = 2 * ∑ v, ∑ j, K u v (v + step j) := by
  have e1 : ∀ x : Site L, ∑ y, (xy hL).t x y * K u x y = ∑ j : Fin 3, (K u x (x + ev j) + K u x (x - ev j)) := fun x => by
    simp only [xy_t]; exact sum_tn x fun y => K u x y
  simp only [e1, sum_add_distrib]
  have e2 : ∑ x : Site L, ∑ j : Fin 3, K u x (x - ev j) = ∑ x : Site L, ∑ j : Fin 3, K u x (x + ev j) := by
    rw [sum_comm]; conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (ev j : Site L))]
    exact sum_congr rfl fun v _ => by rw [Equiv.coe_addRight, add_sub_cancel_right, K_symm]
  rw [e2, two_mul]; rfl

theorem en_hB (x : H) (B : Finset (Site L)) : en (xy hL).H (rv (hB c x B)) = -(2 * ∑ v, ∑ j, K (hB c x B) v (v + step j)) := by
  rw [en_rv, ends_sum]

section
variable (he : Electrons c vac)
include he

include hL in
/-- The mean of a hop is at most the mean in the comparison state (Schwarz). -/
theorem hop_le (x : H) (v : Site L) (j : Fin 3) (κ : Site L → Fin 3) : (⟪Q c (κ ∘ Equiv.swap v (v + step j)) x, hop c v j (Q c κ x)⟫_ℂ).re
    ≤ ‖Q c κ x‖ * ‖Q c (κ ∘ Equiv.swap v (v + step j)) x‖ := by
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_hop_le he (ne_step hL v j) _) (norm_nonneg _)

theorem hop_total (x : H) : 2 * ∑ v, ∑ j, (⟪x, hop c v j x⟫_ℂ).re ≤ -∑ B, en (xy hL).H (rv (hB c x B)) := by
  simp only [en_hB]
  have sw : ∑ B, ∑ v, ∑ j, K (hB c x B) v (v + step j) = ∑ v, ∑ j, ∑ B, K (hB c x B) v (v + step j) := by
    rw [sum_comm]; exact sum_congr rfl fun v _ => sum_comm
  rw [sum_neg_distrib, neg_neg, ← mul_sum, sw]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => sum_le_sum fun j _ => ?_) (by norm_num)
  rw [K_sum x (ne_step hL v j), hop_split he (ne_step hL v j), Complex.re_sum]
  refine sum_le_sum fun κ _ => ?_
  split_ifs
  · exact hop_le hL he x v j κ
  · simp

omit he in
theorem hop_sector (x : H) : ∑ κ, (xy hL).E #(Cl κ 1) * ‖Q c κ x‖ ^ 2 ≤ ∑ B, en (xy hL).H (rv (hB c x B)) := by
  rw [colour_sum]
  refine sum_le_sum fun B _ => ?_
  refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) (sector (xy hL) _)
  rw [rv_ap, Complex.norm_real, Real.norm_eq_abs, sq_abs, hB]
  split_ifs with d
  · rw [(mk_cl d).2]
  · ring

theorem num_comm_col (a : Orb L) (v : Site L) (k : Fin 3) : Commute (num c a) (col c v k) := by
  by_cases h : a.1 = v
  · have key : ∀ S ⊆ evens, Commute (num c a) (mv S (X c v) id) := fun S hS => by
      refine Commute.sum_right _ _ _ fun A hA => ?_
      have h1 : num c a * X c v A = (if a.2 ∈ A then (1 : ℂ) else 0) • X c v A := by
        have := num_X he v (hS hA) a.2
        rw [show a = (v, a.2) from Prod.ext h rfl, this]; split_ifs <;> simp
      have h2 : star (X c v A) * num c a = (if a.2 ∈ A then (1 : ℂ) else 0) • star (X c v A) := by
        have := congrArg star h1
        rw [star_mul, star_num, star_smul] at this
        rw [this]; split_ifs <;> simp
      change num c a * (X c v A * star (X c v A)) = X c v A * star (X c v A) * num c a
      rw [← mul_assoc, h1, mul_assoc, h2, smul_mul_assoc, mul_smul_comm]
    rw [col]; split_ifs
    · rw [good_eq he]; exact (Commute.one_right _).sub_right (key _ subset_rfl)
    · exact key _ (evc_sub _)
  · exact (on_num he (T := at' a.1) rfl).comm (on_col he v k) (at_disj h)

theorem col_comm (v w : Site L) (k k' : Fin 3) : Commute (col c v k) (col c w k') := by
  by_cases h : v = w
  · subst h
    change _ = _
    rw [col_mul he, col_mul he]
    by_cases e : k = k'
    · rw [e]
    · rw [if_neg e, if_neg (Ne.symm e)]
  · exact (on_col he v k).comm (on_col he w k') (at_disj h)

theorem total_comm_col (v : Site L) (k : Fin 3) : Commute (total c) (col c v k) := Commute.sum_left _ _ _ fun a _ => num_comm_col he a v k

theorem comm_Q {Z : H →L[ℂ] H} (hZ : ∀ v k, Commute Z (col c v k)) (κ : Site L → Fin 3) : Commute Z (Q c κ) := Commute.list_prod_right _ _ fun y hy => by
  obtain ⟨v, -, rfl⟩ := List.mem_map.mp hy; exact hZ v _

theorem Dg_comm_col (v : Site L) (k : Fin 3) : Commute (Dg c) (col c v k) := by
  refine (Commute.sum_left _ _ _ fun w _ => ?_).add_left (Commute.sum_left _ _ _ fun w _ => Commute.sum_left _ _ _ fun j _ => ?_)
  · rw [good_col he]
    exact (Commute.one_left _).sub_left ((col_comm he _ _ _ _).add_left (col_comm he _ _ _ _))
  · exact (((num_comm_col he _ v k).add_left (num_comm_col he _ v k)).sub_left (Commute.one_left _)).pow_left 2

theorem total_Q {Ne : ℕ} {x : H} (hx : total c x = (Ne : ℂ) • x) (κ : Site L → Fin 3) : total c (Q c κ x) = (Ne : ℂ) • Q c κ x := by
  rw [← ContinuousLinearMap.mul_apply, (comm_Q he (total_comm_col he) κ).eq, ContinuousLinearMap.mul_apply, hx, map_smul]

theorem Q_Q (κ : Site L → Fin 3) (x : H) : Q c κ (Q c κ x) = Q c κ x := by
  have key : ∀ l : List (Site L), (l.map fun v => col c v (κ v)).prod (Q c κ x) = Q c κ x := by
    intro l
    induction l with
    | nil => simp
    | cons v l ih => rw [List.map_cons, List.prod_cons, ContinuousLinearMap.mul_apply, ih, col_Q_ap he, if_pos rfl]
  exact key _

theorem Dg_ge {Ne Nh : ℕ} (hN : Nh + Ne = 4 * Fintype.card (Site L)) {x : H} (hx : total c x = (Ne : ℂ) • x) :
    ∑ κ, |(Nh : ℝ) - #(Cl κ 1)| * ‖Q c κ x‖ ^ 2 ≤ (⟪x, Dg c x⟫_ℂ).re := by
  rw [diag he (Dg_comm_col he) x, Complex.re_sum]
  exact sum_le_sum fun κ _ => count he hN (total_Q he hx κ) κ (Q_Q he κ x)

/-! ### The faces -/

include hL in
theorem face_eq (v : Site L) {i j : Fin 3} (h : i ≠ j) : ∃ Y : Four → (H →L[ℂ] H), (∃ P, Frame c (at' v ∪ at' (v + step i) ∪ at' (v + step i + step j) ∪ at' (v + step j))
    (((evens ×ˢ evens) ×ˢ evens) ×ˢ evens) Y P) ∧ faceOne c v i j = mv (Face i j) Y id ∧ faceTurn c v i j = mv (Face i j) Y (turnFace i j) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := corners hL h v
  refine ⟨_, ⟨_, faceFrame he h1 h2 h3 h4 h5 h6⟩, ?_, ?_⟩
  · rw [faceOne, mv, Face, sum_filter, sum_product, sum_product, sum_product]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
    rw [four_eq he h1 h2 h3 h4 h5 h6]; rfl
  · rw [faceTurn, mv, Face, sum_filter, sum_product, sum_product, sum_product]
    refine sum_congr rfl fun A _ => sum_congr rfl fun B _ => sum_congr rfl fun C _ => sum_congr rfl fun D _ => ?_
    rw [four_eq he h1 h2 h3 h4 h5 h6]; rfl

omit he in
theorem inv_on {α : Type*} {S : Finset α} {m : α → α} (h : ∀ q, m (m q) = q) : ∀ q ∈ S, m (m q) = q := fun q _ => h q

include hL in
theorem face_nonneg (v : Site L) {i j : Fin 3} (h : i ≠ j) (x : H) : 0 ≤ (⟪x, (faceOne c v i j - faceTurn c v i j) x⟫_ℂ).re := by
  obtain ⟨Y, -, h1, h2⟩ := face_eq hL he v h
  rw [h1, h2]
  have m1 : ∀ q ∈ Face i j, turnFace i j q ∈ Face i j := @turnFace_mem i j h
  have m2 : ∀ q ∈ Face i j, turnFace i j (turnFace i j q) = q := inv_on (turnFace_turnFace i j)
  generalize turnFace i j = m at m1 m2 ⊢
  generalize Face i j = S at m1 m2 ⊢
  exact Frame.id_sub_nonneg m m1 m2 x

/-- The energy in pieces. -/
theorem ham_re (J U K t : ℝ) (x : H) : (⟪x, ham c J U K t x⟫_ℂ).re = J * ∑ v, (⟪x, (1 - good c v) x⟫_ℂ).re + U * ∑ v, ∑ j, (⟪x, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) x⟫_ℂ).re
    + K / 2 * ∑ v, ∑ i, ∑ j, (if i < j then (⟪x, (faceOne c v i j - faceTurn c v i j) x⟫_ℂ).re else 0) - t * (2 * ∑ v, ∑ j, (⟪x, hop c v j x⟫_ℂ).re) := by
  have e1 : ∀ v j, (⟪x, star (hop c v j) x⟫_ℂ).re = (⟪x, hop c v j x⟫_ℂ).re := fun v j => by
    rw [inner_star, ← inner_conj_symm, Complex.conj_re]
  have e2 : ∀ v i j, (⟪x, (if i < j then faceOne c v i j - faceTurn c v i j else 0) x⟫_ℂ).re
      = if i < j then (⟪x, (faceOne c v i j - faceTurn c v i j) x⟫_ℂ).re else 0 := fun v i j => by
    by_cases h : i < j
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h, ContinuousLinearMap.zero_apply, inner_zero_right]; rfl
  simp only [ham, ContinuousLinearMap.sub_apply _ (_ • _), ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
    inner_sub_right (𝕜 := ℂ) x (_ + _), inner_add_right, inner_smul_right, inner_sum, Complex.sub_re, Complex.add_re, Complex.re_ofReal_mul, Complex.re_sum, e1, e2]
  congr 2
  simp only [← two_mul, ← mul_sum]

theorem Dg_re (x : H) : (⟪x, Dg c x⟫_ℂ).re = ∑ v, (⟪x, (1 - good c v) x⟫_ℂ).re + ∑ v, ∑ j, (⟪x, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) x⟫_ℂ).re := by
  simp only [Dg, ContinuousLinearMap.add_apply, ContinuousLinearMap.sum_apply, inner_add_right, inner_sum, Complex.add_re, Complex.re_sum]

/-- **The lower bound.** -/
theorem lower {J U K t : ℝ} (ht : 0 < t) (hK : 0 ≤ K) {Ne Nh : ℕ} (hN : Nh + Ne = 4 * Fintype.card (Site L)) (hNh : Nh ≤ Fintype.card (Site L)) {x : H}
    (hx : total c x = (Ne : ℂ) • x) : t * ((xy hL).E Nh * ‖x‖ ^ 2) + (min J U - 6 * t) * (⟪x, Dg c x⟫_ℂ).re ≤ (⟪x, ham c J U K t x⟫_ℂ).re := by
  have h1 := Dg_ge he hN hx
  have h2 := (hop_total hL he x).trans (neg_le_neg (hop_sector hL x))
  have h3 : (xy hL).E Nh * ‖x‖ ^ 2 - 6 * (⟪x, Dg c x⟫_ℂ).re ≤ ∑ κ, (xy hL).E #(Cl κ 1) * ‖Q c κ x‖ ^ 2 := by
    calc _ ≤ (xy hL).E Nh * ‖x‖ ^ 2 - 6 * ∑ κ, |(Nh : ℝ) - #(Cl κ 1)| * ‖Q c κ x‖ ^ 2 := by linarith
      _ = ∑ κ, ((xy hL).E Nh - 6 * |(Nh : ℝ) - #(Cl κ 1)|) * ‖Q c κ x‖ ^ 2 := by
          rw [parseval he, mul_sum, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun κ _ => by ring
      _ ≤ _ := sum_le_sum fun κ _ => mul_le_mul_of_nonneg_right (lip hNh (card_le_univ _)) (sq_nonneg _)
  have g0 : 0 ≤ ∑ v, (⟪x, (1 - good c v) x⟫_ℂ).re := sum_nonneg fun v _ => by rw [good_cost he]; positivity
  have b0 : 0 ≤ ∑ v, ∑ j, (⟪x, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) x⟫_ℂ).re := sum_nonneg fun v _ => sum_nonneg fun j _ => bond_nonneg he v j x
  have w0 : 0 ≤ ∑ v, ∑ i, ∑ j, (if i < j then (⟪x, (faceOne c v i j - faceTurn c v i j) x⟫_ℂ).re else 0) :=
    sum_nonneg fun v _ => sum_nonneg fun i _ => sum_nonneg fun j _ => by
      split_ifs with h
      exacts [face_nonneg hL he v h.ne x, le_rfl]
  rw [ham_re he]
  rw [Dg_re he] at h3 ⊢
  have m1 := mul_le_mul_of_nonneg_right (min_le_left J U) g0
  have m2 := mul_le_mul_of_nonneg_right (min_le_right J U) b0
  have m3 : 0 ≤ K / 2 * ∑ v, ∑ i, ∑ j, (if i < j then (⟪x, (faceOne c v i j - faceTurn c v i j) x⟫_ℂ).re else 0) := mul_nonneg (by linarith) w0
  have m4 := mul_le_mul_of_nonneg_left (show 2 * ∑ v, ∑ j, (⟪x, hop c v j x⟫_ℂ).re ≤ -((xy hL).E Nh * ‖x‖ ^ 2 - 6 *
    (∑ v, (⟪x, (1 - good c v) x⟫_ℂ).re + ∑ v, ∑ j, (⟪x, ((bond c v j - 1) ^ 2 : H →L[ℂ] H) x⟫_ℂ).re)) by linarith) ht.le
  nlinarith
end

end Doped
