import PGTheoremF

/-! # Gaussian domination in discrete time with an operator `P_*` at the far left

`Top M`: in the mirror representation the operator at the far left is a finite sum of squares `∑_i Y_i ⊗ Y_i` with even `Y_i`.
This is the only property of `P_*` that the proof uses. -/

open Finset Matrix GD
open scoped Kronecker

noncomputable section

namespace PG

/-- The reflection inequality with only the constant subtracted. -/
theorem refl_const {B : Type*} [Fintype B] [DecidableEq B] {Z : ℝ} (hZ : 0 < Z) {G : B → B → ℝ} {c d : B → ℝ}
    (hG : ∀ b b', G b b' = G b' b) (M : MirrorForm B Z G c d) (hd : ∀ b, M.R.side b ≠ 0 → d b = 0) (g : B → ℝ) :
    qf G c 0 g ≤ (qf G c 0 (M.R.hl g) + qf G c 0 (M.R.hr g)) / 2 := by
  have rel : ∀ g : B → ℝ, qf G c 0 g = qf G c d g - ∑ b, g b ^ 2 * d b := by
    intro g
    unfold qf
    simp only [Pi.zero_apply, sub_zero, mul_sub, sum_sub_distrib]; ring
  have hle : qf G c 0 g ≤ qf G c d g := by
    rw [rel g]
    have : 0 ≤ ∑ b, g b ^ 2 * d b := sum_nonneg fun b _ => by
      by_cases hb : M.R.side b = 0
      · exact mul_nonneg (sq_nonneg _) (M.d_nonneg b hb)
      · rw [hd b hb, mul_zero]
    linarith
  have e1 : qf G c d (M.R.hl g) = qf G c 0 (M.R.hl g) := by
    rw [rel, sum_eq_zero, sub_zero]
    intro b _
    by_cases hb : M.R.side b = 0
    · simp [Reflection.hl, hb]
    · rw [hd b hb, mul_zero]
  have e2 : qf G c d (M.R.hr g) = qf G c 0 (M.R.hr g) := by
    rw [rel, sum_eq_zero, sub_zero]
    intro b _
    by_cases hb : M.R.side b = 0
    · simp [Reflection.hr, hb]
    · rw [hd b hb, mul_zero]
  have h := M.reflection_ineq hZ hG g
  rw [e1, e2] at h
  exact hle.trans h

/-- The maximum argument for a two-point function that is, for every pair of planes, a finite sum of mirror forms. -/
theorem gaussian_domination_sums {B P : Type*} [Fintype B] [DecidableEq B] {G : B → B → ℝ} {c : B → ℝ} (R : P → Reflection B)
    (hrefl : ∀ p (g : B → ℝ), qf G c 0 g ≤ (qf G c 0 ((R p).hl g) + qf G c 0 ((R p).hr g)) / 2)
    (hcov : ∀ b, ∃ p, (R p).side b = 0) (h : B → ℝ) :
    ∑ b, ∑ b', h b * h b' * G b b' ≤ ∑ b, h b ^ 2 * c b := by
  have h1 : qf G c 0 h ≤ 0 := by
    refine max_argument_of_continuous (qf G c 0) ?_ ?_ (fun p => (R p).cross) (fun p => (R p).hl)
      (fun p => (R p).hr) (fun p => (R p).norm_identity) hrefl
      (fun b => (hcov b).imp fun p hp => by simp [Reflection.cross, hp]) h
    · unfold qf gf; fun_prop
    · intro t h
      unfold qf gf
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, mul_sum]
      congr 1
      · exact sum_congr rfl fun b _ => sum_congr rfl fun b' _ => by ring
      · exact sum_congr rfl fun b _ => by ring
  unfold qf gf at h1
  simp only [Pi.zero_apply, sub_zero] at h1
  linarith

theorem prod_first {K R : Type*} [Fintype K] [LinearOrder K] [Nonempty K] [Monoid R] (X : R) (f : K → R) :
    ((letters K).map fun k => (if ∀ l, k ≤ l then X else 1) * f k).prod = X * ((letters K).map f).prod := by
  have hp := letters_pairwise (Λ := K)
  have hm : ∀ l : K, l ∈ letters K := mem_letters
  cases h : letters K with
  | nil => obtain ⟨k⟩ := ‹Nonempty K›; have := hm k; rw [h] at this; simp at this
  | cons a t =>
    rw [h] at hp
    obtain ⟨h1, _⟩ := List.pairwise_cons.1 hp
    have ha : ∀ l, a ≤ l := fun l => by
      have := hm l; rw [h] at this
      rcases List.mem_cons.1 this with rfl | h2
      · exact le_rfl
      · exact (h1 l h2).le
    have ht : (t.map fun k => (if ∀ l, k ≤ l then X else 1) * f k) = t.map f := by
      refine List.map_congr_left fun k hk => ?_
      have : ¬ ∀ l, k ≤ l := fun h3 => (h1 k hk).not_ge (h3 a)
      rw [if_neg this, one_mul]
    rw [List.map_cons, List.prod_cons, ht, if_pos ha, mul_assoc, List.map_cons, List.prod_cons]

section
variable {Bl Bd A K : Type} [Fintype Bl] [LinearOrder Bl] [Fintype Bd] [LinearOrder Bd] [Fintype A] [LinearOrder A]
  [Fintype K] [LinearOrder K] {S : Sys Bl Bd A K}

/-- The operator at the far left is, in the mirror representation, a finite sum of `Y ⊗ Y` with even `Y`. -/
structure Top (M : Mir S) where
  ι : Type
  [fin : Fintype ι]
  Y : ι → M.Mat
  par : ∀ i, PM * Y i = Y i * PM
  im_top : M.im S.top = ∑ i, Y i ⊗ₖ Y i

attribute [instance] Top.fin

/-- One term of the operator at the far left, inserted before the first step. -/
def Mir.withY (M : Mir S) (Y : M.Mat) (hY : PM * Y = Y * PM) : MirY S where
  toMir := M
  y k := if ∀ l, k ≤ l then Y else 1
  y_par k := by split_ifs <;> simp [hY]

theorem Mir.withY_Tr [Nonempty K] (M : Mir S) (Y : M.Mat) (hY : PM * Y = Y * PM) (J : K → Poly (Bl × A)) :
    (M.withY Y hY).Tr J = trace ((Y ⊗ₖ Y) * M.im (S.path J)) := by
  unfold MirY.Tr Sys.path
  have h1 := prod_first (K := K) (Y ⊗ₖ Y) (fun k => M.im (J k * S.Vk k * S.Gk k))
  rw [map_list_prod, List.map_map]
  refine congrArg trace (Eq.trans ?_ h1)
  refine congrArg List.prod (List.map_congr_left fun k _ => ?_)
  show ((if ∀ l, k ≤ l then Y else 1) ⊗ₖ (if ∀ l, k ≤ l then Y else 1)) * M.im _ = (if ∀ l, k ≤ l then Y ⊗ₖ Y else 1) * M.im _
  split_ifs
  · rfl
  · rw [one_kronecker_one]

theorem Top.Tr_eq [Nonempty K] {M : Mir S} (T : Top M) (J : K → Poly (Bl × A)) :
    S.Tr J = ∑ i, (M.withY (T.Y i) (T.par i)).Tr J := by
  unfold Sys.Tr
  rw [M.trace_im, map_mul, T.im_top, sum_mul, trace_sum]
  exact sum_congr rfl fun i _ => (M.withY_Tr _ _ J).symm

theorem XXof_sum {ι : Type} [Fintype ι] (T : ι → (K → Poly (Bl × A)) → ℝ) (w : K → K → ℝ) (B B' : Bl) :
    S.XXof (fun J => ∑ i, T i J) w B B' = ∑ i, S.XXof (T i) w B B' := by
  symm; unfold Sys.XXof
  rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun l _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun k' _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun l' _ => ?_
  rw [mul_sum, mul_sum]

theorem Top.XX_eq [Nonempty K] {M : Mir S} (T : Top M) (w : K → K → ℝ) (B B' : Bl) :
    S.XX w B B' = ∑ i, (M.withY (T.Y i) (T.par i)).XX w B B' := by
  unfold Sys.XX MirY.XX
  rw [← XXof_sum]; congr 1; funext J; exact T.Tr_eq J

theorem Top.KK_eq [Nonempty K] {M : Mir S} (T : Top M) (w : K → K → ℝ) (b b' : Bd) :
    S.KK w b b' = ∑ i, (M.withY (T.Y i) (T.par i)).KK w b b' := by
  unfold Sys.KK MirY.KK
  rw [T.XX_eq, T.XX_eq, T.XX_eq, T.XX_eq, sum_add_distrib, sum_sub_distrib, sum_sub_distrib]

theorem Top.Z_eq [Nonempty K] {M : Mir S} (T : Top M) : S.Z = ∑ i, (M.withY (T.Y i) (T.par i)).Z := T.Tr_eq _

theorem MirY.Z_nonneg (M : MirY S) : 0 ≤ M.Z := by rw [M.Z_eq]; exact ip_self_nonneg _ M.hm.m_nonneg _

theorem MirY.KK_symm (M : MirY S) (w : K → K → ℝ) (b b' : Bd) : M.KK w b b' = M.KK w b' b := by
  unfold MirY.KK
  rw [M.XX_symm w (S.p b) (S.p b'), M.XX_symm w (S.p b) (S.q b'), M.XX_symm w (S.q b) (S.p b'),
    M.XX_symm w (S.q b) (S.q b')]; ring

theorem qf_sum {B ι : Type*} [Fintype B] [DecidableEq B] [Fintype ι] (G : ι → B → B → ℝ) (c : ι → B → ℝ) (h : B → ℝ) :
    qf (fun b b' => ∑ i, G i b b') (fun b => ∑ i, c i b) 0 h = ∑ i, qf (G i) (c i) 0 h := by
  unfold qf gf
  simp only [Pi.zero_apply, sub_zero, sum_sub_distrib, mul_sum]
  congr 1
  · symm; rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
    rw [sum_comm]
  · symm; rw [sum_comm]

/-- **Finite Gaussian domination with an operator `P_*` at the far left.** -/
theorem finite_gaussian_domination {P : Type} [Nonempty P] [Nonempty K] (M : P → Mir S) (T : ∀ p, Top (M p))
    (hcov : ∀ b, ∃ p, (M p).R.side b = 0) (w : K → K → ℝ) (hw : ∀ k l, w k l = - w l k) (h : Bd → ℝ) :
    0 ≤ S.Z ∧ ∑ b, ∑ b', h b * h b' * S.KK w b b' ≤ (1 / 2 : ℝ) * S.wn w * (∑ b, h b ^ 2) * S.Z := by
  obtain ⟨p0⟩ := ‹Nonempty P›
  refine ⟨by rw [(T p0).Z_eq]; exact sum_nonneg fun i _ => MirY.Z_nonneg _, ?_⟩
  have h1 := gaussian_domination_sums (G := S.KK w) (c := fun _ => (1 / 2 : ℝ) * S.wn w * S.Z) (fun p => (M p).R) (fun p g => by
    have eG : S.KK w = fun b b' => ∑ i, ((M p).withY ((T p).Y i) ((T p).par i)).KK w b b' := by
      funext b b'; exact (T p).KK_eq w b b'
    have ec : (fun _ : Bd => (1 / 2 : ℝ) * S.wn w * S.Z)
        = fun _ => ∑ i, (1 / 2 : ℝ) * S.wn w * ((M p).withY ((T p).Y i) ((T p).par i)).Z := by
      funext _; rw [(T p).Z_eq, mul_sum]
    rw [eG, ec]
    simp only [qf_sum (fun i => ((M p).withY ((T p).Y i) ((T p).par i)).KK w)
      (fun i (_ : Bd) => (1 / 2 : ℝ) * S.wn w * ((M p).withY ((T p).Y i) ((T p).par i)).Z)]
    rw [← sum_add_distrib, sum_div]
    refine sum_le_sum fun i _ => ?_
    exact refl_const one_pos (MirY.KK_symm _ w) (((M p).withY ((T p).Y i) ((T p).par i)).toForm w hw)
      (fun b hb => by unfold MirY.dval; exact dite_eq_right hb) g) hcov h
  refine h1.trans (le_of_eq ?_)
  rw [← sum_mul]; ring

end

end PG
