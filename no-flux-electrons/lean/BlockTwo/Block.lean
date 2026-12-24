/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BlockTwo.Code

/-!
# Block (II) of the paper: three orbitals with attraction, single-electron hopping only.  (P1) and (P2) hold

`k = -t ∑_s (c*_0s c_1s + h.c.) + t ∑_s (c*_0s c_2s + h.c.) - U ∑_i (n_i,up - 1/2)(n_i,dn - 1/2) - E_b`, contact orbital `a_s = 2 c_0s + c_1s + c_2s`, `U = 1`,
`t = 31/224`: at this value the lowest energy `E_b = -6/7` and the two lowest states are rational.  `tri : PB κT ωT`: mirror symmetry (`1 ↔ 2`), kernel
spanned by one state with 2 and one with 4 electrons, gap at least `1/28`.  The gap is a decomposition of `224 k - 8 (1 - p)` into 62 squares with rational coefficients
(tables `rowT`, `WT`, found by a program, checked by the kernel of Lean: `cert`).
-/

open Matrix Finset GD
open scoped ComplexConjugate ComplexOrder MatrixOrder Matrix.Norms.L2Operator

attribute [-instance] instDecidableEqLex

noncomputable section

namespace EF

/-! ### Tables -/
def fmT : List ℤ := [0, 0, 0, 62, 0, 0, -12, 0, 0, 12, 0, 0, 31, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, 0, 0, 0, -12, 0, 0, -3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
def fpT : List ℤ := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 31, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0, 0, -12, 0, 0, 0, 0, 0, 31, 0, 0, -12, 0, 0, 12, 0, 0, 62, 0, 0, 0]
def rowT : List (List (ℕ × ℤ)) := [[(0, 1)],
  [(8, 128)],
  [(1, 128)],
  [(11, 16564)],
  [(8, -31), (9, 15423)],
  [(31, 240)],
  [(11, 23901), (12, 3259797)],
  [(34, 128)],
  [(1, -31), (2, 15423)],
  [(11, -23901), (12, 715563), (13, 203538720)],
  [(4, 240)],
  [(19, 128)],
  [(11, 1922), (12, 447950), (13, -35836000), (14, 9420575)],
  [(34, 31), (35, 15423)],
  [(19, 31), (20, 15423)],
  [(43, 13681)],
  [(8, 31), (9, 961), (10, 1)],
  [(32, 240)],
  [(11, -23901), (12, 715563), (13, -57245040), (14, -14318373), (15, 2927781126)],
  [(36, 128)],
  [(31, -31), (32, -31), (33, 1)],
  [(54, 1)],
  [(34, 31), (35, -961), (36, 31), (37, 664332161)],
  [(55, 240)],
  [(11, 186), (12, -6342), (13, -33177209), (14, -6657436), (15, -886940793), (16, 1883078170917)],
  [(36, -31), (37, 14821503), (38, 228745962304)],
  [(19, 31), (20, -961), (21, 5305888)],
  [(43, -93), (44, 3283584)],
  [(35, 3968), (37, 65011712), (38, -21082392735), (39, 26048870069439)],
  [(55, 31), (56, 56639)],
  [(43, -24273), (44, 420652), (45, 149462012)],
  [(58, 128)],
  [(1, 31), (2, 961), (3, 1)],
  [(11, 23901), (12, -715563), (13, 57245040), (14, 14318373), (15, 1594094874), (16, 361791334560), (17, 2299605272211)],
  [(5, 240)],
  [(22, 128)],
  [(11, -186), (12, -507142), (13, 6886791), (14, 6657436), (15, 302865143), (16, 82696590757), (17, -1308719631872), (18, 31)],
  [(34, -31), (35, 961), (37, 15745024), (38, -118210688), (39, -624131459776), (40, 25439821295165)],
  [(22, 31), (23, 44095)],
  [(43, 93), (44, -144), (45, 208656), (46, 5124628992)],
  [(4, -31), (5, -31), (6, 1)],
  [(19, -31), (20, 961), (21, 123008), (22, -31), (23, 961), (24, 223440135232)],
  [(7, 1)],
  [(28, 240)],
  [(20, 3968), (21, 29791), (23, 3968), (24, -22367397729), (25, 25439821295165)],
  [(43, 24273), (44, 3459), (45, 44292975), (46, 654896681), (47, 3404818198903)],
  [(28, 31), (29, 56639)],
  [(51, 128)],
  [(11, 1922), (12, -65534), (13, 5242720), (14, 2953153), (15, -401123136), (16, -34182216960), (17, 763519495836), (18, 3)],
  [(36, -31), (37, 14821503), (38, -5098958368), (39, -329877411296), (40, -16018471745), (41, 1364383005763)],
  [(22, -31), (23, 961), (24, -5098958368), (25, -322548348640), (26, 1364383005763)],
  [(43, 961), (44, -1488), (45, 2156112), (46, 2243904), (47, -69782872896), (48, 895050176)],
  [(37, 61198464), (38, -459466593), (39, -708520297663), (40, -2353965927808), (41, -360771790080), (42, 1)],
  [(55, 31), (56, -961), (57, 1)],
  [(43, -372), (44, 576), (45, -834624), (46, 661034588), (47, -54194463452), (48, 1604927753), (49, 8643636715691)],
  [(59, 128)],
  [(21, 478113), (24, -21082392735), (25, -748355452477), (26, -360771790080), (27, 1)],
  [(43, 372), (44, 423535), (45, -2425429), (46, 1016013), (47, -3575452845), (48, -1604927753), (49, 2597251336789), (50, 31)],
  [(28, 31), (29, -961), (30, 1)],
  [(52, 128)],
  [(43, 1922), (44, -2976), (45, -21135552), (46, 5411856), (47, 684091279344), (48, 173737268), (49, 1170268137852), (50, -6)],
  [(58, -31), (59, 31), (60, 1)],
  [(51, -31), (52, 31), (53, 1)],
  [(61, 1)]]
def WT : List ℚ := [16, 1 / 128, 1 / 1974144, 1851136 / 15423, 1 / 240, 1 / 240,
  27839 / 120, 352, 1 / 128, 1 / 1974144, 1851136 / 15423, 1 / 13168380,
  1 / 53995277508, 1 / 221164969613280, 1 / 11984073607275, 1 / 55162763362134900, 1 / 16335528081758206555680, 2240 / 116919085225306853749162149,
  470060846864 / 2299605272211, 1 / 128, 1 / 1974144, 1 / 81832710624, 1 / 128, 1 / 5644160,
  11 / 1633648553449393127360, 1 / 5684277110469580987753280, 448 / 6941931968954159663807179, 775758262476288 / 6821915028815, 1 / 240, 1 / 13593360,
  13362720 / 56639, 1 / 240, 1 / 240, 27839 / 120, 1 / 128, 1 / 1974144,
  1 / 128, 1 / 1311487349645184, 1 / 151963299457440858944, 1 / 5958573850965687356427456, 352 / 662678599507500464464962435, 448 / 6941931968954159663807179,
  775758262476288 / 6821915028815, 1 / 10876395, 1 / 44922712704, 1 / 122692767802752, 1 / 109419622842550272, 1 / 69793720218350145583104,
  1 / 47079710749732808, 7 / 2882809051033543499515912, 28203650811840 / 164229097598129, 1 / 128, 1 / 128, 7231 / 64,
  352, 1 / 240, 1 / 13593360, 13362720 / 56639, 1 / 128, 1 / 128,
  7231 / 64, 16]

def fmz (i : ℕ) : ℚ := (fmT.getD i 0 : ℤ)
def fpz (i : ℕ) : ℚ := (fpT.getD i 0 : ℤ)
/-- `1` if the orbital `o` is singly occupied. -/
def mz (o i : ℕ) : ℤ := if i.testBit (2 * o) = i.testBit (2 * o + 1) then 0 else 1
/-- `224 k` in the code. -/
def Kz (i j : ℕ) : ℤ := 31 * (-(Hz 0 2 i j + Hz 2 0 i j + Hz 1 3 i j + Hz 3 1 i j) + (Hz 0 4 i j + Hz 4 0 i j + Hz 1 5 i j + Hz 5 1 i j))
  + if i = j then 24 + 112 * (mz 0 i + mz 1 i + mz 2 i) else 0
/-- The squares: the component `i` of the vector `r`. -/
def ell (r i : ℕ) : ℚ := ((rowT.getD i []).map fun p => if p.1 = r then (p.2 : ℚ) else 0).sum
/-- The sum of the squares, computed along the rows of the table. -/
def cz (i j : ℕ) : ℚ := ((rowT.getD i []).map fun p => (p.2 : ℚ) * (WT.getD p.1 0 * ell p.1 j)).sum

set_option maxRecDepth 100000 in
/-- **The certificate of the gap**: `224 k - 8 (1 - p) = ∑_r W_r ℓ_r ℓ_rᵀ`, all 4096 entries. -/
theorem cert : ∀ i j : Fin 64, (Kz i.val j.val : ℚ) - 8 * ((if i = j then 1 else 0) - (fmz i.val * fmz j.val + fpz i.val * fpz j.val) / 6360) = cz i.val j.val := by decide +kernel
theorem row_lt : ∀ i : Fin 64, ∀ p ∈ rowT.getD i.val [], p.1 < 62 := by decide +kernel
theorem WT_pos : ∀ r : Fin 62, 0 ≤ WT.getD r.val 0 := by decide +kernel
theorem K_fm : ∀ i : Fin 64, ∑ j : Fin 64, (Kz i.val j.val : ℚ) * fmz j.val = 0 := by decide +kernel
theorem K_fp : ∀ i : Fin 64, ∑ j : Fin 64, (Kz i.val j.val : ℚ) * fpz j.val = 0 := by decide +kernel
theorem norm_fm : ∑ i : Fin 64, fmz i.val * fmz i.val = 6360 := by decide +kernel
theorem norm_fp : ∑ i : Fin 64, fpz i.val * fpz i.val = 6360 := by decide +kernel
theorem num_fm : ∀ S : Finset Orb3, fmz (csN S) ≠ 0 → S.card = 2 := by decide +kernel
theorem num_fp : ∀ S : Finset Orb3, fpz (csN S) ≠ 0 → S.card = 4 := by decide +kernel

theorem cz_eq (i j : Fin 64) : cz i.val j.val = ∑ r : Fin 62, WT.getD r.val 0 * (ell r.val i.val * ell r.val j.val) := by
  have key : ∀ (l : List (ℕ × ℤ)) (g : ℕ → ℚ), (∀ p ∈ l, p.1 < 62) → (l.map fun p => (p.2 : ℚ) * g p.1).sum = ∑ r : Fin 62, (l.map fun p => if p.1 = r.val then (p.2 : ℚ) else 0).sum * g r.val := fun l g h => by
    induction l with
    | nil => simp
    | cons p l ih =>
      simp only [List.map_cons, List.sum_cons, add_mul, sum_add_distrib]
      rw [ih fun q hq => h q (List.mem_cons_of_mem _ hq)]; congr 1
      rw [sum_eq_single (⟨p.1, h p List.mem_cons_self⟩ : Fin 62)]
      · simp
      · intro r _ hr; rw [if_neg fun e => hr (Fin.ext e.symm), zero_mul]
      · intro h; exact absurd (mem_univ _) h
  unfold cz
  rw [key _ (fun r => WT.getD r 0 * ell r j.val) (row_lt i)]
  exact sum_congr rfl fun r _ => by unfold ell; ring

/-! ### The block -/
def oT (i : Fin 3) (s : Bool) : Orb3 := toLex (i, s)
/-- The letter `c*_{is} c_{js}`. -/
def hT (i j : Fin 3) (s : Bool) : FreeAlgebra ℝ (Orb3 × Orb3) := FreeAlgebra.ι ℝ ((oT i s, oT j s) : Orb3 × Orb3)
/-- The block operator, `U = 1`, `t = 31/224`, `- E_b = 6/7`. -/
def κT : FreeAlgebra ℝ (Orb3 × Orb3) :=
  -((31 / 224 : ℝ) • ∑ s, (hT 0 1 s + hT 1 0 s)) + (31 / 224 : ℝ) • ∑ s, (hT 0 2 s + hT 2 0 s)
    - ∑ i, (hT i i true - (1 / 2 : ℝ) • 1) * (hT i i false - (1 / 2 : ℝ) • 1) + (6 / 7 : ℝ) • 1
/-- `a_s = 2 c_0s + c_1s + c_2s`. -/
def ωT (τ : Bool) (α : Orb3) : ℝ := if (ofLex α).2 = τ then (if (ofLex α).1 = 0 then 2 else 1) else 0
def f3 (α : Orb3) : Orb3 := toLex (Equiv.swap (1 : Fin 3) 2 (ofLex α).1, (ofLex α).2)
theorem f3f (α : Orb3) : f3 (f3 α) = α := by unfold f3; simp
/-- The mirror image of the block exchanges the orbitals 1 and 2. -/
def RT3 : Matrix Orb3 Orb3 ℝ := Matrix.of fun α β => if β = f3 α then 1 else 0

section rep
variable {m : Type} [Fintype m] [DecidableEq m]
theorem blk_κT (c : Orb3 → Matrix m m ℂ) : blk c κT
    = -((31 / 224 : ℝ) • ∑ s, ((c (oT 0 s))ᴴ * c (oT 1 s) + (c (oT 1 s))ᴴ * c (oT 0 s))) + (31 / 224 : ℝ) • ∑ s, ((c (oT 0 s))ᴴ * c (oT 2 s) + (c (oT 2 s))ᴴ * c (oT 0 s))
      - ∑ i, ((c (oT i true))ᴴ * c (oT i true) - (1 / 2 : ℝ) • 1) * ((c (oT i false))ᴴ * c (oT i false) - (1 / 2 : ℝ) • 1) + (6 / 7 : ℝ) • 1 := by
  unfold κT hT blk
  simp only [map_sub, map_neg, map_add, map_smul, map_sum, map_mul, map_one, FreeAlgebra.lift_ι_apply]
theorem num_commT {c : Orb3 → Matrix m m ℂ} (h : CARf c) {α β : Orb3} (hαβ : α ≠ β) : Commute ((c α)ᴴ * c α) ((c β)ᴴ * c β) := by
  have h1 : c α * (c β)ᴴ = -((c β)ᴴ * c α) := eq_neg_of_add_eq_zero_left (by rw [h.cd, if_neg hαβ])
  have h1' : c β * (c α)ᴴ = -((c α)ᴴ * c β) := eq_neg_of_add_eq_zero_left (by rw [h.cd, if_neg hαβ.symm])
  have h2 : (c α)ᴴ * (c β)ᴴ = -((c β)ᴴ * (c α)ᴴ) := by
    have := congrArg conjTranspose (h.cc β α)
    rwa [conjTranspose_neg, conjTranspose_mul, conjTranspose_mul] at this
  exact Commute.mul_right (comm_of_anti h2 h1) (comm_of_anti (by rw [h1', neg_neg]) (h.cc α β))
theorem oT_ne {i j : Fin 3} {s s' : Bool} (h : ¬(i = j ∧ s = s')) : oT i s ≠ oT j s' := fun e => h ⟨congrArg (fun z => (ofLex z).1) e, congrArg (fun z => (ofLex z).2) e⟩
theorem κT_herm : Herm κT := by
  intro m _ _ c h
  have hn : ∀ i s, ((c (oT i s))ᴴ * c (oT i s) - (1 / 2 : ℝ) • (1 : Matrix m m ℂ))ᴴ = (c (oT i s))ᴴ * c (oT i s) - (1 / 2 : ℝ) • 1 :=
    fun i s => by rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_smul, conjTranspose_one, star_trivial]
  have hh : ∀ i j s, ((c (oT i s))ᴴ * c (oT j s) + (c (oT j s))ᴴ * c (oT i s))ᴴ = (c (oT i s))ᴴ * c (oT j s) + (c (oT j s))ᴴ * c (oT i s) := fun i j s => by
    rw [conjTranspose_add, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_conjTranspose, add_comm]
  rw [blk_κT, conjTranspose_add, conjTranspose_sub, conjTranspose_add, conjTranspose_neg, conjTranspose_smul, conjTranspose_smul, conjTranspose_smul, conjTranspose_sum, conjTranspose_sum,
    conjTranspose_sum, conjTranspose_one, star_trivial, star_trivial]
  simp only [hh, conjTranspose_mul (_ - _), hn]
  congr 2
  exact sum_congr rfl fun i _ => (((num_commT h (oT_ne (i := i) (j := i) (s := true) (s' := false) (by simp))).symm.sub_right ((Commute.one_right _).smul_right _)).sub_left ((Commute.one_left _).smul_left _)).eq
theorem κT_ph : PHsym RT3 κT := by
  intro m _ _ c h
  have e1 : (fun α => ∑ β, (RT3 α β : ℂ) • (c β)ᴴ) = fun α => (c (f3 α))ᴴ := funext fun α => by
    rw [sum_eq_single (f3 α)]
    · simp [RT3]
    · intro β _ hβ; simp [RT3, hβ]
    · intro h; exact absurd (mem_univ _) h
  have g0 : ∀ s, f3 (oT 0 s) = oT 0 s := fun s => by unfold f3 oT; simp [Equiv.swap_apply_of_ne_of_ne]
  have g1 : ∀ s, f3 (oT 1 s) = oT 2 s := fun s => by unfold f3 oT; simp
  have g2 : ∀ s, f3 (oT 2 s) = oT 1 s := fun s => by unfold f3 oT; simp
  have sw : ∀ i j s, i ≠ j → c (oT i s) * (c (oT j s))ᴴ = -((c (oT j s))ᴴ * c (oT i s)) := fun i j s hij =>
    eq_neg_of_add_eq_zero_left (by rw [h.cd, if_neg (oT_ne fun e => hij e.1)])
  have e3 : ∀ i s, c (oT i s) * (c (oT i s))ᴴ - (1 / 2 : ℝ) • (1 : Matrix m m ℂ) = -((c (oT i s))ᴴ * c (oT i s) - (1 / 2 : ℝ) • 1) := fun i s => by
    have h5 := h.cd (oT i s) (oT i s)
    rw [if_pos rfl] at h5
    have h6 : (1 : Matrix m m ℂ) = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • 1 := by rw [← add_smul]; norm_num
    rw [eq_sub_of_add_eq h5]; nth_rewrite 1 [h6]; abel
  rw [e1, blk_κT, blk_κT]
  simp only [conjTranspose_conjTranspose, Fin.sum_univ_three, g0, g1, g2, e3, neg_mul_neg, sw 0 1 _ (by decide), sw 1 0 _ (by decide), sw 0 2 _ (by decide), sw 2 0 _ (by decide)]
  simp only [← neg_add, sum_neg_distrib, smul_neg, neg_neg]
  have a1 : ∀ i j, ∑ s, ((c (oT i s))ᴴ * c (oT j s) + (c (oT j s))ᴴ * c (oT i s)) = ∑ s, ((c (oT j s))ᴴ * c (oT i s) + (c (oT i s))ᴴ * c (oT j s)) := fun i j => sum_congr rfl fun s _ => add_comm _ _
  rw [a1 1 0, a1 2 0]; abel
end rep

theorem RT3_orth : RT3 * RT3ᵀ = 1 := by
  ext α β
  rw [mul_apply, sum_eq_single (f3 α)]
  · by_cases h : α = β
    · subst h; simp [RT3]
    · have h1 : f3 α ≠ f3 β := fun e => h (by rw [← f3f α, e, f3f])
      simp [RT3, h, h1]
  · intro γ _ hγ; simp [RT3, hγ]
  · intro h; exact absurd (mem_univ _) h
theorem ωT_fix (τ : Bool) (β : Orb3) : ∑ α, ωT τ α * RT3 α β = ωT τ β := by
  rw [sum_eq_single (f3 β)]
  · have h2 : RT3 (f3 β) β = 1 := by unfold RT3; rw [of_apply, if_pos (f3f β).symm]
    rw [h2, mul_one]
    obtain ⟨i, s⟩ := β
    show ωT τ (f3 (oT i s)) = ωT τ (oT i s)
    unfold ωT f3 oT; fin_cases i <;> simp [Equiv.swap_apply_of_ne_of_ne]
  · intro γ _ hγ
    have h2 : RT3 γ β = 0 := by unfold RT3; rw [of_apply, if_neg fun e => hγ (by rw [e, f3f])]
    rw [h2, mul_zero]
  · intro h; exact absurd (mem_univ _) h

/-! ### The matrix of the block in the code -/
/-- **`k` in the code**: `k = Kz / 224`. -/
theorem k_code (i j : Fin 64) : kk κT (eS i) (eS j) = ((Kz i.val j.val : ℤ) : ℂ) / 224 := by
  have hn : ∀ o : Fin 3, (((a (oT o true))ᴴ * a (oT o true) - (1 / 2 : ℝ) • 1) * ((a (oT o false))ᴴ * a (oT o false) - (1 / 2 : ℝ) • 1) : Mat Orb3) (eS i) (eS j)
      = if i = j then (1 / 4 - (mz o.val i.val : ℂ) / 2) else 0 := fun o => by
    have e1 : ∀ s : Bool, (((a (oT o s))ᴴ * a (oT o s) - (1 / 2 : ℝ) • 1) : Mat Orb3) = diagonal fun S : Finset Orb3 => (if oT o s ∈ S then (1 : ℂ) else 0) - 1 / 2 := fun s => by
      ext S T; rw [Matrix.sub_apply, hop_ent, Matrix.smul_apply, one_apply, diagonal_apply]
      by_cases hST : S = T
      · subst hST; by_cases hS : oT o s ∈ S
        · simp [hS, ← mul_pow]
        · simp [hS]
      · have : ¬(oT o s ∈ S ∧ oT o s ∈ T ∧ S.erase (oT o s) = T.erase (oT o s)) := fun h => hST (by rw [← insert_erase h.1, h.2.2, insert_erase h.2.1])
        rw [if_neg this, if_neg hST, if_neg hST]; simp
    rw [e1, e1, diagonal_mul_diagonal, diagonal_apply]
    by_cases hij : i = j
    · subst hij; rw [if_pos rfl, if_pos rfl]
      have b1 : oT o true ∈ eS i ↔ i.val.testBit (2 * o.val + 1) = true := mem_scN _ _
      have b2 : oT o false ∈ eS i ↔ i.val.testBit (2 * o.val) = true := mem_scN _ _
      unfold mz
      by_cases c1 : i.val.testBit (2 * o.val) = true <;> by_cases c2 : i.val.testBit (2 * o.val + 1) = true <;> simp only [b1, b2, c1, c2] <;> norm_num
    · rw [if_neg (fun e => hij (eS.injective e)), if_neg hij]
  have hh : ∀ (o o' : Fin 3) (s : Bool), ((a (oT o s))ᴴ * a (oT o' s) : Mat Orb3) (eS i) (eS j) = (Hz (ps (oT o s)) (ps (oT o' s)) i.val j.val : ℂ) := fun o o' s => hop_code _ _ i j
  have p0 : ps (oT 0 false) = 0 := rfl
  have p1 : ps (oT 0 true) = 1 := rfl
  have p2 : ps (oT 1 false) = 2 := rfl
  have p3 : ps (oT 1 true) = 3 := rfl
  have p4 : ps (oT 2 false) = 4 := rfl
  have p5 : ps (oT 2 true) = 5 := rfl
  unfold kk; rw [blk_κT]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply, Fintype.sum_bool, Fin.sum_univ_three, hn, hh, p0, p1, p2, p3, p4, p5, one_apply, EmbeddingLike.apply_eq_iff_eq]
  unfold Kz
  by_cases hij : i = j
  · subst hij; simp only [if_true]; push_cast; simp only [Fin.val_zero, Fin.val_one, Fin.val_two, Complex.real_smul]; push_cast; ring
  · have : i.val ≠ j.val := fun e => hij (Fin.ext e)
    simp only [if_neg hij, if_neg this]; push_cast; simp only [Complex.real_smul]; push_cast; ring

/-- The norm `√6360` of the integer vectors. -/
def nT : ℝ := (√6360)⁻¹
theorem nT_sq : (nT : ℂ) * nT = 1 / 6360 := by
  rw [← Complex.ofReal_mul]; unfold nT
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; norm_num
def v2e : Finset Orb3 → ℂ := (nT : ℂ) • Ve fmz
def v4e : Finset Orb3 → ℂ := (nT : ℂ) • Ve fpz
theorem unit_g {f : ℕ → ℚ} (h : ∑ i : Fin 64, f i.val * f i.val = 6360) : star ((nT : ℂ) • Ve f) ⬝ᵥ ((nT : ℂ) • Ve f) = 1 := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, Ve_dot, h, smul_eq_mul, smul_eq_mul, ← mul_assoc, RCLike.star_def, Complex.conj_ofReal, nT_sq]; push_cast; norm_num
theorem ker_g {f : ℕ → ℚ} (h : ∀ i : Fin 64, ∑ j : Fin 64, (Kz i.val j.val : ℚ) * f j.val = 0) : kk κT *ᵥ ((nT : ℂ) • Ve f) = 0 := by
  rw [mulVec_smul]
  have : kk κT *ᵥ Ve f = 0 := by
    funext S; obtain ⟨i, rfl⟩ := eS.surjective S
    simp only [mulVec, dotProduct, Pi.zero_apply]; rw [sum_eS]
    simp only [k_code, Ve_eS]
    have h1 := congrArg (fun q : ℚ => (q : ℂ) / 224) (h i)
    push_cast at h1
    rw [zero_div, sum_div] at h1; rw [← h1]
    exact sum_congr rfl fun j _ => by ring
  rw [this, smul_zero]
theorem kb_g (f : ℕ → ℚ) (i j : Fin 64) : kb ((nT : ℂ) • Ve f) ((nT : ℂ) • Ve f) (eS i) (eS j) = ((f i.val * f j.val / 6360 : ℚ) : ℂ) := by
  simp only [kb, vecMulVec_apply, Pi.smul_apply, Pi.star_apply, Ve_eS, smul_eq_mul, star_mul', RCLike.star_def, Complex.conj_ofReal]
  have e : conj ((f j.val : ℚ) : ℂ) = ((f j.val : ℚ) : ℂ) := by simp
  rw [e]; push_cast; linear_combination ((f i.val : ℂ) * (f j.val : ℂ)) * nT_sq
/-- **The gap of the block**: `k ≥ (1/28)(1 - p)`. -/
theorem gapT : ((1 / 28 : ℝ) : ℂ) • (1 - (kb v2e v2e + kb v4e v4e)) ≤ kk κT := by
  have h1 : kk κT - ((1 / 28 : ℝ) : ℂ) • (1 - (kb v2e v2e + kb v4e v4e)) = ∑ r : Fin 62, ((WT.getD r.val 0 / 224 : ℚ) : ℂ) • kb (Ve (ell r.val)) (Ve (ell r.val)) := by
    ext S T
    obtain ⟨i, rfl⟩ := eS.surjective S; obtain ⟨j, rfl⟩ := eS.surjective T
    have hc := congrArg (fun q : ℚ => (q : ℂ) / 224) (cert i j)
    rw [cz_eq] at hc
    rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, k_code, Matrix.sum_apply]
    unfold v2e v4e
    rw [kb_g, kb_g, one_apply]
    simp only [EmbeddingLike.apply_eq_iff_eq, Matrix.smul_apply, kb, vecMulVec_apply, Pi.star_apply, Ve_eS, RCLike.star_def, map_ratCast, smul_eq_mul]
    push_cast at hc ⊢
    have hi : (((if i = j then (1 : ℚ) else 0 : ℚ)) : ℂ) = if i = j then 1 else 0 := by split_ifs <;> simp
    rw [sum_div, hi] at hc
    calc _ = ((Kz i.val j.val : ℂ) - 8 * ((if i = j then 1 else 0) - ((fmz i.val : ℂ) * fmz j.val + fpz i.val * fpz j.val) / 6360)) / 224 := by ring
      _ = _ := by rw [hc]; exact sum_congr rfl fun r _ => by ring
  refine Matrix.le_iff.2 ?_
  rw [h1]
  refine Matrix.posSemidef_sum _ fun r _ => ?_
  refine (Matrix.posSemidef_vecMulVec_self_star _).smul ?_
  have h2 : (0 : ℚ) ≤ WT.getD r.val 0 / 224 := div_nonneg (WT_pos r) (by norm_num)
  have h3 : (0 : ℝ) ≤ ((WT.getD r.val 0 / 224 : ℚ) : ℝ) := by exact_mod_cast h2
  have h4 : ((WT.getD r.val 0 / 224 : ℚ) : ℂ) = (((WT.getD r.val 0 / 224 : ℚ) : ℝ) : ℂ) := by push_cast <;> rfl
  rw [h4]; exact Complex.zero_le_real.2 h3
end EF

#print axioms EF.gapT
#print axioms EF.κT_ph
