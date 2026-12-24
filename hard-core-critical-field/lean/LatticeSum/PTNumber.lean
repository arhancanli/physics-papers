/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PTGap
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The number `0.295`

`green n ≤ 0.295` for tori of side `2 n ≥ 30000` (`green_bound`); the limit is about `0.2527`. The part in the namespace `Potts.LS` is a copy of
<https://github.com/arhancanli/physics-papers/blob/main/bose-hubbard-two-phases/lean/BoseHubbard/LatticeSum.lean>; the torus is called `Tr L` here, and its
definition and that of `eps` stand in this file.
Far from `0` the momenta are sorted into `48³` blocks, `eps` is replaced by a rational lower bound at the corner of the block next to `0`, and the sum of
the `48³` integers obtained in this way is evaluated by the kernel. Near `0` the momenta are counted in cubic shells.
-/

namespace Potts.LS
open Finset

/-- The torus with side `L`. -/
abbrev Tr (L : ℕ) := Fin 3 → ZMod L
/-- `ε_p = 2 ∑_j (1 - cos p_j)`. -/
noncomputable def eps {L : ℕ} (p : Tr L) : ℝ := 2 * ∑ j, (1 - Real.cos (2 * Real.pi * (p j).val / L))

section one
variable {L : ℕ} [NeZero L]

/-- Distance of `k` to `0` in `ℤ/L`. -/
def dz (k : ZMod L) : ℕ := k.valMinAbs.natAbs
/-- `ε` in one dimension. -/
noncomputable def ep1 (k : ZMod L) : ℝ := 2 - 2 * Real.cos (2 * Real.pi * k.val / L)

theorem rd_le (k : ZMod L) : 2 * dz k ≤ L := by have := k.natAbs_valMinAbs_le; rw [dz]; omega
omit [NeZero L] in
theorem Lpos [NeZero L] : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L

theorem e1_rd (k : ZMod L) : ep1 k = 2 - 2 * Real.cos (2 * Real.pi * dz k / L) := by
  have hL : (L : ℝ) ≠ 0 := Lpos.ne'
  rw [ep1, dz, ZMod.valMinAbs_natAbs_eq_min]
  rcases min_choice k.val (L - k.val) with h | h
  · rw [h]
  · rw [h, Nat.cast_sub k.val_lt.le, show 2 * Real.pi * ((L : ℝ) - k.val) / L = 2 * Real.pi - 2 * Real.pi * k.val / L by field_simp,
      Real.cos_two_pi_sub]

theorem e1_ge (k : ZMod L) : 16 * (dz k : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ ep1 k := by
  have hL : (0 : ℝ) < L := Lpos
  have hp := Real.pi_pos
  have h1 : (2 : ℝ) * dz k ≤ L := by exact_mod_cast rd_le k
  have hx : 0 ≤ Real.pi * dz k / L := by positivity
  have hx' : Real.pi * dz k / L ≤ Real.pi / 2 := by rw [div_le_iff₀ hL]; nlinarith
  have h2 := Real.mul_le_sin hx hx'
  have h3 : 2 / Real.pi * (Real.pi * dz k / L) = 2 * dz k / L := by field_simp
  have h4 : Real.cos (2 * Real.pi * dz k / L) = 1 - 2 * Real.sin (Real.pi * dz k / L) ^ 2 := by
    rw [show 2 * Real.pi * dz k / L = 2 * (Real.pi * dz k / L) by ring, Real.cos_two_mul, Real.cos_sq']; ring
  rw [e1_rd, h4]; rw [h3] at h2
  have h5 : 0 ≤ 2 * (dz k : ℝ) / L := by positivity
  have h6 := mul_self_le_mul_self h5 h2
  have h7 : 16 * (dz k : ℝ) ^ 2 / (L : ℝ) ^ 2 = 4 * ((2 * dz k / L) * (2 * dz k / L)) := by field_simp; ring
  rw [h7]; nlinarith

theorem cos_node {a y : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ y) (h2 : y ≤ Real.pi / 4) :
    4 - 4 * (2 * (1 - a ^ 2 / 2 + 5 * a ^ 4 / 96) ^ 2 - 1) ^ 2 ≤ 2 - 2 * Real.cos (4 * y) := by
  have hp := Real.pi_pos
  have hp4 := Real.pi_le_four
  have c0 : 0 ≤ Real.cos y := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have c1 : Real.cos y ≤ 1 - a ^ 2 / 2 + 5 * a ^ 4 / 96 := by
    have h := Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) h1
    have h' := abs_le.mp (Real.cos_bound (x := a) (by rw [abs_of_nonneg h0]; linarith))
    rw [abs_of_nonneg h0] at h'; linarith [h'.2]
  have c2 : 0 ≤ Real.cos (2 * y) := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
  have c5 : Real.cos (2 * y) ≤ 2 * (1 - a ^ 2 / 2 + 5 * a ^ 4 / 96) ^ 2 - 1 := by
    rw [Real.cos_two_mul]; have := pow_le_pow_left₀ c0 c1 2; linarith
  have c6 := pow_le_pow_left₀ c2 c5 2
  have c4 : Real.cos (4 * y) = 2 * Real.cos (2 * y) ^ 2 - 1 := by rw [← Real.cos_two_mul]; congr 1; ring
  rw [c4]; linarith

/-- Lower bounds of `10000 (2 - 2 cos(π i/48))`. -/
def TT : List ℕ := [0, 42, 171, 384, 681, 1061, 1522, 2061, 2678, 3368, 4130, 4959, 5853, 6806, 7816, 8877, 9986, 11137, 12325, 13546,
  14793, 16063, 17348, 18644, 19946, 21247, 22542, 23825, 25092, 26337, 27554, 28739, 29886, 30990, 32048, 33055, 34006, 34898, 35728,
  36491, 37185, 37807, 38355, 38826, 39220, 39535, 39769, 39922]

theorem TT_ok : ∀ i : Fin 48, ((TT.getD i 0 : ℕ) : ℚ) / 10000 ≤ 4 - 4 * (2 * (1 - (31415 / 1920000 * (i : ℕ)) ^ 2 / 2
    + 5 * (31415 / 1920000 * (i : ℕ)) ^ 4 / 96) ^ 2 - 1) ^ 2 := by decide +kernel
theorem TT_pos : ∀ i : Fin 48, i ≠ 0 → 0 < TT.getD i 0 := by decide +kernel

theorem TT_len : TT.length = 48 := by decide +kernel
/-- Sum over a list by the bare recursor (fast in the kernel). -/
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun a _ ih => f a + ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
/-- The numerical certificate: a sum of `48³` integers, evaluated in the kernel. -/
theorem SN_le' : lsum (fun a => lsum (fun b => lsum (fun c => 1000000000000 / (a + b + c) + 1) TT) TT) TT ≤ 3027250689623 := by
  decide +kernel
theorem SN_le : (TT.map fun a => (TT.map fun b => (TT.map fun c => 1000000000000 / (a + b + c) + 1).sum).sum).sum ≤ 3027250689623 := by
  have h := SN_le'
  simp only [lsum_eq] at h
  exact h
attribute [irreducible] TT

theorem e1_block (k : ZMod L) (i : Fin 48) (h : (i : ℕ) * L ≤ 96 * dz k) : ((TT.getD i 0 : ℕ) : ℝ) / 10000 ≤ ep1 k := by
  have hL : (0 : ℝ) < L := Lpos
  have h1 : (2 : ℝ) * dz k ≤ L := by exact_mod_cast rd_le k
  have h2 : ((i : ℕ) : ℝ) * L ≤ 96 * dz k := by exact_mod_cast h
  have h3 : 31415 / 1920000 * ((i : ℕ) : ℝ) ≤ Real.pi * dz k / (2 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have := Real.pi_gt_d4
    have h5 : (0 : ℝ) ≤ dz k := Nat.cast_nonneg _
    nlinarith
  have h4 : Real.pi * dz k / (2 * L) ≤ Real.pi / 4 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  have h5 := cos_node (by positivity) h3 h4
  have h6 := (Rat.cast_le (K := ℝ)).mpr (TT_ok i)
  push_cast at h6
  rw [e1_rd, show 2 * Real.pi * dz k / L = 4 * (Real.pi * dz k / (2 * L)) by field_simp; ring]
  exact h6.trans h5

theorem card_rd (S : Finset ℕ) : #(univ.filter fun k : ZMod L => dz k ∈ S) ≤ 2 * #S := by
  classical
  calc _ ≤ #(S.image (fun n : ℕ => (n : ℤ)) ∪ S.image (fun n : ℕ => -(n : ℤ))) := by
        refine card_le_card_of_injOn ZMod.valMinAbs (fun k hk => ?_) (ZMod.injective_valMinAbs.injOn)
        have hk' : k.valMinAbs.natAbs ∈ S := (mem_filter.mp hk).2
        rcases Int.natAbs_eq k.valMinAbs with h | h
        · exact mem_coe.mpr (mem_union_left _ (mem_image.mpr ⟨_, hk', h.symm⟩))
        · exact mem_coe.mpr (mem_union_right _ (mem_image.mpr ⟨_, hk', h.symm⟩))
    _ ≤ _ := card_union_le _ _
    _ ≤ #S + #S := add_le_add card_image_le card_image_le
    _ = 2 * #S := by ring

/-- The block of `k`: `⌊96 dz k / L⌋`, at most 47. -/
def blk (k : ZMod L) : Fin 48 := ⟨min (96 * dz k / L) 47, by omega⟩
theorem bl_spec (k : ZMod L) : (blk k : ℕ) * L ≤ 96 * dz k ∧ 96 * dz k ≤ (blk k : ℕ) * L + L := by
  have hL := NeZero.pos L
  have h1 := rd_le k
  have h2 := Nat.div_mul_le_self (96 * dz k) L
  have h3 := Nat.lt_div_mul_add (a := 96 * dz k) hL
  show min (96 * dz k / L) 47 * L ≤ _ ∧ _ ≤ min (96 * dz k / L) 47 * L + L
  rcases le_total (96 * dz k / L) 47 with h | h
  · rw [min_eq_left h]; exact ⟨h2, h3.le⟩
  · rw [min_eq_right h]; exact ⟨(Nat.mul_le_mul_right L h).trans h2, by omega⟩

theorem card_bl (i : Fin 48) : #(univ.filter fun k : ZMod L => blk k = i) ≤ 2 * (L / 96 + 1) := by
  have h : (univ.filter fun k : ZMod L => blk k = i)
      ⊆ univ.filter fun k => dz k ∈ Icc (((i : ℕ) * L + 95) / 96) (((i : ℕ) * L + 95) / 96 + L / 96) := by
    intro k hk
    rw [mem_filter] at hk ⊢
    obtain ⟨h1, h2⟩ := bl_spec k
    rw [hk.2] at h1 h2
    refine ⟨mem_univ _, mem_Icc.mpr ?_⟩
    generalize (i : ℕ) * L = z at *
    constructor <;> omega
  refine (card_le_card h).trans ((card_rd _).trans ?_)
  rw [Nat.card_Icc]; omega

theorem card_ball {r : ℕ} (h : 2 * r + 1 ≤ L) : #(univ.filter fun k : ZMod L => dz k ≤ r) = 2 * r + 1 := by
  have hval : ∀ z : ℤ, -r ≤ z ∧ z ≤ r → ((z : ZMod L)).valMinAbs = z := fun z hz =>
    (ZMod.valMinAbs_spec _ _).mpr ⟨rfl, by rw [Set.mem_Ioc]; constructor <;> omega⟩
  have : #(univ.filter fun k : ZMod L => dz k ≤ r) = #(Icc (-(r : ℤ)) r) := by
    refine card_nbij' (fun k => k.valMinAbs) (fun z => (z : ZMod L)) ?_ ?_ ?_ ?_
    · intro k hk
      have := (mem_filter.mp (mem_coe.mp hk)).2
      rw [dz] at this
      exact mem_coe.mpr (mem_Icc.mpr (show -(r : ℤ) ≤ k.valMinAbs ∧ k.valMinAbs ≤ r by constructor <;> omega))
    · intro z hz
      have hz' := mem_Icc.mp (mem_coe.mp hz)
      refine mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, ?_⟩)
      rw [dz, hval z hz']; omega
    · intro k _; exact ZMod.coe_valMinAbs k
    · intro z hz; exact hval z (mem_Icc.mp (mem_coe.mp hz))
  rw [this, Int.card_Icc]; omega
end one

section three
variable {L : ℕ} [NeZero L]
theorem eps_e1 (p : Tr L) : eps p = ep1 (p 0) + ep1 (p 1) + ep1 (p 2) := by
  rw [eps, Fin.sum_univ_three]; simp only [ep1]; ring

/-- Largest distance of the three components to `0`. -/
def mxd (p : Tr L) : ℕ := max (dz (p 0)) (max (dz (p 1)) (dz (p 2)))
theorem mx_le (p : Tr L) (r : ℕ) : mxd p ≤ r ↔ ∀ j, dz (p j) ≤ r := by
  rw [mxd, max_le_iff, max_le_iff, Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
theorem card_mx {r : ℕ} (h : 2 * r + 1 ≤ L) : #(univ.filter fun p : Tr L => mxd p ≤ r) = (2 * r + 1) ^ 3 := by
  have : (univ.filter fun p : Tr L => mxd p ≤ r) = Fintype.piFinset fun _ : Fin 3 => univ.filter fun k : ZMod L => dz k ≤ r := by
    ext p; rw [mem_filter, Fintype.mem_piFinset, mx_le]; simp
  rw [this, Fintype.card_piFinset_const, card_ball h]

theorem shell {n : ℕ} (h : 2 * n + 1 ≤ L) : ∑ p ∈ univ.filter (fun p : Tr L => mxd p ≤ n), 1 / (mxd p : ℝ) ^ 2 ≤ 26 * (n : ℝ) := by
  induction n with
  | zero =>
    refine (sum_eq_zero fun p hp => ?_).le.trans (by simp)
    have : mxd p = 0 := by simpa using hp
    simp [this]
  | succ n ih =>
    have h1 : (univ.filter fun p : Tr L => mxd p ≤ n + 1) = univ.filter (fun p => mxd p ≤ n) ∪ univ.filter (fun p => mxd p = n + 1) := by
      ext p; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
    have hd : Disjoint (univ.filter fun p : Tr L => mxd p ≤ n) (univ.filter fun p => mxd p = n + 1) :=
      disjoint_filter.mpr fun p _ a b => by omega
    have h2 : (#(univ.filter fun p : Tr L => mxd p = n + 1) : ℝ) = (2 * ((n : ℝ) + 1) + 1) ^ 3 - (2 * n + 1) ^ 3 := by
      have a1 := card_mx (L := L) h
      have a2 := card_mx (L := L) (r := n) (by omega)
      rw [h1, card_union_of_disjoint hd, a2] at a1
      have a3 : (((2 * n + 1) ^ 3 + #(univ.filter fun p : Tr L => mxd p = n + 1) : ℕ) : ℝ) = (((2 * (n + 1) + 1) ^ 3 : ℕ) : ℝ) := by rw [a1]
      push_cast at a3; linarith
    have h3 : ∑ p ∈ univ.filter (fun p : Tr L => mxd p = n + 1), 1 / (mxd p : ℝ) ^ 2
        = #(univ.filter fun p : Tr L => mxd p = n + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by
      rw [sum_congr rfl (g := fun _ => 1 / ((n : ℝ) + 1) ^ 2) fun p hp => by rw [(mem_filter.mp hp).2]; push_cast; rfl,
        sum_const, nsmul_eq_mul]
    have h4 : (#(univ.filter fun p : Tr L => mxd p = n + 1) : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) ≤ 26 := by
      rw [h2, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
    have h5 := ih (by omega)
    rw [h1, sum_union hd, h3]; push_cast; linarith

theorem eps_mx (p : Tr L) : 16 * (mxd p : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ eps p := by
  have h0 : ∀ k : ZMod L, 0 ≤ ep1 k := fun k => le_trans (by positivity) (e1_ge k)
  have h1 := e1_ge (p 0); have h2 := e1_ge (p 1); have h3 := e1_ge (p 2)
  have p0 := h0 (p 0); have p1 := h0 (p 1); have p2 := h0 (p 2)
  rw [eps_e1, mxd]
  rcases max_choice (dz (p 0)) (max (dz (p 1)) (dz (p 2))) with h | h
  · rw [h]; linarith
  · rcases max_choice (dz (p 1)) (dz (p 2)) with h' | h'
    · rw [h, h']; linarith
    · rw [h, h']; linarith

/-- Every `q ≠ 0` has `ε_q ≥ 16/L²`. -/
theorem mx_pos {q : Tr L} (hq : q ≠ 0) : 1 ≤ mxd q := by
  by_contra h
  have h1 := (mx_le q 0).mp (by omega)
  exact hq (funext fun j => (ZMod.valMinAbs_eq_zero _).mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h1 j))))
theorem eps_low {q : Tr L} (hq : q ≠ 0) : 16 / (L : ℝ) ^ 2 ≤ eps q := by
  have h1 : (1 : ℝ) ≤ mxd q := by exact_mod_cast mx_pos hq
  refine le_trans ?_ (eps_mx q)
  have hL : (0 : ℝ) < L := Lpos
  rw [div_le_div_iff_of_pos_right (by positivity)]; nlinarith

/-- The value on a block. -/
noncomputable def gT (b : Fin 3 → Fin 48) : ℝ := 10000 / (((TT.getD (b 0) 0 + TT.getD (b 1) 0 + TT.getD (b 2) 0 : ℕ)) : ℝ)
theorem gT_nonneg (b : Fin 3 → Fin 48) : 0 ≤ gT b := by unfold gT; positivity

theorem sum_bl : ∑ p : Tr L, gT (fun j => blk (p j)) ≤ ((2 * (L / 96 + 1) : ℕ) : ℝ) ^ 3 * ∑ b, gT b := by
  rw [← Finset.sum_fiberwise univ (fun p : Tr L => fun j => blk (p j)), mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_congr rfl (g := fun _ => gT b) (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (gT_nonneg b)
  have h2 : (univ.filter fun p : Tr L => (fun j => blk (p j)) = b) = Fintype.piFinset fun j => univ.filter fun k : ZMod L => blk k = b j := by
    ext p; simp [funext_iff]
  rw [h2, Fintype.card_piFinset]
  have h3 := prod_le_pow_card univ (fun j : Fin 3 => #(univ.filter fun k : ZMod L => blk k = b j)) _ fun j _ => card_bl (b j)
  rw [card_univ, Fintype.card_fin] at h3
  exact_mod_cast h3

theorem sum_three {M : Type*} [AddCommMonoid M] (f : Fin 48 → Fin 48 → Fin 48 → M) :
    ∑ b : Fin 3 → Fin 48, f (b 0) (b 1) (b 2) = ∑ i, ∑ j, ∑ k, f i j k := by
  let e : (Fin 3 → Fin 48) ≃ Fin 48 × Fin 48 × Fin 48 := ⟨fun b => (b 0, b 1, b 2), fun t => ![t.1, t.2.1, t.2.2],
    fun b => by funext j; fin_cases j <;> rfl, fun t => rfl⟩
  refine (Fintype.sum_equiv e _ (fun t => f t.1 t.2.1 t.2.2) (fun b => rfl)).trans ?_
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun i _ => Fintype.sum_prod_type _

theorem list_sum' (l : List ℕ) (n : ℕ) (h : l.length = n) (f : ℕ → ℕ) : ∑ i : Fin n, f (l.getD i 0) = (l.map f).sum := by
  subst h
  rw [← Fin.sum_univ_fun_getElem l f]
  exact sum_congr rfl fun i _ => congrArg f (List.getElem_eq_getD (h := i.2) 0).symm
theorem list_sum (f : ℕ → ℕ) : ∑ i : Fin 48, f (TT.getD i 0) = (TT.map f).sum := list_sum' TT 48 TT_len f

theorem gT_sum : ∑ b, gT b ≤ 3027250689623 / 100000000 := by
  have h1 : ∀ b : Fin 3 → Fin 48, gT b ≤ ((1000000000000 / (TT.getD (b 0) 0 + TT.getD (b 1) 0 + TT.getD (b 2) 0) + 1 : ℕ) : ℝ) / 100000000 := fun b => by
    rw [gT]
    generalize TT.getD (b 0) 0 + TT.getD (b 1) 0 + TT.getD (b 2) 0 = n
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; norm_num
    · have h2 := Nat.lt_div_mul_add (a := 1000000000000) h
      have h3 : (1000000000000 : ℝ) ≤ ((1000000000000 / n + 1 : ℕ) : ℝ) * n := by
        have : 1000000000000 ≤ (1000000000000 / n + 1) * n := by rw [add_mul, one_mul]; exact h2.le
        exact_mod_cast this
      have hn : (0 : ℝ) < n := by exact_mod_cast h
      rw [div_le_div_iff₀ hn (by norm_num)]; linarith
  have h3 : ∀ n : ℕ, n ≤ 3027250689623 → (n : ℝ) / 100000000 ≤ 3027250689623 / 100000000 := fun n hn => by
    have : (n : ℝ) ≤ 3027250689623 := by exact_mod_cast hn
    linarith
  refine (sum_le_sum fun b _ => h1 b).trans ?_
  rw [← sum_div, ← Nat.cast_sum,
    sum_three fun i j k => 1000000000000 / (TT.getD i 0 + TT.getD j 0 + TT.getD k 0) + 1]
  have h2 : ∑ i : Fin 48, ∑ j : Fin 48, ∑ k : Fin 48, (1000000000000 / (TT.getD i 0 + TT.getD j 0 + TT.getD k 0) + 1)
      = (TT.map fun a => (TT.map fun b => (TT.map fun c => 1000000000000 / (a + b + c) + 1).sum).sum).sum := by
    rw [← list_sum fun a => (TT.map fun b => (TT.map fun c => 1000000000000 / (a + b + c) + 1).sum).sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← list_sum fun b => (TT.map fun c => 1000000000000 / (TT.getD i 0 + b + c) + 1).sum]
    refine sum_congr rfl fun j _ => ?_
    rw [← list_sum fun c => 1000000000000 / (TT.getD i 0 + TT.getD j 0 + c) + 1]
  rw [h2]
  exact h3 _ SN_le

/-- One momentum: either the block value or the shell value. -/
theorem inv_eps_le {q : Tr L} (hq : q ≠ 0) :
    1 / eps q ≤ gT (fun j => blk (q j)) + if mxd q ≤ L / 96 then (L : ℝ) ^ 2 / 16 * (1 / (mxd q : ℝ) ^ 2) else 0 := by
  have hL : (0 : ℝ) < L := Lpos
  by_cases h : ∀ j, blk (q j) = 0
  · have h1 : mxd q ≤ L / 96 := (mx_le q _).mpr fun j => by
      have := (bl_spec (q j)).2; rw [h j] at this
      simp only [Fin.val_zero, zero_mul, zero_add] at this; omega
    have h2 : (1 : ℝ) ≤ mxd q := by exact_mod_cast mx_pos hq
    have h3 := eps_mx q
    have h4 : (0 : ℝ) < 16 * (mxd q : ℝ) ^ 2 / (L : ℝ) ^ 2 := by positivity
    have h5 := one_div_le_one_div_of_le h4 h3
    have h6 : 1 / (16 * (mxd q : ℝ) ^ 2 / (L : ℝ) ^ 2) = (L : ℝ) ^ 2 / 16 * (1 / (mxd q : ℝ) ^ 2) := by field_simp
    rw [if_pos h1, ← h6]; linarith [gT_nonneg fun j => blk (q j)]
  · have h1 : ∀ j, ((TT.getD (blk (q j)) 0 : ℕ) : ℝ) / 10000 ≤ ep1 (q j) := fun j => e1_block _ _ (bl_spec (q j)).1
    have h2 : 0 < TT.getD (blk (q 0)) 0 + TT.getD (blk (q 1)) 0 + TT.getD (blk (q 2)) 0 := by
      push Not at h
      obtain ⟨j, hj⟩ := h
      have := TT_pos _ hj
      fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at this <;> omega
    have h3 : (0 : ℝ) < ((TT.getD (blk (q 0)) 0 + TT.getD (blk (q 1)) 0 + TT.getD (blk (q 2)) 0 : ℕ) : ℝ) := by exact_mod_cast h2
    have h4 : ((TT.getD (blk (q 0)) 0 + TT.getD (blk (q 1)) 0 + TT.getD (blk (q 2)) 0 : ℕ) : ℝ) / 10000 ≤ eps q := by
      rw [eps_e1]; push_cast; have a := h1 0; have b := h1 1; have c := h1 2; linarith
    have h5 := one_div_le_one_div_of_le (div_pos h3 (by norm_num)) h4
    rw [one_div_div] at h5
    have h6 : (0 : ℝ) ≤ if mxd q ≤ L / 96 then (L : ℝ) ^ 2 / 16 * (1 / (mxd q : ℝ) ^ 2) else 0 := by split_ifs <;> positivity
    exact h5.trans (le_add_of_nonneg_right h6)

/-- **The lattice Green's function at `0`**: `L^{-3} ∑_{q ≠ 0} 1/ε_q ≤ 0.295` for `L ≥ 30000`. -/
theorem green_le (hL : 30000 ≤ L) : ∑ q ∈ univ.erase (0 : Tr L), 1 / eps q ≤ 295 / 1000 * (L : ℝ) ^ 3 := by
  have hL' : (30000 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := Lpos
  have hf : ((L / 96 : ℕ) : ℝ) ≤ L / 96 := by have := Nat.cast_div_le (α := ℝ) (m := L) (n := 96); simpa using this
  have hn : (0 : ℝ) ≤ ((L / 96 : ℕ) : ℝ) := Nat.cast_nonneg _
  have h1 := shell (L := L) (n := L / 96) (by omega)
  have h2 : ∑ q ∈ univ.erase (0 : Tr L), 1 / eps q ≤ ∑ q : Tr L, (gT (fun j => blk (q j))
      + if mxd q ≤ L / 96 then (L : ℝ) ^ 2 / 16 * (1 / (mxd q : ℝ) ^ 2) else 0) := by
    refine (sum_le_sum fun q hq => inv_eps_le (ne_of_mem_erase hq)).trans ?_
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun q _ _ => add_nonneg (gT_nonneg _) ?_
    split_ifs <;> positivity
  rw [sum_add_distrib, ← sum_filter, ← mul_sum] at h2
  have h3 := (sum_bl (L := L)).trans (mul_le_mul_of_nonneg_left gT_sum (by positivity))
  have h4 : ((2 * (L / 96 + 1) : ℕ) : ℝ) ≤ 209 / 10000 * L := by push_cast; linarith
  have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 3
  have h6 : (L : ℝ) ^ 2 / 16 * ∑ p ∈ univ.filter (fun p : Tr L => mxd p ≤ L / 96), 1 / (mxd p : ℝ) ^ 2 ≤ (L : ℝ) ^ 2 / 16 * (26 * (L / 96)) :=
    mul_le_mul_of_nonneg_left (h1.trans (by linarith)) (by positivity)
  have h7 : 0 < (L : ℝ) ^ 3 := by positivity
  have h8 : (209 / 10000 * (L : ℝ)) ^ 3 = (209 / 10000) ^ 3 * (L : ℝ) ^ 3 := mul_pow _ _ _
  have h9 : (L : ℝ) ^ 2 / 16 * (26 * (L / 96)) = 26 / 1536 * (L : ℝ) ^ 3 := by ring
  rw [h8] at h5; rw [h9] at h6
  nlinarith
end three
end Potts.LS

namespace Potts
open Finset

theorem chr_re {d n : ℕ} [NeZero n] (p : Tor d n) (j : Fin d) :
    (chr p (Pi.single j 1)).re = Real.cos (2 * Real.pi * (p j).val / (2 * n : ℕ)) := by
  have h : (p j) = (((p j).val : ℤ) : ZMod (2 * n)) := by push_cast; exact (ZMod.natCast_zmod_val _).symm
  rw [chr_ev]
  conv_lhs => rw [h, ZMod.stdAddChar_coe]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * (((p j).val : ℤ) : ℂ) / ((2 * n : ℕ) : ℂ))
      = ((2 * Real.pi * (p j).val / (2 * n : ℕ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]

theorem eps_LS {n : ℕ} [NeZero n] (p : Tor 3 n) : eps p = LS.eps p := by
  rw [eps, LS.eps, mul_sum]; exact sum_congr rfl fun j _ => by rw [chr_re]; ring

/-- `G(0) ≤ 0.295` on all tori of side `2 n ≥ 30000`. -/
theorem green_bound {n : ℕ} [NeZero n] (hn : 15000 ≤ n) : green n ≤ 295 / 1000 := by
  have h := LS.green_le (L := 2 * n) (by omega)
  have hV := Vo_pos (d := 3) (n := n)
  have h2 : ∑ q ∈ univ.erase (0 : Tor 3 n), 1 / eps q ≤ 295 / 1000 * Vo 3 n := by
    rw [Vo_three]; simp only [eps_LS]; exact h
  rw [green, inv_mul_le_iff₀ hV]; linarith

end Potts
