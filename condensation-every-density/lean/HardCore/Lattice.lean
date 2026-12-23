/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Modes

/-!
# Lattice sums, first part: distances, tables and shells

The lemmas up to `mx_pos` are those of `LatticeSum.lean` in the folder `bose-hubbard-two-phases/lean` of the same author. `node`: the table `TT` bounds `2 - 2 cos` from below.
`fact1`, `fact2`: lower bounds of `1 - cos θ` and `sin² θ` on the blocks. `shell1`: the sum of `1/|p|` over a cube.
-/

namespace BoseHubbard
open Finset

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
/-- Sum over a list by the bare recursor (fast in the kernel). -/
noncomputable def lsum (f : ℕ → ℕ) (l : List ℕ) : ℕ := @List.rec ℕ (fun _ => ℕ) 0 (fun a _ ih => f a + ih) l
theorem lsum_eq (f : ℕ → ℕ) (l : List ℕ) : lsum f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl
attribute [irreducible] TT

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
theorem eps_e1 (p : Tor 3 L) : eps p = ep1 (p 0) + ep1 (p 1) + ep1 (p 2) := by
  rw [eps, Fin.sum_univ_three]; simp only [ep1]; ring

/-- Largest distance of the three components to `0`. -/
def mxd (p : Tor 3 L) : ℕ := max (dz (p 0)) (max (dz (p 1)) (dz (p 2)))
theorem mx_le (p : Tor 3 L) (r : ℕ) : mxd p ≤ r ↔ ∀ j, dz (p j) ≤ r := by
  rw [mxd, max_le_iff, max_le_iff, Fin.forall_fin_succ, Fin.forall_fin_two]; rfl
theorem card_mx {r : ℕ} (h : 2 * r + 1 ≤ L) : #(univ.filter fun p : Tor 3 L => mxd p ≤ r) = (2 * r + 1) ^ 3 := by
  have : (univ.filter fun p : Tor 3 L => mxd p ≤ r) = Fintype.piFinset fun _ : Fin 3 => univ.filter fun k : ZMod L => dz k ≤ r := by
    ext p; rw [mem_filter, Fintype.mem_piFinset, mx_le]; simp
  rw [this, Fintype.card_piFinset_const, card_ball h]

theorem eps_mx (p : Tor 3 L) : 16 * (mxd p : ℝ) ^ 2 / (L : ℝ) ^ 2 ≤ eps p := by
  have h0 : ∀ k : ZMod L, 0 ≤ ep1 k := fun k => le_trans (by positivity) (e1_ge k)
  have h1 := e1_ge (p 0); have h2 := e1_ge (p 1); have h3 := e1_ge (p 2)
  have p0 := h0 (p 0); have p1 := h0 (p 1); have p2 := h0 (p 2)
  rw [eps_e1, mxd]
  rcases max_choice (dz (p 0)) (max (dz (p 1)) (dz (p 2))) with h | h
  · rw [h]; linarith
  · rcases max_choice (dz (p 1)) (dz (p 2)) with h' | h'
    · rw [h, h']; linarith
    · rw [h, h']; linarith

theorem mx_pos {q : Tor 3 L} (hq : q ≠ 0) : 1 ≤ mxd q := by
  by_contra h
  have h1 := (mx_le q 0).mp (by omega)
  exact hq (funext fun j => (ZMod.valMinAbs_eq_zero _).mp (Int.natAbs_eq_zero.mp (Nat.le_zero.mp (h1 j))))

theorem shell1 {n : ℕ} (h : 2 * n + 1 ≤ L) : ∑ p ∈ univ.filter (fun p : Tor 3 L => mxd p ≤ n), 1 / (mxd p : ℝ) ≤ 13 * (n : ℝ) * (n + 1) := by
  induction n with
  | zero =>
    refine (sum_eq_zero fun p hp => ?_).le.trans (by simp)
    have : mxd p = 0 := by simpa using hp
    simp [this]
  | succ n ih =>
    have h1 : (univ.filter fun p : Tor 3 L => mxd p ≤ n + 1) = univ.filter (fun p => mxd p ≤ n) ∪ univ.filter (fun p => mxd p = n + 1) := by
      ext p; simp only [mem_filter, mem_union, mem_univ, true_and]; omega
    have hd : Disjoint (univ.filter fun p : Tor 3 L => mxd p ≤ n) (univ.filter fun p => mxd p = n + 1) :=
      disjoint_filter.mpr fun p _ a b => by omega
    have h2 : (#(univ.filter fun p : Tor 3 L => mxd p = n + 1) : ℝ) = (2 * ((n : ℝ) + 1) + 1) ^ 3 - (2 * n + 1) ^ 3 := by
      have a1 := card_mx (L := L) h
      have a2 := card_mx (L := L) (r := n) (by omega)
      rw [h1, card_union_of_disjoint hd, a2] at a1
      have a3 : (((2 * n + 1) ^ 3 + #(univ.filter fun p : Tor 3 L => mxd p = n + 1) : ℕ) : ℝ) = (((2 * (n + 1) + 1) ^ 3 : ℕ) : ℝ) := by rw [a1]
      push_cast at a3; linarith
    have h3 : ∑ p ∈ univ.filter (fun p : Tor 3 L => mxd p = n + 1), 1 / (mxd p : ℝ)
        = #(univ.filter fun p : Tor 3 L => mxd p = n + 1) * (1 / ((n : ℝ) + 1)) := by
      rw [sum_congr rfl (g := fun _ => 1 / ((n : ℝ) + 1)) fun p hp => by rw [(mem_filter.mp hp).2]; push_cast; rfl,
        sum_const, nsmul_eq_mul]
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h4 : (#(univ.filter fun p : Tor 3 L => mxd p = n + 1) : ℝ) * (1 / ((n : ℝ) + 1)) ≤ 26 * ((n : ℝ) + 1) := by
      rw [h2, mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
    have h5 := ih (by omega)
    rw [h1, sum_union hd, h3]; push_cast; nlinarith

/-! ### Doubling of momenta -/
theorem dz_min (k : ZMod L) : dz k = min k.val (L - k.val) := by rw [dz, ZMod.valMinAbs_natAbs_eq_min]
theorem val_dbl (k : ZMod L) : (k + k).val = if k.val + k.val < L then k.val + k.val else k.val + k.val - L := by
  have hk := k.val_lt
  rw [ZMod.val_add]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
theorem dz_dbl {k : ZMod L} (h : 4 * dz k ≤ L) : dz (k + k) = 2 * dz k := by
  have hk := k.val_lt
  rw [dz_min] at h ⊢
  rw [dz_min, val_dbl]
  split_ifs <;> omega
theorem dz_dbl' {k : ZMod L} (h : 47 * L ≤ 96 * dz k) : 48 * dz (k + k) ≤ L := by
  have hk := k.val_lt
  rw [dz_min] at h ⊢
  rw [val_dbl]
  split_ifs <;> omega
theorem dbl_inj {k k' : ZMod L} (h : 96 * dz k ≤ L ∧ 96 * dz k' ≤ L ∨ 47 * L ≤ 96 * dz k ∧ 47 * L ≤ 96 * dz k') (e : k + k = k' + k') : k = k' := by
  have hk := k.val_lt
  have hk' := k'.val_lt
  have e' := congrArg ZMod.val e
  rw [val_dbl, val_dbl] at e'
  rw [dz_min, dz_min] at h
  refine ZMod.val_injective L ?_
  split_ifs at e' <;> omega

/-- `w_p = ε_{2p} / 4`. -/
theorem ws_dbl (p : Tor 3 L) : ∑ j, (chr p (ev j)).im ^ 2 = eps (p + p) / 4 := by
  rw [eps_eq, sum_div]
  refine sum_congr rfl fun j _ => ?_
  have h1 : chr (p + p) (ev j) = chr p (ev j) * chr p (ev j) := by rw [chr_comm, chr_add, chr_comm]
  have h2 := chr_norm p (ev j)
  have h3 : (chr p (ev j)).re * (chr p (ev j)).re + (chr p (ev j)).im * (chr p (ev j)).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, h2]; norm_num
  rw [h1, Complex.mul_re]; nlinarith
end three

/-! ### Values on the blocks -/

theorem node (i : Fin 48) {z : ℝ} (h1 : Real.pi * (i : ℕ) / 48 ≤ z) (h2 : z ≤ Real.pi) : ((TT.getD i 0 : ℕ) : ℝ) / 10000 ≤ 2 - 2 * Real.cos z := by
  have h3 : 31415 / 1920000 * ((i : ℕ) : ℝ) ≤ z / 4 := by
    have := Real.pi_gt_d4
    have h5 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
    nlinarith
  have h5 := cos_node (by positivity) h3 (by linarith)
  have h6 := (Rat.cast_le (K := ℝ)).mpr (TT_ok i)
  push_cast at h6
  rw [show 4 * (z / 4) = z by ring] at h5
  exact h6.trans h5

/-- The index for `sin²`. -/
def sx (i : Fin 48) : Fin 48 := ⟨2 * min (i : ℕ) (47 - i), by omega⟩

theorem sin_scale {s y : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ Real.pi) : s * Real.sin y ≤ Real.sin (s * y) := by
  have h := strictConcaveOn_sin_Icc.concaveOn.2 (x := y) (y := 0) ⟨hy, hy1⟩ ⟨le_rfl, Real.pi_pos.le⟩ hs (sub_nonneg.mpr hs1) (by ring)
  simpa using h

variable {i : Fin 48} {s y : ℝ}
/-- `1 - cos (s y) ≥ s² (1 - cos y)`. -/
theorem cos_scale (hs : 0 ≤ s) (hs1 : s ≤ 1) (hy : 0 ≤ y) (hy1 : y ≤ Real.pi) : s ^ 2 * (1 - Real.cos y) ≤ 1 - Real.cos (s * y) := by
  have h := sin_scale hs hs1 (y := y / 2) (by linarith) (by linarith [Real.pi_pos])
  have h0 : 0 ≤ Real.sin (y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have h1 := pow_le_pow_left₀ (mul_nonneg hs h0) h 2
  have e : ∀ x : ℝ, 1 - Real.cos x = 2 * Real.sin (x / 2) ^ 2 := fun x => by
    have := Real.cos_sq' (x / 2); have := Real.cos_two_mul (x / 2); rw [show 2 * (x / 2) = x by ring] at this; linarith
  rw [e y, e (s * y), show s * y / 2 = s * (y / 2) by ring]; nlinarith

theorem fact1 (hs : 0 ≤ s) (hs1 : s ≤ 1) (h1 : Real.pi * (i : ℕ) / 48 ≤ y) (h2 : y ≤ Real.pi) :
    s ^ 2 * (((TT.getD i 0 : ℕ) : ℝ) / 20000) ≤ 1 - Real.cos (s * y) := by
  have h0 : 0 ≤ y := le_trans (by have := Real.pi_pos; positivity) h1
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)) (cos_scale hs hs1 h0 h2)
  have := node i h1 h2; linarith
theorem fact2 (hs : 0 ≤ s) (hs1 : s ≤ 1) (h1 : Real.pi * (i : ℕ) / 48 ≤ y) (h2 : y ≤ Real.pi) (h3 : y ≤ Real.pi * ((i : ℕ) + 1) / 48) :
    s ^ 2 * (((TT.getD (sx i) 0 : ℕ) : ℝ) / 40000) ≤ Real.sin (s * y) ^ 2 := by
  have hp := Real.pi_pos
  have h0 : 0 ≤ y := le_trans (by positivity) h1
  have a0 := Real.sin_nonneg_of_nonneg_of_le_pi h0 h2
  have a1 := pow_le_pow_left₀ (mul_nonneg hs a0) (sin_scale hs hs1 h0 h2) 2
  refine le_trans ?_ a1
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg s)
  have e : 4 * Real.sin y ^ 2 = 2 - 2 * Real.cos (2 * y) := by rw [Real.cos_two_mul, Real.cos_sq']; ring
  have key : ((TT.getD (sx i) 0 : ℕ) : ℝ) / 10000 ≤ 2 - 2 * Real.cos (2 * y) := by
    by_cases hi : (i : ℕ) ≤ 23
    · have hv : ((sx i : Fin 48) : ℕ) = 2 * i := by show 2 * min (i : ℕ) (47 - i) = _; omega
      refine node (sx i) ?_ ?_
      · rw [hv]; push_cast; linarith
      · have : ((i : ℕ) : ℝ) ≤ 23 := by exact_mod_cast hi
        nlinarith
    · have hv : ((sx i : Fin 48) : ℕ) = 2 * (47 - i) := by show 2 * min (i : ℕ) (47 - i) = _; omega
      have hv' : (((sx i : Fin 48) : ℕ) : ℝ) = 2 * (47 - (i : ℕ)) := by rw [hv, Nat.cast_mul, Nat.cast_sub (by omega)]; norm_num
      rw [← Real.cos_two_pi_sub (2 * y)]
      refine node (sx i) ?_ ?_
      · rw [hv']; linarith
      · have : (24 : ℝ) ≤ (i : ℕ) := by exact_mod_cast (by omega : 24 ≤ (i : ℕ))
        nlinarith
  linarith
end BoseHubbard
