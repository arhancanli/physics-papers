import HardCore.BlocksP0
import HardCore.BlocksP1
import HardCore.BlocksP2
import HardCore.BlocksP3
import HardCore.BlocksP4
import HardCore.BlocksP5
import HardCore.BlocksP6
import HardCore.BlocksP7

namespace BoseHubbard
open Finset


theorem lsumP_le_append {f : ℕ × ℕ → ℕ} {l l' : List (ℕ × ℕ)} {m m' : ℕ} (h : lsumP f l ≤ m) (h' : lsumP f l' ≤ m') : lsumP f (l ++ l') ≤ m + m' := by
  rw [lsumP_append]; exact Nat.add_le_add h h'
theorem cert_low : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 40000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) PL ≤ 2280284235052 := by
  have h := lsumP_le_append piece_low0 (lsumP_le_append piece_low1 (lsumP_le_append piece_low2 (lsumP_le_append piece_low3 (lsumP_le_append piece_low4 (lsumP_le_append piece_low5 (lsumP_le_append piece_low6 (lsumP_le_append piece_low7 (lsumP_le_append piece_low8 (lsumP_le_append piece_low9 (lsumP_le_append piece_low10 (lsumP_le_append piece_low11 (lsumP_le_append piece_low12 (lsumP_le_append piece_low13 (lsumP_le_append piece_low14 (lsumP_le_append piece_low15 (lsumP_le_append piece_low16 (lsumP_le_append piece_low17 (lsumP_le_append piece_low18 (lsumP_le_append piece_low19 (lsumP_le_append piece_low20 (lsumP_le_append piece_low21 (lsumP_le_append piece_low22 (piece_low23)))))))))))))))))))))))
  have e : [(0, 0), (42, 171)] ++ ([(171, 681), (384, 1522)] ++ ([(681, 2678), (1061, 4130)] ++ ([(1522, 5853), (2061, 7816)] ++ ([(2678, 9986), (3368, 12325)] ++ ([(4130, 14793), (4959, 17348)] ++ ([(5853, 19946), (6806, 22542)] ++ ([(7816, 25092), (8877, 27554)] ++ ([(9986, 29886), (11137, 32048)] ++ ([(12325, 34006), (13546, 35728)] ++ ([(14793, 37185), (16063, 38355)] ++ ([(17348, 39220), (18644, 39769)] ++ ([(19946, 39769), (21247, 39220)] ++ ([(22542, 38355), (23825, 37185)] ++ ([(25092, 35728), (26337, 34006)] ++ ([(27554, 32048), (28739, 29886)] ++ ([(29886, 27554), (30990, 25092)] ++ ([(32048, 22542), (33055, 19946)] ++ ([(34006, 17348), (34898, 14793)] ++ ([(35728, 12325), (36491, 9986)] ++ ([(37185, 7816), (37807, 5853)] ++ ([(38355, 4130), (38826, 2678)] ++ ([(39220, 1522), (39535, 681)] ++ ([(39769, 171), (39922, 0)]))))))))))))))))))))))) = PL := rfl
  rewrite [e] at h
  exact h.trans (by norm_num)
theorem cert_high : lsumP (fun a => lsumP (fun b => lsumP (fun c => gN 54000 (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) PL ≤ 5977839332397 := by
  have h := lsumP_le_append piece_high0 (lsumP_le_append piece_high1 (lsumP_le_append piece_high2 (lsumP_le_append piece_high3 (lsumP_le_append piece_high4 (lsumP_le_append piece_high5 (lsumP_le_append piece_high6 (lsumP_le_append piece_high7 (lsumP_le_append piece_high8 (lsumP_le_append piece_high9 (lsumP_le_append piece_high10 (lsumP_le_append piece_high11 (lsumP_le_append piece_high12 (lsumP_le_append piece_high13 (lsumP_le_append piece_high14 (lsumP_le_append piece_high15 (lsumP_le_append piece_high16 (lsumP_le_append piece_high17 (lsumP_le_append piece_high18 (lsumP_le_append piece_high19 (lsumP_le_append piece_high20 (lsumP_le_append piece_high21 (lsumP_le_append piece_high22 (piece_high23)))))))))))))))))))))))
  have e : [(0, 0), (42, 171)] ++ ([(171, 681), (384, 1522)] ++ ([(681, 2678), (1061, 4130)] ++ ([(1522, 5853), (2061, 7816)] ++ ([(2678, 9986), (3368, 12325)] ++ ([(4130, 14793), (4959, 17348)] ++ ([(5853, 19946), (6806, 22542)] ++ ([(7816, 25092), (8877, 27554)] ++ ([(9986, 29886), (11137, 32048)] ++ ([(12325, 34006), (13546, 35728)] ++ ([(14793, 37185), (16063, 38355)] ++ ([(17348, 39220), (18644, 39769)] ++ ([(19946, 39769), (21247, 39220)] ++ ([(22542, 38355), (23825, 37185)] ++ ([(25092, 35728), (26337, 34006)] ++ ([(27554, 32048), (28739, 29886)] ++ ([(29886, 27554), (30990, 25092)] ++ ([(32048, 22542), (33055, 19946)] ++ ([(34006, 17348), (34898, 14793)] ++ ([(35728, 12325), (36491, 9986)] ++ ([(37185, 7816), (37807, 5853)] ++ ([(38355, 4130), (38826, 2678)] ++ ([(39220, 1522), (39535, 681)] ++ ([(39769, 171), (39922, 0)]))))))))))))))))))))))) = PL := rfl
  rewrite [e] at h
  exact h.trans (by norm_num)

theorem list_sumP (f : ℕ × ℕ → ℕ) : ∑ i : Fin 48, f (tt i, tw i) = lsumP f PL := by
  rw [lsumP_eq]
  have h : ∀ (l : List (ℕ × ℕ)) (n : ℕ), l.length = n → ∑ i : Fin n, f (l.getD i (0, 0)) = (l.map f).sum := by
    intro l n h
    subst h
    rw [← Fin.sum_univ_fun_getElem l f]
    exact sum_congr rfl fun i _ => congrArg f (List.getElem_eq_getD (h := i.2) (0, 0)).symm
  rw [← h PL 48 PL_len]
  exact sum_congr rfl fun i _ => by rw [PL_ok]

/-- The value on the block with the indices `b`. -/
def gb (E : ℕ) (b : Fin 3 → Fin 48) : ℕ := gN E (tt (b 0) + tt (b 1) + tt (b 2)) (tw (b 0) + tw (b 1) + tw (b 2))
theorem sum_gb (E : ℕ) : ∑ b, gb E b = lsumP (fun a => lsumP (fun b => lsumP (fun c => gN E (a.1 + b.1 + c.1) (a.2 + b.2 + c.2)) PL) PL) PL := by
  let e : (Fin 3 → Fin 48) ≃ Fin 48 × Fin 48 × Fin 48 := ⟨fun b => (b 0, b 1, b 2), fun t => ![t.1, t.2.1, t.2.2],
    fun b => by funext j; fin_cases j <;> rfl, fun t => rfl⟩
  refine (Fintype.sum_equiv e _ (fun t => gN E (tt t.1 + tt t.2.1 + tt t.2.2) (tw t.1 + tw t.2.1 + tw t.2.2)) (fun b => rfl)).trans ?_
  rw [Fintype.sum_prod_type, ← list_sumP]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, ← list_sumP]
  exact sum_congr rfl fun j _ => by rw [← list_sumP]

section blocks
variable {L : ℕ} [NeZero L]

/-- The block of `k` when `R` is the scaled side of the box. -/
noncomputable def bk (R : ℝ) (k : ZMod L) : Fin 48 := ⟨min ⌊96 * (dz k : ℝ) / R⌋₊ 47, by omega⟩
theorem bk_spec {R : ℝ} (hR : 0 < R) {k : ZMod L} (hk : 2 * (dz k : ℝ) ≤ R) :
    ((bk R k : ℕ) : ℝ) * R ≤ 96 * dz k ∧ 96 * (dz k : ℝ) ≤ ((bk R k : ℕ) + 1) * R := by
  have h0 : (0 : ℝ) ≤ 96 * (dz k : ℝ) / R := by positivity
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one (96 * (dz k : ℝ) / R)
  rw [le_div_iff₀ hR] at h1
  rw [div_lt_iff₀ hR] at h2
  show ((min ⌊96 * (dz k : ℝ) / R⌋₊ 47 : ℕ) : ℝ) * R ≤ _ ∧ _ ≤ (((min ⌊96 * (dz k : ℝ) / R⌋₊ 47 : ℕ) : ℝ) + 1) * R
  rcases le_total ⌊96 * (dz k : ℝ) / R⌋₊ 47 with h | h
  · rw [min_eq_left h]; exact ⟨h1, h2.le⟩
  · rw [min_eq_right h]
    have h3 : ((47 : ℕ) : ℝ) ≤ (⌊96 * (dz k : ℝ) / R⌋₊ : ℝ) := by exact_mod_cast h
    push_cast at h3 ⊢
    exact ⟨by nlinarith, by linarith⟩

theorem card_bk {R : ℝ} (hR : 0 < R) (i : Fin 48) : (#(univ.filter fun k : ZMod L => 2 * (dz k : ℝ) ≤ R ∧ bk R k = i) : ℝ) ≤ 2 * (R / 96 + 1) := by
  have h : (univ.filter fun k : ZMod L => 2 * (dz k : ℝ) ≤ R ∧ bk R k = i)
      ⊆ univ.filter fun k => dz k ∈ Icc ⌈((i : ℕ) : ℝ) * R / 96⌉₊ ⌊(((i : ℕ) : ℝ) + 1) * R / 96⌋₊ := by
    intro k hk
    obtain ⟨h1, h2⟩ := (mem_filter.mp hk).2
    obtain ⟨h3, h4⟩ := bk_spec hR h1
    rw [h2] at h3 h4
    refine mem_filter.mpr ⟨mem_univ _, mem_Icc.mpr ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩⟩
  have h1 := (card_le_card h).trans (card_rd _)
  have h2 : (#(univ.filter fun k : ZMod L => 2 * (dz k : ℝ) ≤ R ∧ bk R k = i) : ℝ) ≤ 2 * (#(Icc ⌈((i : ℕ) : ℝ) * R / 96⌉₊ ⌊(((i : ℕ) : ℝ) + 1) * R / 96⌋₊) : ℝ) := by
    exact_mod_cast h1
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [Nat.card_Icc]
  rcases le_total ⌈((i : ℕ) : ℝ) * R / 96⌉₊ (⌊(((i : ℕ) : ℝ) + 1) * R / 96⌋₊ + 1) with h3 | h3
  · rw [Nat.cast_sub h3]
    have h4 := Nat.le_ceil (((i : ℕ) : ℝ) * R / 96)
    have h5 : (⌊(((i : ℕ) : ℝ) + 1) * R / 96⌋₊ : ℝ) ≤ (((i : ℕ) : ℝ) + 1) * R / 96 := Nat.floor_le (by positivity)
    push_cast; linarith
  · rw [Nat.sub_eq_zero_of_le h3, Nat.cast_zero]; positivity

theorem sum_blk {R : ℝ} (hR : 0 < R) (E : ℕ) :
    ∑ p ∈ univ.filter (fun p : Tor 3 L => ∀ j, 2 * (dz (p j) : ℝ) ≤ R), (gb E (fun j => bk R (p j)) : ℝ)
      ≤ (2 * (R / 96 + 1)) ^ 3 * ((∑ b, gb E b : ℕ) : ℝ) := by
  rw [← Finset.sum_fiberwise _ (fun p : Tor 3 L => fun j => bk R (p j)), Nat.cast_sum, mul_sum]
  refine sum_le_sum fun b _ => ?_
  rw [sum_congr rfl (g := fun _ => (gb E b : ℝ)) (fun p hp => by rw [(mem_filter.mp hp).2]), sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h2 : ((univ.filter fun p : Tor 3 L => ∀ j, 2 * (dz (p j) : ℝ) ≤ R).filter fun p => (fun j => bk R (p j)) = b)
      = Fintype.piFinset fun j => univ.filter fun k : ZMod L => 2 * (dz k : ℝ) ≤ R ∧ bk R k = b j := by
    ext p; simp [funext_iff, forall_and]
  rw [h2, Fintype.card_piFinset, Nat.cast_prod]
  have hB : (0 : ℝ) ≤ 2 * (R / 96 + 1) := by positivity
  rw [Fin.prod_univ_three]
  exact (mul_le_mul (mul_le_mul (card_bk hR (b 0)) (card_bk hR (b 1)) (Nat.cast_nonneg _) hB) (card_bk hR (b 2)) (Nat.cast_nonneg _)
    (mul_nonneg hB hB)).trans (le_of_eq (by ring))
end blocks

/-! ### One momentum -/
section pt
variable {L : ℕ} [NeZero L] (p : Tor 3 L)

theorem re_dz (j : Fin 3) : (chr p (ev j)).re = Real.cos (2 * Real.pi * dz (p j) / L) := by
  have := e1_rd (p j)
  rw [ep1] at this
  rw [chr_re]; linarith
theorem im_dz (j : Fin 3) : (chr p (ev j)).im ^ 2 = Real.sin (2 * Real.pi * dz (p j) / L) ^ 2 := by
  have h3 : (chr p (ev j)).re * (chr p (ev j)).re + (chr p (ev j)).im * (chr p (ev j)).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, chr_norm]; norm_num
  rw [Real.sin_sq, ← re_dz]; nlinarith

/-- The scaled angle. -/
theorem ang {s : ℝ} (hs : 0 < s) (j : Fin 3) : 2 * Real.pi * dz (p j) / L = s * (2 * Real.pi * dz (p j) / (L * s)) := by
  have : (0 : ℝ) < L := Lpos
  field_simp

variable {p} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
include hs hs1
theorem loc {j : Fin 3} (hp : 2 * (dz (p j) : ℝ) ≤ L * s) :
    s ^ 2 * ((tt (bk (L * s) (p j)) : ℝ) / 20000) ≤ 1 - (chr p (ev j)).re ∧ s ^ 2 * ((tw (bk (L * s) (p j)) : ℝ) / 40000) ≤ (chr p (ev j)).im ^ 2 := by
  have hR : (0 : ℝ) < L * s := mul_pos Lpos hs
  obtain ⟨h1, h2⟩ := bk_spec hR hp
  have hpi := Real.pi_pos
  have a1 : Real.pi * ((bk (L * s) (p j) : ℕ) : ℝ) / 48 ≤ 2 * Real.pi * dz (p j) / (L * s) := by
    rw [div_le_div_iff₀ (by norm_num) hR]; nlinarith
  have a2 : 2 * Real.pi * dz (p j) / (L * s) ≤ Real.pi := by rw [div_le_iff₀ hR]; nlinarith
  have a3 : 2 * Real.pi * dz (p j) / (L * s) ≤ Real.pi * (((bk (L * s) (p j) : ℕ) : ℝ) + 1) / 48 := by
    rw [div_le_div_iff₀ hR (by norm_num)]; nlinarith
  rw [re_dz, im_dz, ang p hs]
  exact ⟨fact1 hs.le hs1 a1 a2, fact2 hs.le hs1 a1 a2 a3⟩

/-- The weight. -/
noncomputable def Aw (η : ℝ) (p : Tor 3 L) : ℝ := η - 1 + (∑ j, (chr p (ev j)).re) / 3
noncomputable def wt2 (p : Tor 3 L) : ℝ := ∑ j, (chr p (ev j)).im ^ 2

theorem Aw_le (hp : ∀ j, 2 * (dz (p j) : ℝ) ≤ L * s) (E : ℕ) (hA : 0 < Aw (s ^ 2 * (E / 60000)) p) :
    Aw (s ^ 2 * (E / 60000)) p ≤ s ^ 2 * (((E - (tt (bk (L * s) (p 0)) + tt (bk (L * s) (p 1)) + tt (bk (L * s) (p 2))) : ℕ) : ℝ) / 60000)
      ∧ tt (bk (L * s) (p 0)) + tt (bk (L * s) (p 1)) + tt (bk (L * s) (p 2)) < E := by
  have h0 := (loc hs hs1 (hp 0)).1
  have h1 := (loc hs hs1 (hp 1)).1
  have h2 := (loc hs hs1 (hp 2)).1
  have hs2 : 0 < s ^ 2 := by positivity
  rw [Aw, Fin.sum_univ_three] at hA ⊢
  have h3 : ((tt (bk (L * s) (p 0)) + tt (bk (L * s) (p 1)) + tt (bk (L * s) (p 2)) : ℕ) : ℝ) < E := by
    push_cast; by_contra hc
    push Not at hc
    have := mul_le_mul_of_nonneg_left hc hs2.le
    linarith
  have h4 : tt (bk (L * s) (p 0)) + tt (bk (L * s) (p 1)) + tt (bk (L * s) (p 2)) < E := by exact_mod_cast h3
  refine ⟨?_, h4⟩
  rw [Nat.cast_sub h4.le]; push_cast; linarith

theorem pt (hp : ∀ j, 2 * (dz (p j) : ℝ) ≤ L * s) (E : ℕ) (hA : 0 < Aw (s ^ 2 * (E / 60000)) p)
    (hW : tw (bk (L * s) (p 0)) + tw (bk (L * s) (p 1)) + tw (bk (L * s) (p 2)) ≠ 0) :
    Aw (s ^ 2 * (E / 60000)) p * Real.sqrt (Aw (s ^ 2 * (E / 60000)) p / wt2 p) ≤ s ^ 2 * ((gb E fun j => bk (L * s) (p j) : ℕ) : ℝ) / 600000000 := by
  obtain ⟨h1, h2⟩ := Aw_le hs hs1 hp E hA
  have w0 := (loc hs hs1 (hp 0)).2
  have w1 := (loc hs hs1 (hp 1)).2
  have w2 := (loc hs hs1 (hp 2)).2
  have hs2 : 0 < s ^ 2 := by positivity
  rw [gb, gN, if_neg hW]
  have w3 : s ^ 2 * (((tw (bk (L * s) (p 0)) + tw (bk (L * s) (p 1)) + tw (bk (L * s) (p 2)) : ℕ) : ℝ) / 40000) ≤ wt2 p := by
    rw [wt2, Fin.sum_univ_three]; push_cast; linarith
  generalize tw (bk (L * s) (p 0)) + tw (bk (L * s) (p 1)) + tw (bk (L * s) (p 2)) = W at *
  generalize E - (tt (bk (L * s) (p 0)) + tt (bk (L * s) (p 1)) + tt (bk (L * s) (p 2))) = B at *
  generalize Aw (s ^ 2 * (E / 60000)) p = A at *
  have hW0 : (0 : ℝ) < W := by exact_mod_cast Nat.pos_of_ne_zero hW
  have hw : 0 < wt2 p := lt_of_lt_of_le (by positivity) w3
  have hq := q4_sq (200000000 * B / (3 * W) + 1)
  generalize q4 (200000000 * B / (3 * W) + 1) = q at *
  have hq1 : 200000000 * B ≤ q ^ 2 * (3 * W) := by
    have := Nat.lt_div_mul_add (a := 200000000 * B) (b := 3 * W) (by omega)
    have h3 := Nat.mul_le_mul_right (3 * W) hq
    rw [add_mul, one_mul] at h3
    omega
  have hq2 : 200000000 * (B : ℝ) ≤ (q : ℝ) ^ 2 * (3 * W) := by exact_mod_cast hq1
  have h5 : Real.sqrt (A / wt2 p) ≤ (q : ℝ) / 10000 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_le_iff₀ hw]
    have h6 : s ^ 2 * ((B : ℝ) / 60000) ≤ ((q : ℝ) / 10000) ^ 2 * (s ^ 2 * ((W : ℝ) / 40000)) := by nlinarith
    exact h1.trans (h6.trans (mul_le_mul_of_nonneg_left w3 (sq_nonneg _)))
  have h7 := mul_le_mul h1 h5 (Real.sqrt_nonneg _) (by positivity)
  refine h7.trans (le_of_eq ?_)
  push_cast; ring
end pt
end BoseHubbard
