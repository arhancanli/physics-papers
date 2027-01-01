/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.BeginProof

/-! # `FailR` for THE fitting states: Section 9 (a), "after a failed try the next start lies nearer to `e_0` on `K'`, so high that ..."

**`fail_end`**: every failed state has a next start that every state of the model that fits it fits too.  If there is no room above the try, or it began too low, the next start is `Low`, where `fitEnd` asks only for `K'` and `e_0`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {I : Inv} {m : Model} {R : ℤ} {K₀ : Set Win.Step} {Ω : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set (ℤ × ℤ)}

/-- **the next place**: not above `i'` (the first coordinate of the old one), not more than `K₂ (clock + 1)` nearer, and above the height `-h` or next to `e_0` -/
theorem next_place (k : KLine x w) (wK : (w : ℝ) + 6 ≤ c.K₂) (n6 : 6 ≤ c.n / 1048576) (wn : (w : ℝ) + 2 ≤ c.n / 4) {i i' clk : ℕ} (i1 : 1 ≤ (i' : ℤ)) (hi : (i' : ℝ) - c.K₂ ≤ i) (an : ((i + i' : ℕ) : ℝ) ≤ c.n / 4) :
    ∃ b : ℕ, 1 ≤ x b ∧ (b : ℝ) ≤ c.n / 4 ∧ (x b : ℝ) ≤ i' ∧ (i' : ℝ) - c.K₂ * (clk + 1) ≤ x b ∧ ((x b : ℝ) < c.n / 1048576 ∨ -(i : ℤ) - i' + 3 * (clk : ℤ) + 6 ≤ -(b : ℤ)) := by
  have w0 := k.w0
  have w0r : (0 : ℝ) ≤ w := by exact_mod_cast w0
  have c0 : (0 : ℝ) ≤ clk := Nat.cast_nonneg _
  have mc := mul_le_mul_of_nonneg_right (show (6 : ℝ) ≤ c.K₂ by linarith) c0
  obtain ⟨Z, hZ⟩ : ∃ Z : ℤ, Z = (i : ℤ) + i' - 3 * clk - 6 := ⟨_, rfl⟩
  have Zr : (Z : ℝ) = (i : ℝ) + i' - 3 * clk - 6 := by rw [hZ]; push_cast; ring
  have md := (k.mid Z.toNat).2
  by_cases q : 1 ≤ x Z.toNat
  · have Z1 : 1 ≤ Z := by
      by_contra h
      rw [show Z.toNat = 0 by omega, k.zero] at q; omega
    have zn : (Z.toNat : ℤ) = Z := Int.toNat_of_nonneg (by omega)
    have zr : ((Z.toNat : ℕ) : ℝ) = Z := by exact_mod_cast zn
    by_cases q2 : x Z.toNat ≤ i'
    · refine ⟨Z.toNat, q, ?_, by exact_mod_cast q2, ?_, Or.inr (by omega)⟩
      · rw [zr, Zr]; push_cast at an; linarith
      · rw [zn] at md
        have md : (Z : ℝ) ≤ 2 * (x Z.toNat : ℝ) + w := by exact_mod_cast md
        rw [Zr] at md; nlinarith
    · obtain ⟨b, b1, b2⟩ := k.reach (v := i') (by omega) Z.toNat (by omega)
      have br : (b : ℝ) ≤ Z := by rw [← zr]; exact_mod_cast b1
      refine ⟨b, by omega, by rw [Zr] at br; push_cast at an; linarith, by rw [b2]; simp, ?_, Or.inr (by omega)⟩
      rw [b2, Int.cast_natCast]; nlinarith
  · have q' := (k.mid (w + 2).toNat).2
    obtain ⟨b, b1, b2⟩ := k.reach (v := 1) (by norm_num) (w + 2).toNat (by omega)
    have b3 : (b : ℤ) ≤ w + 2 := by omega
    have b3 : (b : ℝ) ≤ w + 2 := by exact_mod_cast b3
    have Zw : Z ≤ w := by omega
    have Zw : (Z : ℝ) ≤ w := by exact_mod_cast Zw
    rw [Zr] at Zw
    refine ⟨b, by omega, b3.trans wn, by rw [b2]; exact_mod_cast i1, ?_, Or.inl ?_⟩
    · rw [b2, Int.cast_one]; nlinarith
    · rw [b2, Int.cast_one]; linarith

/-- **`FailR` for THE fitting states** -/
theorem fail_end (k : KLine x w) (wK : (w : ℝ) + 6 ≤ c.K₂) (wn : (w : ℝ) + 2 ≤ c.n / 4) (n6 : 6 ≤ c.n / 1048576) (hΩ : ∀ s, s.ph = 0 → Ω s = ball R) : FailR c K Kf (lawI c K Kf (lawF f c.n) x W I) m.ens (fitEnd Ω K₀ m) := by
  intro C s fa
  have p0 : s.ph = 0 := fa.1
  have ns : ¬ s.start := fa.2.1
  have H := sameI s (by omega)
  obtain ⟨i, i', e, hi⟩ := s.below (by omega)
  have hi := (abs_le.1 (hi p0)).1
  obtain ⟨F, -⟩ := s.legal.1.2.2.1 ns (by omega)
  have i1 : (1 : ℤ) ≤ i' := by
    have a := F.tag
    have b := s.tag_le s.B.a le_rfl s.B.a_le
    have q := insec_xy (F.sec s.mark.past.e le_rfl).2
    rw [F.last, e] at q
    simp only at q
    omega
  have an : ((i + i' : ℕ) : ℝ) ≤ c.n / 4 := by
    have := (abs_le.1 (s.mark.low.legal.1 (Or.inr (H.ph.trans p0)) 5)).2
    rw [H.B, e] at this
    unfold av at this; rw [show advance 5 ((i' : ℤ), -(i : ℤ) - i') = (i : ℤ) + i' by rw [adv5]; ring] at this
    push_cast at this ⊢; linarith
  have a0 : av 0 (s.B.Γ.p s.B.a) = (i' : ℝ) := by rw [e]; unfold av; norm_num [advance, adv]
  have row : (s.B.Γ.p s.B.a).2 = -(i : ℤ) - i' := congrArg Prod.snd e
  obtain ⟨b, b1, b2, b3, b4, b5⟩ := next_place (c := c) k wK n6 wn (clk := s.clock) i1 (by linarith) an
  obtain ⟨t, s1, s2, s3, s4, s5, s6, s7, s8⟩ := start_wide (c := c) (K := K) (Kf := Kf) (f := f) (W := W) (I := I) k (by linarith) b1 b2 s.mark.lost R.toNat
  have at0 : av 0 (t.B.Γ.p t.B.a) = x b := by rw [s3, av0_kn]
  refine ⟨Coins.to t, fun _ => ⟨s1, s2, by rw [a0]; exact b4.trans at0.ge, by rw [a0]; exact at0.le.trans b3, fun u hu => ?_⟩⟩
  change u ∈ fitEnd Ω K₀ m t
  have gr : (x b : ℝ) < c.n / 1048576 → u ∈ fitEnd Ω K₀ m t := fun lo => Or.inr ⟨⟨s2, by rw [at0]; exact lo⟩, end_held hu, hu.elim (fun q => q.1.2.2.2.1) fun q => q.2.2⟩
  by_cases lo : s.Low
  · have := lo.2; rw [a0] at this; exact gr (b3.trans_lt this)
  rcases b5 with b5 | b5
  · exact gr b5
  have g := end_K lo hu
  have h := (end_high lo hu p0 ns).2
  rw [hΩ s p0, row] at h
  have rowT : (t.B.Γ.p 0).2 = -(b : ℤ) := ((bare_row s6 t.B.a (by have := t.B.a_le; have := t.B.o_lt; omega))).symm.trans (congrArg Prod.snd s3)
  have R0 : ∀ v ∈ ball R, -(R.toNat : ℤ) ≤ v.1 ∧ v.1 ≤ R.toNat := fun v hv => by have h1 := hv.1; have h2 := hv.2.2.2.1; omega
  refine start_end s1 ⟨?_, g.2.1, fun h => absurd h (by rw [s2]; norm_num), g.2.2.2.1, fun q => absurd s1 q, by rw [s4]; exact g.2.2.2.2.2⟩
  rw [hΩ t s2]
  exact beneath_fits s6 s5 (fun v hv => ⟨s7.trans (R0 v hv).1, (R0 v hv).2.trans s8⟩) h (by rw [rowT]; exact b5)

end KagomeFront

#print axioms KagomeFront.fail_end
