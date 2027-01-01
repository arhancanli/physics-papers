/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RowClean
import KagomeFront.CoreStates

/-! # The field `begins`: a try begins

`begin_free`: `begin_core` (BeginProof.lean) for ANY set `L` of recorded points that holds every clean start state (`hL`), with two more outputs: after every outcome of the first ray the clean part is clean (`row_clean`), and its windows are off the core (they lie below row `-3a + 6`).
`begins_I`: `L = startL x a`, all points right of `K'` and below the row of `A`: every lost triangle of a clean start state hangs on one of them or is far away (`clean_lost`), and `inv_first` gives the invariant.  The points that fitting states record on `K'` itself are not needed. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {I : Inv} {m : Model} {R : ℤ} {Ω : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set (ℤ × ℤ)}

/-- **a try begins, with its states**, for a free set of recorded points -/
theorem begin_free (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (ps0 : 0 < c.ps) (ps1 : c.ps < 1) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) (K5 : 5 ≤ c.K₂)
    (n6 : 8 ≤ c.n / 1048576) (hR : c.n + 2 ≤ (R : ℝ)) {N : ℕ} (hN : c.n ≤ N) (RN : R + 5 ≤ (N : ℤ)) (e0 : m.e₀ = ((0, 0), 1)) (hΩ : ∀ s, s.ph = 0 → Ω s = ball R) {f₁ : ℝ} (hm : ∀ z w A C j, LooksWideW A C j z w → OffCore (z.win w) → m.Num z w f₁) (hps : (1 - f₁) ^ (3 * c.lam) = c.ps)
(s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (st : s.start) (p0 : s.ph = 0) (L : Set (ℤ × ℤ)) (hL : ¬ s.Low → ∀ u ∈ fitEnd Ω (kSteps x N) m s, Quiet (quietN R x 0) (kSteps x N) u → Moored u L (3 * c.n))
    (first : ∀ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), t.ph = 0 → ¬ t.start → t.B.Γ.p t.B.a = s.B.Γ.p s.B.a → t.mark.past.e = 0 → (∀ k, t.B.Γ.D k = 0) →
      t.mark.lost = L → I t.ph t.mark.past t.B t.mark.lost) :
    ∃ T1 T2 : State c K Kf (lawI c K Kf (lawF f c.n) x W I), (∀ C : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7), (ruleOf C).Fresh c s T1) ∧
      (T1.ph = 0 ∧ T1.clock = 0 ∧ ¬ T1.start ∧ T1.B.o = T1.B.a + c.lam ∧ T1.B.Γ.p T1.B.a = s.B.Γ.p s.B.a ∧ (∀ k, T1.B.Γ.D k = 0) ∧ T1.mark.lost = L) ∧
      (T2.start ∧ T2.ph = 0 ∧ av 0 (s.B.Γ.p s.B.a) - 5 ≤ av 0 (T2.B.Γ.p T2.B.a) ∧ av 0 (T2.B.Γ.p T2.B.a) ≤ av 0 (s.B.Γ.p s.B.a) ∧ T2.mark.lost = s.mark.lost ∪ lostLine T1.B) ∧
      (¬ s.Low → ∀ u ∈ fitEnd Ω (kSteps x N) m s, Quiet (quietN R x 0) (kSteps x N) u → ∃ ws fs ls v, m.ens.Run u ws fs ls v ∧ (fs.map (fun f => 1 - f)).prod = c.ps ∧ ls.length = 3 * c.lam ∧ (∀ l ∈ ls, (l ∈ fitEnd Ω (kSteps x N) m T2 ∧ ∃ T ∈ l.U, T ∉ u.U) ∧ Quiet (quietN R x 0) (kSteps x N) l) ∧ v.U = u.U ∧ v ∈ fitEnd Ω (kSteps x N) m T1 ∧ Quiet (quietN R x 0) (kSteps x N) v) := by
  classical
  obtain ⟨a, a1, ea⟩ := s.legal.1.2.1 st
  obtain ⟨ba1, ba2, ba3⟩ := s.legal.2.1 st
  have xa : 1 ≤ x a := by rw [ea] at ba1; exact ba1
  have H := sameI s (by omega)
  have l0 := k.lip 0 a
  rw [k.zero, Nat.zero_add] at l0
  have an : (a : ℝ) ≤ c.n / 4 := by
    have := (abs_le.1 (s.mark.low.legal.1 (Or.inl (H.start.2 st)) 5)).2
    rw [H.B, ea] at this
    unfold av at this; rw [adv5] at this
    change ((-(-(a : ℤ)) : ℤ) : ℝ) ≤ _ at this
    rw [neg_neg] at this; exact_mod_cast this
  have nn : 6 * 1048576 ≤ c.n := by rw [le_div_iff₀ (by norm_num)] at n6; linarith
  have ln : (c.lam : ℝ) * 1048576 ≤ c.n := by have := Rm.n; rw [le_div_iff₀ (by norm_num)] at this; linarith
  -- the next start: five rows higher
  obtain ⟨b, b1, b2, b3, b4⟩ : ∃ b : ℕ, b ≤ a ∧ 1 ≤ x b ∧ x a - 5 ≤ x b ∧ (6 ≤ x a → b + 5 = a) := by
    by_cases q : 6 ≤ x a
    · have a5 : 5 ≤ a := by omega
      have l := k.lip (a - 5) 5
      rw [Nat.sub_add_cancel a5] at l
      exact ⟨a - 5, by omega, by omega, by omega, fun _ => by omega⟩
    · exact ⟨a, le_rfl, xa, by omega, fun h => absurd h q⟩
  have xba : x b ≤ x a := by have := (k.lip b (a - b)).1; rwa [Nat.add_sub_cancel' b1] at this
  have av0 : ∀ a, av 0 (kn x a) = x a := av0_kn x
  obtain ⟨B, hl, T1, B1, B2, B3, B4, B5, t1, t2, t3, t4, t5, t6, t7⟩ := first_wide (K := K) (Kf := Kf) (W := W) (I := I) P Rm hη hK hK₀ l3 lf k wK xa an (le_trans (by norm_num) n6) R.toNat (L) fun t q1 q2 q3 q4 q5 q6 => first t q1 q2 (q3.trans ea.symm) q4 q6 q5
  obtain ⟨T2, s1, s2, s3, s4, s5, s6, s7, s8⟩ := start_wide (c := c) (K := K) (Kf := Kf) (f := f) (W := W) (I := I) k wK b2 ((Nat.cast_le.2 b1).trans an) (s.mark.lost ∪ lostLine T1.B) R.toNat
  refine ⟨T1, T2, fun C => t7 C s ea, ⟨t4, t5, t6, by rw [t1]; change B.o + c.lam = B.a + c.lam; rw [B2], by rw [t1, ea]; exact B1, by rw [t1]; exact B3, t3⟩, ⟨s1, s2, ?_, ?_, s4⟩, fun lo => ?_⟩
  · rw [s3, ea, av0, av0]; have : (x a : ℝ) - 5 ≤ x b := by exact_mod_cast b3
    exact this
  · rw [s3, ea, av0, av0]; exact_mod_cast xba
  have x6 : 8 ≤ x a := by
    have : ¬ av 0 (s.B.Γ.p s.B.a) < c.n / 1048576 := fun h => lo ⟨p0, h⟩
    rw [ea, av0] at this
    exact_mod_cast n6.trans (not_lt.1 this)
  have b4 := b4 (le_trans (by norm_num) x6)
  have R0 : (R.toNat : ℤ) = R := Int.toNat_of_nonneg (by exact_mod_cast (by linarith : (0 : ℝ) ≤ R))
  have ball1 : ∀ v ∈ ball R, -R ≤ v.1 ∧ v.1 ≤ R := fun v h => ⟨h.2.2.2.1, h.1⟩
  rw [R0] at B4 B5 s7 s8
  have on := B.o_lt
  have rowB : (B.Γ.p 0).2 = -(a : ℤ) := ((bare_row B3 B.a (by omega))).symm.trans (congrArg Prod.snd B1)
  have colB : (B.Γ.p 0).1 + B.o = x a := by rw [← B2]; exact ((bare_col B3 B.a (by omega))).symm.trans (congrArg Prod.fst B1)
  have rowS : (s.B.Γ.p 0).2 = -(a : ℤ) := ((bare_row ba3 s.B.a (by have := s.B.a_le; have := s.B.o_lt; omega))).symm.trans (congrArg Prod.snd ea)
  have rowT : (T2.B.Γ.p 0).2 = -(b : ℤ) := ((bare_row s6 T2.B.a (by have := T2.B.a_le; have := T2.B.o_lt; omega))).symm.trans (congrArg Prod.snd s3)
  have pk : ∀ j, j ≤ B.n → B.Γ.p j = ((B.Γ.p 0).1 + j, -(a : ℤ)) := fun j hj => by rw [bare_node B3 j hj, rowB]
  have aN : a + 2 ≤ N := by exact_mod_cast (by linarith : (a : ℝ) + 2 ≤ N)
  have inB : ∀ j, B.o ≤ j → j ≤ B.o + c.lam → B.Γ.p j ∈ ball R ∧ ∀ e, e < 6 → B.Γ.p j + U e ∈ ball R := fun j j1 j2 => by
    have q := pk j (by omega)
    have q1 : (B.Γ.p j).1 = (B.Γ.p 0).1 + j := congrArg Prod.fst q
    have q2 : (B.Γ.p j).2 = -(a : ℤ) := congrArg Prod.snd q
    refine ⟨row_ball (x := x) (a := a) (lam := c.lam) (n := c.n) (by omega) (by omega) an ln nn hR (by omega) (by omega) (by omega) (by omega), fun e e6 => ?_⟩
    have u1 : -1 ≤ (U e).1 ∧ (U e).1 ≤ 1 ∧ -1 ≤ (U e).2 ∧ (U e).2 ≤ 1 := by interval_cases e <;> decide
    have w1 : (B.Γ.p j + U e).1 = (B.Γ.p j).1 + (U e).1 := rfl
    have w2 : (B.Γ.p j + U e).2 = (B.Γ.p j).2 + (U e).2 := rfl
    exact row_ball (x := x) (a := a) (lam := c.lam) (n := c.n) (by omega) (by omega) an ln nn hR (by omega) (by omega) (by omega) (by omega)
  have mid : ∀ j, j < 3 * c.lam → B.rowStep j = ((3 * x a + (j : ℤ), -((3 * a : ℕ) : ℤ)), 0) := fun j hj => by
    refine Prod.ext ?_ rfl
    rw [row_pt B3 (by omega), rowB, colB]; push_cast; exact Prod.ext rfl (by simp only; ring)
  intro u hu qu
  have seen : Moored u L (3 * c.n) := hL lo u hu qu
  have seen0 : Moored u s.mark.lost (3 * c.n) := (end_K lo hu).2.2.2.2.2
  have g := end_K lo hu
  obtain ⟨g1, ⟨g2, g3⟩, -, g4, -, g5⟩ := g
  rw [hΩ s p0] at g1
  have Fl := bare_beneath ba3 ba2 g1
  rw [rowS] at Fl
  have FB : FitsInZ (ball R) (kSteps x N) B u := beneath_fits B3 B2 (fun v hv => ⟨B4.trans (ball1 v hv).1, (ball1 v hv).2.trans B5⟩) Fl rowB.ge
  have hΩ1 : ∀ j, B.o ≤ j → j ≤ B.o + c.lam → B.Γ.p j ∈ {v | ∃ j, B.o ≤ j ∧ j ≤ B.o + c.lam ∧ v = B.Γ.p j} := fun j j1 j2 => ⟨j, j1, j2, rfl⟩
  have FS : FitsIn {v | ∃ j, B.o ≤ j ∧ j ≤ B.o + c.lam ∧ v = B.Γ.p j} (kSteps x N) B u := FB.strong (by rintro v ⟨j, j1, j2, rfl⟩; exact (inB j j1 j2).1) fun X d d6 h1 h2 q => by
    obtain ⟨j, j1, j2, rfl⟩ := h1
    obtain ⟨j', j1', j2', h2⟩ := h2
    have y := congrArg Prod.snd h2
    have y : (B.Γ.p j).2 + (U d).2 = (B.Γ.p j').2 := y
    rw [pk j (by omega), pk j' (by omega)] at y
    have y : -(a : ℤ) + (U d).2 = -(a : ℤ) := y
    have q := kSteps_dir _ (q (Win.stp (org (B.Γ.p j) d 0) d) (fine_iff.2 ⟨0, by norm_num, rfl⟩))
    interval_cases d <;> simp only [U] at y <;> first | omega | exact q rfl
  have up : ∃ d, (d = 1 ∨ d = 2) ∧ ∀ q ∈ fine (B.Γ.p B.o) d, q ∈ kSteps x N := by
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [← B2, B1]
    rcases k.step a' with h | h
    · exact ⟨1, Or.inl rfl, fun q hq => ⟨a', 1, by omega, by norm_num, Prod.ext (by change x (a' + 1) + 0 = x a'; omega) (by change -((a' + 1 : ℕ) : ℤ) + 1 = -(a' : ℤ); push_cast; ring), hq⟩⟩
    · exact ⟨2, Or.inr rfl, fun q hq => ⟨a', 2, by omega, by norm_num, Prod.ext (by change x (a' + 1) + -1 = x a'; omega) (by change -((a' + 1 : ℕ) : ℤ) + 1 = -(a' : ℤ); push_cast; ring), hq⟩⟩
  have inK : ∀ i, ∀ q ∈ kSteps x N, q ∈ (u.cuts (B.rowSteps i)).M := fun i q hq => (Cell.mem_cuts _ _).2 (Or.inl (g3 q hq))
  have high : ∀ i, i < 3 * c.lam → ∀ T ∈ (u.cuts (B.rowSteps i)).win (B.rowStep i), T.1.2 ≤ -3 * (a : ℤ) + 6 := fun i hi T hT => by
    rw [mid i hi] at hT
    have q : T.1.2 ≤ -((3 * a : ℕ) : ℤ) + 6 := (win_rows (by norm_num) hT).2
    push_cast at q; omega
  have away : ∀ i, i < 3 * c.lam → FarFrom m.e₀ ((u.cuts (B.rowSteps i)).win (B.rowStep i)) := fun i hi => by
    rw [e0]; exact far_low fun T hT => by have := high i hi T hT; omega
  have run := run_row (m := m) (fs := List.replicate (3 * c.lam) f₁) B3 FS hl hΩ1 B2 kSteps_dir (by simp) (fun i hi T hT e => away i hi m.e₀ (ends_self _) T e hT) fun i h => by
    have hi : i < 3 * c.lam := by simpa using h
    obtain ⟨A, C, j, l⟩ := row_wide B3 (Fl.mono rowB.ge) hl g4 (whole_k x N) kSteps_dir g3 inB up hi
    rw [List.getElem_replicate]; exact hm _ _ A C j l fun T hT h => by have q1 := (core_small T hT).2.2.1; have q2 := high i hi T h; omega
  have MoG : ∀ L', Moored u L' (3 * c.n) → ∀ i, i ≤ 3 * c.lam → Moored (u.cuts (B.rowSteps i)) L' (3 * c.n) := fun L' seen i hi => by
    refine moored_cuts (B.rowSteps i) u (fun v hv => ?_) (fun j hj T hT => ?_) seen
    · obtain ⟨r, -, rfl⟩ := List.mem_map.1 hv; change 0 < 6; norm_num
    · have hj' : j < i := by simpa [Board.rowSteps] using hj
      rw [rowSteps_take hj'.le, rowSteps_get hj] at hT
      have q := (clear_row B3 FS hl hΩ1 (by omega)).tri T hT
      rwa [Cell.cuts_U] at q
  have Mo := MoG L seen
  have Mo0 := MoG _ seen0
  obtain ⟨qL, qV⟩ := row_clean k mid g3 (show 8 ≤ a by omega) aN RN qu
  have held : ∀ i, Cell.Held m.e₀ (u.cuts (B.rowSteps i)) := fun i => g2.mono (Cell.cuts_U _ _) fun y hy => (Cell.mem_cuts _ _).2 (Or.inl hy)
  have Fc : ∀ i, i ≤ 3 * c.lam → ∀ r, -(a : ℤ) < r → Beneath (ball R) (kSteps x N) r (u.cuts (B.rowSteps i)) := fun i hi r hr => (Fl.mono hr.le).cuts fun v hv => by
    obtain ⟨j, j1, rfl⟩ := List.mem_map.1 hv
    have j1 := List.mem_range.1 j1
    have q : (B.Γ.p (B.o + j / 3)).2 = -(a : ℤ) := congrArg Prod.snd (pk _ (by omega))
    refine ⟨_, 0, by norm_num, fine_iff.2 ⟨j % 3, Nat.mod_lt _ (by norm_num), rfl⟩, by rw [q]; exact hr, ?_⟩
    change (B.Γ.p (B.o + j / 3)).2 + 0 < r; rw [q]; omega
  refine ⟨B.rowSteps (3 * c.lam), List.replicate (3 * c.lam) f₁, _, _, run, by rw [List.map_replicate, List.prod_replicate]; exact hps, by rw [Cell.losts_length]; simp [Board.rowSteps], fun l hl' => ?_, Cell.cuts_U _ _, ?_, qV⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hl'
    have hj' : j < 3 * c.lam := by rw [Cell.losts_length] at hj; simpa [Board.rowSteps] using hj
    rw [Cell.losts_get, rowSteps_take hj'.le, rowSteps_get]
    have o3 : B.o + j / 3 < B.o + c.lam := by omega
    have nx : B.Γ.p (B.o + j / 3) + U 0 = B.Γ.p (B.o + j / 3 + 1) := by rw [B.Γ.step _ (by omega), B3]; rfl
    refine ⟨⟨start_end s1 ?_, by obtain ⟨T, hT, -⟩ := end_pt (u.cuts (B.rowSteps j)) (B.Γ.p (B.o + j / 3)) (d := 0) (r := j % 3) (by norm_num) (Nat.mod_lt _ (by norm_num)); exact ⟨T, Or.inr hT, by have q := (clear_row B3 FS hl hΩ1 hj').tri T hT; rwa [Cell.cuts_U] at q⟩⟩, qL j hj'⟩
    refine ⟨?_, ⟨(held j).lose (away j hj'), fun q hq => ⟨inK j q hq, ?_⟩⟩, fun h => absurd h (by rw [s2]; norm_num), (rows_coarse g4 j).lose _, fun ns => absurd s1 ns, ?_⟩
    · rw [hΩ T2 s2]
      refine beneath_fits (r := -(a : ℤ) + 5) s6 s5 (fun v hv => ⟨s7.trans (ball1 v hv).1, (ball1 v hv).2.trans s8⟩) ((Fc j hj'.le _ (by omega)).lose fun T hT => ?_) (by rw [rowT]; omega)
      have := high j hj' T hT; omega
    · rw [mid j hj']; exact keep_row k (by omega) aN (inK j) q hq
    · rw [s4]
      refine (moored_lose (opn_row B3 FS hl hΩ1 B2 kSteps_dir hj') (end_pt _ (B.Γ.p (B.o + j / 3)) (d := 0) (r := j % 3) (by norm_num) (Nat.mod_lt _ (by norm_num))) (Mo0 j hj'.le)).mono (Set.union_subset_union (fun y hy => hy) ?_)
      rintro y rfl
      rw [nx, t1]
      refine ⟨B.o + j / 3, if j % 3 = 0 then 1 else 2, ?_, ?_, ?_, ?_⟩
      · change B.a ≤ _; omega
      · change _ < B.o + c.lam; exact o3
      · split_ifs <;> simp
      · split_ifs <;> rfl
  · have rowG : ∀ j, j ≤ T1.B.n → (T1.B.Γ.p j).2 = -(a : ℤ) := by rw [t1]; exact fun j hj => congrArg Prod.snd (pk j hj)
    have aT : T1.B.a ≤ T1.B.n := by have := T1.B.a_le; have := T1.B.o_lt; omega
    refine Or.inl ⟨⟨?_, ⟨held _, inK _⟩, fun h => absurd h (by rw [t4]; norm_num), rows_coarse g4 _, fun _ i hi => absurd hi (by rw [t2]; omega), by rw [t3]; exact Mo _ le_rfl⟩, fun _ _ => ⟨fun j j1 j2 => ?_, ?_⟩⟩
    · rw [hΩ T1 t4, t1]; exact FB.go (fits_row B3 FB.strip hl (fun j j1 j2 => (inB j j1 j2).1) (by omega))
    · rw [rowG j (by have := T1.B.o_lt; omega), rowG _ aT]; omega
    · rw [hΩ T1 t4, rowG _ aT, t5]; exact Fc _ le_rfl _ (by push_cast; omega)

/-- **`BeginR` for the fitting states with the clean part**, for every invariant `I` that follows from `InvW x n` in phase 0 (before: `I = InvW x n`) -/
theorem begin_Q {I : Inv} (hI : ∀ A B L, InvW x c.n 0 A B L → I 0 A B L) (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (ps0 : 0 < c.ps) (ps1 : c.ps < 1) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) (K5 : 5 ≤ c.K₂)
    (n6 : 8 ≤ c.n / 1048576) (hR : c.n + 2 ≤ (R : ℝ)) {N : ℕ} (hN : c.n ≤ N) (RN : R + 5 ≤ (N : ℤ)) (e0 : m.e₀ = ((0, 0), 1)) {f₁ : ℝ} (hm : ∀ z w A C j, LooksWideW A C j z w → OffCore (z.win w) → m.Num z w f₁) (hps : (1 - f₁) ^ (3 * c.lam) = c.ps) :
    BeginR c K Kf (lawI c K Kf (lawF f c.n) x W I) m.ens (fitEndQ R (kSteps x N) m) := by
  classical
  intro C s st p0
  obtain ⟨a, a1, ea⟩ := s.legal.1.2.1 st
  obtain ⟨ba1, ba2, ba3⟩ := s.legal.2.1 st
  have rowS : (s.B.Γ.p 0).2 = -(a : ℤ) := ((bare_row ba3 s.B.a (by have := s.B.a_le; have := s.B.o_lt; omega))).symm.trans (congrArg Prod.snd ea)
  obtain ⟨T1, T2, fr, ⟨t4, -, t6, -⟩, ⟨s1, s2, s3, s4, -⟩, run⟩ := begin_free (Ω := regP R x) P Rm hη hK hK₀ l3 lf ps0 ps1 k wK K5 n6 hR hN RN e0 (fun s q => regP_zero q) hm hps s st p0 (startL x a)
    (fun lo u hu qu T hT => by
      obtain ⟨g1, -, -, g4, -, -⟩ := end_K lo hu
      rw [regP_zero p0] at g1
      have Fl := bare_beneath ba3 ba2 g1
      rw [rowS] at Fl
      obtain ⟨y, y1, y2⟩ := clean_lost k hR g4 Fl qu hT
      exact ⟨T, Relation.ReflTransGen.refl, y, y1, y2⟩)
    (fun t q1 q2 q3 q4 q5 q6 => by
      have g0 : t.B.g = 0 := by rw [t.dir_eq, if_pos (by omega), q1]; rfl
      have li := t.legal.2.2.2.1 q2 (by omega)
      rw [g0] at li
      rw [q1, q6]
      exact hI _ _ _ (inv_first k g0 q5 (q3.trans ea) li q4 fun y hy => Or.inr hy))
  have two : ∀ j : Fin 7, (if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0) = (if j = 6 then c.ps else 0) + (if j = 0 then 1 - c.ps else 0) := fun j => by
    by_cases h : j = 6
    · subst h; simp
    · simp [h]
  have one : ∑ j : Fin 7, (if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0) = 1 := by
    rw [Finset.sum_congr rfl (fun j _ => two j), Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]; ring
  let D : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7) := ⟨fun _ j => if j = 6 then c.ps else if j = 0 then 1 - c.ps else 0, fun _ j => if j = 6 then T1 else T2, fun _ j => by split_ifs <;> linarith, fun _ => one⟩
  have q6 : D.p s 6 = c.ps := show (if (6 : Fin 7) = 6 then c.ps else if (6 : Fin 7) = 0 then 1 - c.ps else 0) = c.ps from if_pos rfl
  have win : ∀ Wn : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Prop, Wn (D.next s 6) → c.ps ≤ (ruleOf D).chance Wn s := fun Wn hW => by
    unfold Coins.chance
    have q := Finset.single_le_sum (f := fun j => if Wn (D.next s j) then D.p s j else 0) (fun j _ => by split_ifs; exacts [D.p_nonneg s j, le_rfl]) (Finset.mem_univ (6 : Fin 7))
    simp only [if_pos hW] at q
    exact le_trans (le_of_eq q6.symm) q
  refine ⟨D, win (fun t => ¬ t.start) ?_, fun i => ?_, fun lo => ?_⟩
  · rw [show D.next s 6 = T1 from show (if (6 : Fin 7) = 6 then T1 else T2) = T1 from if_pos rfl]; exact t6
  · by_cases i6 : i = 6
    · left; subst i6; rw [show D.next s 6 = T1 from show (if (6 : Fin 7) = 6 then T1 else T2) = T1 from if_pos rfl]; exact fr D
    · right
      have e : D.next s i = T2 := show (if i = 6 then T1 else T2) = T2 from if_neg i6
      rw [e]; exact ⟨s1, s2, by linarith, s4⟩
  refine Ensemble.real_start (win := 6) ps0 ps1 q6 fun u hu => ?_
  obtain ⟨hu, qu⟩ := hu
  rw [p0] at qu
  obtain ⟨ws, fs, ls, v, r, e, -, a, -, b, bq⟩ := run lo u hu qu
  refine ⟨ws, fs, ls, v, r, e, fun i i6 l hl => ?_, ?_⟩
  · rw [show D.next s i = T2 from show (if i = 6 then T1 else T2) = T2 from if_neg i6]; exact ⟨(a l hl).1.1, by rw [s2]; exact (a l hl).2⟩
  · rw [show D.next s 6 = T1 from show (if (6 : Fin 7) = 6 then T1 else T2) = T1 from if_pos rfl]; exact ⟨b, by rw [t4]; exact bq⟩
end

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ pc n f₁ : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

/-- **the field `begins`**, for every invariant that follows from `InvW x n` in phase 0 -/
theorem begins_of {I : Inv} (hI : ∀ A B L, InvW x n 0 A B L → I 0 A B L) (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e1 : (1 : ℝ) ≤ ℓ.eta) (e6 : (ℓ.eta : ℝ) ≤ 1000000) (j0 : 0 ≤ J) (hn : farL lam ≤ n) (k : KLine x w) (wl : w + 6 ≤ lam) (l3 : 3 ≤ lam) (f0 : 0 < f₁) (f1 : f₁ < 1) :
    ∀ m : Model, Cored (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n))) f₁ m → BeginR (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n) lam x w I) m.ens
      (fitW (radF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n)) (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n)))) := by
  intro m M
  have P' := fareG Fl Up Ab
  have q0 : 0 < 1 - f₁ := by linarith
  have ps0 : 0 < (1 - f₁) ^ (3 * lam) := pow_pos q0 _
  have ps1 : (1 - f₁) ^ (3 * lam) < 1 := pow_lt_one₀ q0.le (by linarith) (by omega)
  have Rm : Room (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  obtain ⟨-, -, -, a4, -, -, -, -⟩ := consts e1 e6 hn k.w0 wl
  have lr : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have hn' : 1048576 * ((lam : ℝ) + 73) ≤ n := hn
  have n6 : (8 : ℝ) ≤ n / 1048576 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have n0 : 0 < n := by linarith
  have cc : ((⌈n⌉₊ : ℕ) : ℤ) = ⌈n⌉ := Int.natCast_ceil_eq_ceil n0.le
  have hR : n + 2 ≤ ((⌈n⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil n]
  exact begin_W (show LegK (kSteps x (⌈n⌉₊ + 11)) from leg_k k (by omega)) M (begin_Q (f₁ := f₁) hI P' Rm rfl le_rfl le_rfl l3 (show (lam : ℝ) ≤ lam + 14 by linarith) ps0 ps1 k a4 (show (5 : ℝ) ≤ lam + 14 * ℓ.eta + 16 by linarith) n6 hR
    (show n ≤ ((⌈n⌉₊ + 11 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil n]) (show ⌈n⌉ + 2 + 5 ≤ ((⌈n⌉₊ + 11 : ℕ) : ℤ) by push_cast; omega) M.e0 (fun z w A C j l o => (M.num z w f₁).2 ⟨o, Or.inr ⟨⟨A, C, j, l⟩, rfl⟩⟩) rfl)

/-- the field `begins` for `I = InvW x n` -/
theorem begins_I (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e1 : (1 : ℝ) ≤ ℓ.eta) (e6 : (ℓ.eta : ℝ) ≤ 1000000) (j0 : 0 ≤ J) (hn : farL lam ≤ n) (k : KLine x w) (wl : w + 6 ≤ lam) (l3 : 3 ≤ lam) (f0 : 0 < f₁) (f1 : f₁ < 1) :
    ∀ m : Model, Cored (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n))) f₁ m → BeginR (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n) lam x w (InvW x n)) m.ens
      (fitW (radF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n)) (kSteps x (rowsF (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) pc n)))) :=
  begins_of (fun _ _ _ h => h) Fl Up Ab e1 e6 j0 hn k wl l3 f0 f1

end

end KagomeFront

#print axioms KagomeFront.begins_of
#print axioms KagomeFront.begins_I
