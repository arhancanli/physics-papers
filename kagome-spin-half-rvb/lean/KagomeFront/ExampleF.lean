/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.FailProof
import KagomeFront.SaneI

/-! # Examples: the premises of `begin_end` and `fail_end` are met together

`example_chain`: a start and a state of the model that fits it; the completed first ray; a loss and the next start; a second try that has FAILED, with a lost cell in the region; the start after it.  All of them fit in the sense of `fitEnd`.
`above_dropped`: a recorded point above the row of a start is a corner of no lost triangle of any fitting state, so nothing is forgotten when it is dropped. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-! ## 1. Points above the row -/

theorem near_of {p : ℤ × ℤ} {T : Tri} (i j : ℤ) (b : Bool) (h : ((i, j), b) ∈ patch 0) (e : T = ((p.1 + i, p.2 + j), b)) : Near p 0 T := by
  subst e; unfold Near; simpa using h

/-- a step inside a coarse triangle that begins at the point `1` or `2` of a horizontal edge, or ends there, lies on no coarse edge -/
theorem inner_step {A B ρ : ℤ} (hρ : ρ = 1 ∨ ρ = 2) {X' : ℤ × ℤ} {e : ℕ} (e6 : e < 6) : ((3 * A + ρ, 3 * B), 1) ∉ fine X' e ∧ ((3 * A + ρ + 1, 3 * B - 1), 2) ∉ fine X' e := by
  constructor <;> intro h <;> obtain ⟨j, j3, h⟩ := fine_iff.1 h <;> interval_cases e <;> interval_cases j <;> simp [Win.stp, org, go, U] at h <;> omega

/-- **no lost triangle at the recorded points of an open horizontal edge** -/
theorem row_free {u : Cell} (co : u.Coarse) {X : ℤ × ℤ} (op : u.Open X 0) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = 2) {T : Tri} (hT : T ∈ u.U) : third X (X + U 0) ρ ∉ corners T := by
  intro h
  have y0 : third X (X + U 0) ρ = (3 * X.1 + ρ, 3 * X.2) := by unfold third; exact Prod.ext (by change 3 * X.1 + ρ * (X.1 + 1 - X.1) = _; ring) (by change 3 * X.2 + ρ * (X.2 + 0 - X.2) = _; ring)
  rw [y0] at h
  have o : ∀ t : ℕ, org X 0 t = (3 * X.1 + t, 3 * X.2) := fun t => Prod.ext (by change 3 * X.1 + (t : ℤ) * 1 = _; ring) (by change 3 * X.2 + (t : ℤ) * 0 = _; ring)
  have w : ∀ t : ℕ, t < 3 → ∀ T', InWin (u.add (own X 0 t)).M (org X 0 t) 0 T' → T' ∉ u.U := fun t ht T' h' => (op t ht).tri T' h'
  have cs : ∀ t : ℕ, ∀ s ∈ (u.add (own X 0 t)).M, ∃ X' e, e < 6 ∧ s ∈ fine X' e := fun t s hs => by
    have q : s ∈ u.M ∨ s ∈ own X 0 t := by first | exact hs | exact hs.symm
    rcases q with q | q
    · exact co s q
    · exact ⟨X, 0, by norm_num, List.mem_of_mem_take q⟩
  have st : ∀ t : ℕ, Win.stp (org X 0 t) 0 = ((3 * X.1 + t, 3 * X.2), 0) := fun t => by rw [o]; rfl
  obtain ⟨n, n1, n2, rfl⟩ : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 2 ∧ ρ = n := by rcases hρ with rfl | rfl; exacts [⟨1, le_rfl, by norm_num, rfl⟩, ⟨2, by norm_num, le_rfl, rfl⟩]
  have up : InWin (u.add (own X 0 n)).M (org X 0 n) 0 ((3 * X.1 + n, 3 * X.2), true) := InWin.seed _ (near_of 0 0 true (by decide) (by rw [o]; simp)) (by rw [st]; simp [sides])
  have dn : InWin (u.add (own X 0 n)).M (org X 0 n) 0 ((3 * X.1 + n + 1, 3 * X.2 - 1), false) := InWin.seed _ (near_of 1 (-1) false (by decide) (by rw [o]; simp; ring)) (by rw [st]; simp [sides])
  obtain ⟨⟨a, b⟩, t⟩ := T
  cases t
  · rcases h with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine w n (by omega) _ (InWin.pass _ _ ((3 * X.1 + n, 3 * X.2), 1) up (by simp [sides]) (fun q => ?_) (by simp [sides]) (near_of 0 0 false (by decide) (by rw [o]; simp))) hT
      obtain ⟨X', e, e6, q⟩ := cs n _ q; exact (inner_step hρ e6).1 q
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : a = 3 * X.1 + n := h1.symm
      obtain rfl : b = 3 * X.2 - 1 := by have : 3 * X.2 = b + 1 := h2; omega
      refine w (n - 1) (by omega) _ (InWin.seed _ (near_of 1 (-1) false (by decide) ?_) ?_) hT
      · rw [o]; refine Prod.ext (Prod.ext ?_ ?_) rfl <;> push_cast [Nat.cast_sub n1] <;> ring
      · rw [st]; simp [sides, Nat.cast_sub n1]; ring
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : a = 3 * X.1 + n + 1 := by have : 3 * X.1 + (n : ℤ) = a - 1 := h1; omega
      obtain rfl : b = 3 * X.2 - 1 := by have : 3 * X.2 = b + 1 := h2; omega
      exact w n (by omega) _ dn hT
  · rcases h with h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact w n (by omega) _ up hT
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : a = 3 * X.1 + n := h1.symm
      obtain rfl : b = 3 * X.2 - 1 := by have : 3 * X.2 = b + 1 := h2; omega
      refine w n (by omega) _ (InWin.pass _ _ ((3 * X.1 + n + 1, 3 * X.2 - 1), 2) dn (by simp [sides]) (fun q => ?_) (by simp [sides]) (near_of 0 (-1) true (by decide) (by rw [o]; simp; ring))) hT
      obtain ⟨X', e, e6, q⟩ := cs n _ q; exact (inner_step hρ e6).2 q
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      obtain rfl : a = 3 * X.1 + n - 1 := by have : 3 * X.1 + (n : ℤ) = a + 1 := h1; omega
      obtain rfl : b = 3 * X.2 := h2.symm
      refine w (n - 1) (by omega) _ (InWin.seed _ (near_of 0 0 true (by decide) ?_) ?_) hT
      · rw [o]; refine Prod.ext (Prod.ext ?_ ?_) rfl <;> push_cast [Nat.cast_sub n1] <;> ring
      · rw [st]; simp [sides, Nat.cast_sub n1]; ring

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {Ω : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set (ℤ × ℤ)}

/-- **a state with a lost triangle at a recorded point above the row does not fit the start** -/
theorem above_unfit (hK : ∀ e ∈ K₀, e.2 ≠ 0) {s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)} (st : s.start) {X : ℤ × ℤ} (h1 : X ∈ Ω s) (h2 : X + U 0 ∈ Ω s) (r : (s.B.Γ.p s.B.a).2 ≤ X.2) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = 2)
    {u : Cell} (hu : u ∈ fitK Ω K₀ m s) : ∀ T ∈ u.U, third X (X + U 0) ρ ∉ corners T := fun T hT => by
  obtain ⟨-, ao, D0⟩ := s.legal.2.1 st
  have F := bare_beneath D0 ao hu.1
  rw [← bare_row D0 s.B.a (by have := s.B.a_le; have := s.B.o_lt; omega)] at F
  refine row_free hu.2.2.2.1 (by_contra fun o => ?_) hρ hT
  rcases F.opn X 0 (by norm_num) h1 h2 (fun q => hK _ (q _ (fine_iff.2 ⟨0, by norm_num, rfl⟩)) rfl) o with k | k
  · omega
  · have : (X + U 0).2 = X.2 := by change X.2 + 0 = _; ring
    omega

/-- **so such a point is dropped when the try begins**, and no lost triangle is forgotten (`moored_seen`) -/
theorem above_dropped (hK : ∀ e ∈ K₀, e.2 ≠ 0) {s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)} (st : s.start) {X : ℤ × ℤ} (h1 : X ∈ Ω s) (h2 : X + U 0 ∈ Ω s) (r : (s.B.Γ.p s.B.a).2 ≤ X.2) {ρ : ℤ} (hρ : ρ = 1 ∨ ρ = 2) :
    third X (X + U 0) ρ ∉ seenLost Ω K₀ m s := fun ⟨_, _, hu, T, hT, q⟩ => above_unfit hK st h1 h2 r hρ hu T hT q

/-- a try that has only its first ray is at most `lam` deep -/
theorem depth_row {T : State c K Kf (lawI c K Kf (lawF f c.n) x W I)} (C : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7)) (p0 : T.ph = 0) {l : ℕ} (ho : T.B.o = T.B.a + l) : (ruleOf C).depth T ≤ l := by
  have g0 : T.B.g = 0 := by rw [T.dir_eq, if_pos (by omega), p0]; rfl
  unfold Rule.depth
  rw [show (ruleOf C).dir T = 0 from (if_pos (show T.ph ≤ 5 by omega)).trans (by change ((T.ph : ℕ) : ℤ) = 0; rw [p0]; rfl)]
  change av 0 (T.B.Γ.p T.B.n) - ((T.B.rr : ℤ) : ℝ) - av 0 (T.B.Γ.p T.B.a) ≤ l
  obtain ⟨j, k1, k2, k3⟩ := T.B.top_at
  have e : T.B.rr = advance T.B.g (T.B.Γ.p T.B.n) - T.B.top := rfl
  have q := (abs_le.1 (T.B.Γ.near 0 k1 (show j ≤ T.B.a + l by omega) (by have := T.B.o_lt; omega))).2
  rw [g0] at k3 e
  rw [e, ← k3]
  unfold av at q ⊢
  push_cast at q ⊢; linarith
end

/-! ## 2. The region, the start -/

/-- the region: the hexagon round `e_0`; nothing in phase 7 -/
noncomputable def reg {c : Params} {K Kf : ℝ} {Λ : Law} (R : ℤ) (s : State c K Kf Λ) : Set (ℤ × ℤ) := if s.ph = 7 then ∅ else ball R
theorem reg_ball {c : Params} {K Kf : ℝ} {Λ : Law} {R : ℤ} {s : State c K Kf Λ} (h : s.ph ≠ 7) : reg R s = ball R := if_neg h

/-- **the start cell fits every start**: `K'` is cut, and everything outside the region is lost -/
theorem start_cell {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {m : Model} {R : ℤ} (k : KLine x w) (e0 : m.e₀ = ((0, 0), 1)) {N : ℕ} (N1 : 1 ≤ N) (R0 : 0 ≤ R) (hR : 3 * c.n ≤ ((3 * R + 12 : ℤ) : ℝ))
    (s : State c K Kf (lawI c K Kf Λ x W I)) (st : s.start) (p0 : s.ph = 0) : (⟨outside R, kSteps x N⟩ : Cell) ∈ fitEnd (reg R) (kSteps x N) m s :=
  start_end st (lost_K (start_lost (start_arm st (start_in s st p0 (reg_ball (by omega)).subset (by rw [e0]; exact held_start k N1 R0)) (whole_k x N).1) hR))

/-! ## 3. One chain of states -/

/-- a model with the same ratio everywhere; every coin is 1/2 -/
noncomputable def flat : Model where
  e₀ := ((0, 0), 1)
  R := fun _ => {1}
  Num := fun _ _ f => f = 1 / 2
  num := by rintro _ _ f rfl; norm_num
  split := fun _ _ f _ _ y hy => ⟨1, rfl, 1, rfl, by rw [show y = 1 from hy]; ring⟩

section chain
variable {ℓ : Gen.Line}

/-- the line `K'` of the example -/
def xH (j : ℕ) : ℤ := ((j : ℤ) + 1) / 2
/-- the constants of the theorem with `c_2 = 2`, `f_1 = 1/2` -/
noncomputable abbrev cE (ℓ : Gen.Line) (J J₀ δ : ℝ) (lam : ℕ) (pc n : ℝ) : Params := cstL ℓ J J₀ δ 2 lam ((1 - 1 / 2 : ℝ) ^ (3 * lam)) pc n
noncomputable abbrev WalkE (ℓ : Gen.Line) (J J₀ δ : ℝ) (lam : ℕ) (pc n : ℝ) := LineWalk ℓ (cE ℓ J J₀ δ lam pc n) (wideL lam) (lawL ℓ (cE ℓ J J₀ δ lam pc n) lam xH 1 fun _ _ _ _ => True)
noncomputable abbrev fitE {J J₀ δ : ℝ} {lam : ℕ} {pc n : ℝ} (s : WalkE ℓ J J₀ δ lam pc n) : Set Cell := fitEnd (reg (⌈n⌉ + 2)) (kSteps xH ⌈n⌉₊) flat s

/-- **the premises hold together**, for every line, every size from `farL lam` on and any set `L` of recorded points at the beginning -/
theorem example_chain (Fl : ℓ.Full) (Up : ℓ.Upper) (Ab : ℓ.Above) (e6 : ℓ.eta ≤ 1000000) {J J₀ δ pc n : ℝ} {lam : ℕ} (j0 : 0 ≤ J) (l7 : 7 ≤ lam) (hn : farL lam ≤ n) {a : ℕ} (ha : n / 1048576 + 5 ≤ xH a) (an : (a : ℝ) ≤ n / 4) (L : Set (ℤ × ℤ)) :
    ∃ (s T s' T' t : WalkE ℓ J J₀ δ lam pc n) (u v l v' : Cell), (s.start ∧ s.ph = 0 ∧ ¬ s.Low ∧ s.mark.lost = L ∧ s.B.Γ.p s.B.a = kn xH a ∧ u ∈ fitE s) ∧ (¬ T.start ∧ T.ph = 0 ∧ T.B.o = T.B.a + lam ∧ v ∈ fitE T) ∧
      (∀ X : ℤ × ℤ, X ∈ ball (⌈n⌉ + 2) → X + U 0 ∈ ball (⌈n⌉ + 2) → -(a : ℤ) ≤ X.2 → ∀ ρ : ℤ, ρ = 1 ∨ ρ = 2 → third X (X + U 0) ρ ∉ T.mark.lost ∧ ∀ q ∈ fitE s, ∀ Y ∈ q.U, third X (X + U 0) ρ ∉ corners Y) ∧
      (s'.start ∧ ¬ s'.Low ∧ l ∈ fitE s' ∧ ∃ Y ∈ l.U, Y ∉ outside (⌈n⌉ + 2)) ∧ ((ruleOf (Coins.still _)).failed (cE ℓ J J₀ δ lam pc n) T' ∧ ¬ T'.Low ∧ v' ∈ fitE T' ∧ ∃ Y ∈ v'.U, Y ∉ outside (⌈n⌉ + 2)) ∧ (t.start ∧ t.ph = 0 ∧ v' ∈ fitE t ∧ fitE T' ⊆ fitE t) := by
  have P := fareG Fl Up Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  have Rm : Room (cE ℓ J J₀ δ lam pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 j0 hn
  have k : KLine xH 1 := kline_half
  obtain ⟨-, -, -, a4, a5, -, -, a8⟩ := consts (w := 1) e1 e6' hn (by norm_num) (by omega)
  have lr : (7 : ℝ) ≤ lam := by exact_mod_cast l7
  have hn' : 1048576 * ((lam : ℝ) + 73) ≤ n := hn
  have n6 : (6 : ℝ) ≤ n / 1048576 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have n0 : 0 < n := by linarith
  have ps0 : (0 : ℝ) < (1 - 1 / 2 : ℝ) ^ (3 * lam) := by positivity
  have ps1 : (1 - 1 / 2 : ℝ) ^ (3 * lam) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hR : n + 2 ≤ ((⌈n⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith [Int.le_ceil n]
  have hΩ : ∀ s : WalkE ℓ J J₀ δ lam pc n, s.ph = 0 → reg (⌈n⌉ + 2) s = ball (⌈n⌉ + 2) := fun s p => reg_ball (by omega)
  have core := fun (s : WalkE ℓ J J₀ δ lam pc n) (st : s.start) (p0 : s.ph = 0) => begin_core (m := flat) (N := ⌈n⌉₊) (R := ⌈n⌉ + 2) (Ω := reg (⌈n⌉ + 2)) (I := fun _ _ _ _ => True) (f₁ := 1 / 2) (W := 1 + 6) P Rm rfl le_rfl le_rfl (show 3 ≤ lam by omega)
    (show (lam : ℝ) ≤ lam + 14 by linarith) ps0 ps1 k a4 (show (5 : ℝ) ≤ lam + 14 * ℓ.eta + 16 by linarith) n6 hR (Nat.le_ceil n) rfl hΩ (fun _ _ _ _ _ _ => rfl) rfl s st p0 fun _ _ _ _ _ _ _ => trivial
  obtain ⟨s, s1, s2, s3, s4, -⟩ := start_wide (c := cE ℓ J J₀ δ lam pc n) (K := 14 * (ℓ.eta : ℝ)) (Kf := wideL lam) (f := costG ℓ) (W := 1 + 6) (I := fun _ _ _ _ => True) k a4 (a := a) (by
    have : (1 : ℝ) ≤ xH a := by linarith
    exact_mod_cast this) an L 0
  have sa : av 0 (s.B.Γ.p s.B.a) = xH a := by rw [s3, av0_kn]
  have sl : ¬ s.Low := fun h => by have h := h.2; rw [sa] at h; change (xH a : ℝ) < n / 1048576 at h; linarith
  have R0 : 0 ≤ ⌈n⌉ + 2 := by have := Int.ceil_pos.2 n0; omega
  have hu := start_cell (m := flat) (N := ⌈n⌉₊) k rfl (Nat.one_le_ceil_iff.2 n0) R0 (by change 3 * n ≤ _; push_cast; linarith [Int.le_ceil n]) s s1 s2
  obtain ⟨T, s', fr, ⟨t1, t2, t3, t4, t5, t6, t7⟩, ⟨p1, p2, p3, p4, p5⟩, run⟩ := core s s1 s2
  obtain ⟨ws, fs, ls, v, r, -, len, hl, vU, hv⟩ := run sl _ hu
  obtain ⟨l, l1⟩ : ∃ l, l ∈ ls := List.exists_mem_of_length_pos (by rw [len]; change 0 < 3 * lam; omega)
  obtain ⟨l2, Y, Y1, Y2⟩ := hl l l1
  have sl' : ¬ s'.Low := fun h => by have h := h.2; rw [sa] at p3; change _ < n / 1048576 at h; linarith
  obtain ⟨T', s'', fr', ⟨q1, q2, q3, q4, q5, q6, q7⟩, -, run'⟩ := core s' p1 p2
  obtain ⟨ws', fs', ls', v', r', -, -, -, vU', hv'⟩ := run' sl' l l2
  have fa : (ruleOf (Coins.still _)).failed (cE ℓ J J₀ δ lam pc n) T' := ⟨q1, q3, Or.inr (by
    have d := depth_row (Coins.still _) q1 q4
    refine lt_of_le_of_lt d ?_
    change (lam : ℝ) < 2 * (lam + ((T'.clock : ℕ) : ℝ))
    rw [q2]; push_cast; linarith)⟩
  have lo' : ¬ T'.Low := fun h => sl' ⟨p2, by have h := h.2; rw [q5] at h; exact h⟩
  obtain ⟨D, hD⟩ := fail_end (m := flat) (K₀ := kSteps xH ⌈n⌉₊) (R := ⌈n⌉ + 2) (Ω := reg (⌈n⌉ + 2)) k (show ((1 : ℤ) : ℝ) + 6 ≤ lam + 14 * ℓ.eta + 16 by push_cast; linarith) a8 n6 hΩ (Coins.still _) T' fa
  refine ⟨s, T, s', T', D.next T' 0, _, v, l, v', ⟨s1, s2, sl, s4, s3, hu⟩, ⟨t3, t1, t4, hv⟩, fun X h1 h2 h3 ρ hρ => ?_, ⟨p1, sl', l2, Y, Y1, Y2⟩, ⟨fa, lo', hv', Y, by rw [vU']; exact Y1, Y2⟩, (hD 0).1, (hD 0).2.1, (hD 0).2.2.2.2 hv', (hD 0).2.2.2.2⟩
  have g1 : X ∈ reg (⌈n⌉ + 2) s := by rw [hΩ s s2]; exact h1
  have g2 : X + U 0 ∈ reg (⌈n⌉ + 2) s := by rw [hΩ s s2]; exact h2
  have row : (s.B.Γ.p s.B.a).2 ≤ X.2 := by rw [s3]; exact h3
  exact ⟨by rw [t7]; exact above_dropped kSteps_dir s1 g1 g2 row hρ, fun q hq => above_unfit kSteps_dir s1 g1 g2 row hρ (end_K sl hq)⟩
end chain

/-- **with numbers, line A**: `lam = 100`, `n = 2^28`, the try begins in the row 2000; recorded at the beginning is one point above that row -/
theorem example_A : ∃ (s T s' T' t : WalkE Gen.lA 1000000000 1000000000 1 100 (1 / 2) 268435456) (u v l v' : Cell), (s.start ∧ s.mark.lost = {third (0, -1000) ((0, -1000) + U 0) 1} ∧ u ∈ fitE s) ∧ (¬ T.start ∧ v ∈ fitE T ∧ third (0, -1000) ((0, -1000) + U 0) 1 ∉ T.mark.lost) ∧
    (s'.start ∧ l ∈ fitE s') ∧ ((ruleOf (Coins.still _)).failed (cE Gen.lA 1000000000 1000000000 1 100 (1 / 2) 268435456) T' ∧ ¬ T'.Low ∧ v' ∈ fitE T' ∧ ∃ Y ∈ v'.U, Y ∉ outside (⌈(268435456 : ℝ)⌉ + 2)) ∧ (t.start ∧ v' ∈ fitE t) := by
  have ce : ⌈(268435456 : ℝ)⌉ = 268435456 := by exact_mod_cast Int.ceil_natCast (R := ℝ) 268435456
  obtain ⟨s, T, s', T', t, u, v, l, v', ⟨a1, -, -, a4, -, a6⟩, ⟨b1, -, -, b4⟩, c1, ⟨d1, -, d3, -⟩, ⟨e1, e2, e3, e4⟩, f1, -, f3, -⟩ := example_chain (ℓ := Gen.lA) Gen.fulllA Gen.upperlA aboveA (by rw [numerals.2.2.1]; norm_num) (J := 1000000000) (J₀ := 1000000000) (δ := 1)
    (pc := 1 / 2) (n := 268435456) (lam := 100) (by norm_num) (by norm_num) (by change (1048576 : ℝ) * (((100 : ℕ) : ℝ) + 73) ≤ _; norm_num) (a := 2000) (by rw [show xH 2000 = 1000 by unfold xH; norm_num]; norm_num) (by norm_num) {third (0, -1000) ((0, -1000) + U 0) 1}
  refine ⟨s, T, s', T', t, u, v, l, v', ⟨a1, a4, a6⟩, ⟨b1, b4, (c1 (0, -1000) ?_ ?_ (by norm_num) 1 (Or.inl rfl)).1⟩, ⟨d1, d3⟩, ⟨e1, e2, e3, e4⟩, f1, f3⟩ <;> rw [ce] <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [U]
end KagomeFront

#print axioms KagomeFront.above_dropped
#print axioms KagomeFront.example_chain
#print axioms KagomeFront.example_A
