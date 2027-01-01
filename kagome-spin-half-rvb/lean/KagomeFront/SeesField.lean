/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.SeesInv
import KagomeFront.CloseW

/-! # THE FIELD `sees`: a unit in phase 6 against the fitting states, or the closing at `K'`, for `I = InvE x n`

Only for lines with the numbers of the table `seven`;  "Lines B (.0438) and C (.0111, .0295, .0440) have other numbers: `RestAt.six` cannot be proved for B and C with `seven`; only line A is used (`plain_half_W`)."
PAPER (l. 568 to 572).  `next_near`: the first edge ends on `K'` or left of it.  On `K'`: three tries with `f₁`, `touch_out` with `m = o`.  Else, six tries and the end of the second edge on `K'`: six tries with `f₁`, `touch_out` with `m = o + 1` (straight on, or overshoot at a right corner).
Else the three seats of the unit (front, next node, end of the line) are strictly left of `K'` and the numbers are those of the table (`num_end`).  The region ends at `⌈n⌉ + 2` and the front is within `n / 2`: `nearC` forgets what is farther than 5 from the front, so `unit_band` applies (`unit_ball`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

variable {x : ℕ → ℤ} {w : ℤ}

theorem side_near71 {s : Win.Step} {T : Tri} (h : s ∈ sides T) : hexa 1 (T.1.1 - s.1.1, T.1.2 - s.1.2) := by
  obtain ⟨⟨a, b⟩, β⟩ := T
  cases β <;> simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl | rfl <;> (simp [hexa]; try omega)

theorem near_of71 {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (h : s ∈ fine X d) {T : Tri} (sT : s ∈ sides T) {f : ℤ × ℤ} (hT : hexa 12 (T.1.1 - 3 * f.1, T.1.2 - 3 * f.2)) : Nr 5 X f := by
  have b := (fine_at d6 h).2
  have c := side_near71 sT
  unfold hexa at b c hT
  simp only at b c hT
  unfold Nr; omega

theorem tri_near {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) {s : Win.Step} (h : s ∈ fine X d) {T : Tri} (sT : s ∈ sides T) {f : ℤ × ℤ} (hX : Nr 1 X f) : hexa 12 (T.1.1 - 3 * f.1, T.1.2 - 3 * f.2) := by
  have b := (fine_at d6 h).2
  have c := side_near71 sT
  unfold hexa at b c ⊢
  simp only at b c ⊢
  unfold Nr at hX; omega

/-- the same cell without the cut steps that are far from the front (but for chain and `K'`) -/
def nearC (x : ℕ → ℤ) (N : ℕ) (B : Board) (z : Cell) : Cell :=
  ⟨∅, {q | q ∈ z.M ∧ (q ∈ B.chainCut ∨ q ∈ kSteps x N ∨ ∃ T : Tri, hexa 12 (T.1.1 - 3 * (B.Γ.p B.o).1, T.1.2 - 3 * (B.Γ.p B.o).2) ∧ q ∈ sides T)}⟩

theorem side_of (s : Win.Step) {X : ℤ × ℤ} {d : ℕ} (d6 : d < 6) (h : s ∈ fine X d) : ∃ T, s ∈ sides T := by
  obtain ⟨r, r3, rfl⟩ := fine_iff.1 h
  exact some_side _ _ d6

theorem nearC_seen {Ω Ω' : Set (ℤ × ℤ)} {N : ℕ} {B : Board} {z : Cell} (F : Seen Ω (kSteps x N) B z) (h : ∀ X ∈ Ω', Nr 5 X (B.Γ.p B.o) → X ∈ Ω) : Seen Ω' (kSteps x N) B (nearC x N B z) where
  chain s hs := ⟨F.chain s hs, Or.inl hs⟩
  only X d d6 x1 x2 s hs h' := by
    obtain ⟨hM, a | a | ⟨T, hT, sT⟩⟩ := h'
    · exact Or.inl a
    · exact Or.inr (Or.inl a)
    · have n1 := near_of71 d6 hs sT hT
      have n2 : Nr 5 (X + U d) (B.Γ.p B.o) := by
        have hs' : ∃ s', s' ∈ fine (X + U d) ((d + 3) % 6) ∧ s' = s := by
          obtain ⟨r, r3, rfl⟩ := fine_iff.1 hs
          exact ⟨_, fine_iff.2 ⟨2 - r, by omega, rfl⟩, (stp_back X d6 r3).symm⟩
        obtain ⟨s', h1, h2⟩ := hs'
        rw [h2] at h1
        exact near_of71 (Nat.mod_lt _ (by norm_num)) h1 sT hT
      exact F.only X d d6 (h X x1 n1) (h _ x2 n2) s hs hM
  whole p1 p2 hD := by
    have d6 := dir6_lt (B.Γ.D B.o - 1)
    rcases F.whole (h _ p1 (by unfold Nr; omega)) (h _ p2 ((nr_U _ d6).mono (by norm_num))) hD with q | q
    · refine Or.inl fun s hs => ⟨q s hs, Or.inr (Or.inr ?_)⟩
      obtain ⟨T, sT⟩ := side_of s d6 hs
      exact ⟨T, tri_near d6 hs sT (by unfold Nr; omega), sT⟩
    · exact Or.inr fun s hs h' => q s hs h'.1

theorem unit_ball (k : KLine x w) {N : ℕ} {Ω : Set (ℤ × ℤ)} {B : Board} {z : Cell} (F : Seen Ω (kSteps x N) B z) (reg : ∀ X ∈ NearB x (B.Γ.p B.n).2, Nr 5 X (B.Γ.p B.o) → X ∈ Ω) (hF : B.Fine) (co : z.Coarse) (inK : ∀ q ∈ kSteps x N, q ∈ z.M) {len : ℕ} (l6 : len ≤ 6)
    (o2 : B.o + 1 < B.n) (l : LeftK x (B.Γ.p B.o)) (l' : 3 < len → LeftK x (B.Γ.p (B.o + 1))) (deep : (B.Γ.p B.o).2 ≤ -8) (big : -(N : ℤ) + 7 ≤ (B.Γ.p B.o).2) (low : (B.Γ.p B.n).2 + 7 ≤ (B.Γ.p B.o).2) :
    ∀ i, i < len → Win.stp (B.stepAt i).1 (B.stepAt i).2 ∉ (z.cuts (B.steps i)).M ∧ ∃ A C j, LooksWideW A C j (z.cuts (B.steps i)) (B.stepAt i) := fun i hi => by
  have inK' : ∀ q ∈ kSteps x N, q ∈ (nearC x N B z).M := fun q hq => ⟨inK q hq, Or.inr (Or.inl hq)⟩
  have co' : (nearC x N B z).Coarse := fun s hs => co s hs.1
  obtain ⟨new, A, C, j, ok, s1, s2⟩ := unit_band k (nearC_seen F reg) hF co' inK' l6 o2 l l' deep big low i hi
  have up : ∀ q, q ∈ ((nearC x N B z).cuts (B.steps i)).M → q ∈ (z.cuts (B.steps i)).M := fun q h => (Cell.mem_cuts _ _).2 (((Cell.mem_cuts _ _).1 h).imp (fun a => a.1) id)
  have down : ∀ (q : Win.Step) (T : Tri), hexa 12 (T.1.1 - 3 * (B.Γ.p B.o).1, T.1.2 - 3 * (B.Γ.p B.o).2) → q ∈ sides T → q ∈ (z.cuts (B.steps i)).M → q ∈ ((nearC x N B z).cuts (B.steps i)).M := fun q T hT sT h =>
    (Cell.mem_cuts _ _).2 (((Cell.mem_cuts _ _).1 h).imp (fun a => ⟨a, Or.inr (Or.inr ⟨T, hT, sT⟩)⟩) id)
  constructor
  · intro h
    have f : Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ fine (B.beg i) (dir6 (B.Γ.D B.o)) := mem_fine (Nat.mod_lt i (by decide))
    obtain ⟨T, sT⟩ := side_of _ (dir6_lt _) f
    have bn : Nr 1 (B.beg i) (B.Γ.p B.o) := by
      rcases beg_or B i with e | e <;> rw [e]
      · unfold Nr; omega
      · exact (node_nr B 1 (by omega)).mono (by norm_num)
    exact new (down _ T (tri_near (dir6_lt _) f sT bn) sT h)
  · have sw := SameWin.win (z := (nearC x N B z).cuts (B.steps i)) ⟨s1, s2⟩
    refine ⟨A, C, j, ok, fun s hs => up _ (s1 s hs), fun T T' s a b c d e f => s2 T T' s a b c d e (down s T ?_ b f)⟩
    have tw : T ∈ ((nearC x N B z).cuts (B.steps i)).win (B.stepAt i) := by
      first
        | exact (Set.ext_iff.1 sw T).2 a
        | exact (Set.ext_iff.1 sw T).1 a
        | exact (sw T).2 a
    have q := near_win tw
    unfold hexa at q ⊢; simp only at q ⊢; omega

/-- **a unit of phase 6 from the numbers of its tries** -/
theorem unitW_six (k : KLine x w) {N : ℕ} {f₁ : ℝ} {Ω₀ : Set (ℤ × ℤ)} {Z : Set Cell} {A : Past} {B : Board} {fs : List ℝ} {Rs : Fin 7 → Board} (hF : B.Fine) (l6 : fs.length ≤ 6) (o2 : B.o + 1 < B.n) (l : LeftK x (B.Γ.p B.o)) (l' : 3 < fs.length → LeftK x (B.Γ.p (B.o + 1)))
    (deep : (B.Γ.p B.o).2 ≤ -73) (big : -(N : ℤ) + 7 ≤ (B.Γ.p B.o).2) (low : (B.Γ.p B.n).2 + 7 ≤ (B.Γ.p B.o).2) (reg : ∀ X ∈ NearB x (B.Γ.p B.n).2, Nr 5 X (B.Γ.p B.o) → X ∈ Ω₀)
    (hZ : ∀ u ∈ Z, Seen Ω₀ (kSteps x N) B u ∧ u.Coarse ∧ ∀ q ∈ kSteps x N, q ∈ u.M) (mo : MemOut x A) (num : ∀ u ∈ Z, ∀ i (h : i < fs.length), (∃ j, LooksW j (u.cuts (B.steps i)) (B.stepAt i) ∧ fs[i] = seven j) ∨ fs[i] = f₁)
    (loss : ∀ i : Fin 7, (i : ℕ) < fs.length → Geo B (Rs i) i) (off : ∀ i : Fin 7, (i : ℕ) < fs.length → (Rs i).Off (kSteps x N)) : UnitW Ω₀ (kSteps x N) f₁ Z A B fs Rs := by
  have d6 := dir6_lt (B.Γ.D B.o)
  have bg : ∀ i, i < fs.length → LeftK x (B.beg i) ∧ Nr 1 (B.beg i) (B.Γ.p B.o) := fun i hi => by
    by_cases c : i < 3
    · have e : B.beg i = B.Γ.p B.o := by unfold Board.beg; rw [if_pos (by omega), add_zero]
      rw [e]; exact ⟨l, by unfold Nr; omega⟩
    · have e : B.beg i = B.Γ.p (B.o + 1) := by unfold Board.beg; rw [if_neg (by omega), ← B.Γ.step B.o B.o_lt]
      rw [e]; exact ⟨l' (by omega), (node_nr B 1 (by omega)).mono (by norm_num)⟩
  have row : ∀ {v : ℤ × ℤ}, Nr 2 v (B.Γ.p B.o) → (B.Γ.p B.n).2 ≤ v.2 ∧ v.2 ≤ -6 ∧ -(N : ℤ) + 5 ≤ v.2 := fun h => by unfold Nr at h; omega
  have ba := fun u hu => unit_ball k (hZ u hu).1 reg hF (hZ u hu).2.1 (hZ u hu).2.2 l6 o2 l l' (by omega) big low
  have bi : ∀ i, i < fs.length → (B.beg i).2 ≤ -6 ∧ -(N : ℤ) + 6 ≤ (B.beg i).2 := fun i hi => by have h := (bg i hi).2; unfold Nr at h; omega
  refine ⟨l6, fun _ => o2, fun i hi => ?_, fun u hu i hi => (ba u hu i hi).1, fun u hu i hi => unit_keep k (hZ u hu).2.2 (bg i hi).1 (bi i hi).1 (bi i hi).2, fun u hu i hi => ⟨fun T hT h => ?_, ?_⟩, loss, off,
    fun u hu i hi => arm_kept k mo (hZ u hu).2.2 (bg i hi).1 (bi i hi).1 (bi i hi).2⟩
  · obtain ⟨a, b⟩ := bg i hi
    have c := near_fan k a (by have := (bi i hi).1; omega)
    have b2 : Nr 2 (B.beg i + U (dir6 (B.Γ.D B.o))) (B.Γ.p B.o) := ((nr_U _ d6).trans b).mono (by norm_num)
    exact ⟨reg _ ⟨c.1, (row (b.mono (by norm_num))).1⟩ (b.mono (by norm_num)), reg _ ⟨c.2 _ d6, (row b2).1⟩ (b2.mono (by norm_num))⟩
  · have q := near_win h
    obtain ⟨b1, b2, b3, b4⟩ := core_small T hT
    unfold hexa at q; simp only at q; omega
  · rcases num u hu i hi with ⟨j, l1, e⟩ | e
    · exact Or.inl ⟨j, l1, e⟩
    · exact Or.inr ⟨(ba u hu i hi).2, e⟩

theorem kx_add (k : KLine x w) (m : ℕ) : ∀ s : ℕ, x (m + s) ≤ x m + s
  | 0 => by simp
  | s + 1 => by have a := kx_add k m s; have b := k.step (m + s); rw [← Nat.add_assoc]; push_cast; omega

section
variable {ℓ : Gen.Line} {c : Params} {K Kf : ℝ} {Λ : Law} {W : ℤ}

theorem hold6_E (k : KLine x w) {s : State c K Kf (lawI c K Kf Λ x W (InvE x c.n))} (p6 : s.ph = 6) {t : Board} {L : Set (ℤ × ℤ)} (G : MemG x s.mark.past) (inv : InvW x c.n 6 s.mark.past t L) (g5 : t.g = 5) (last : s.mark.past.p s.mark.past.e = t.Γ.p t.a)
    (la : LeftK x (t.Γ.p t.a)) (EL : ∀ v, t.Ends v → LeftK x v) : Hold6 s t L where
  keep t' M eb ep el := by
    have p : t'.ph = 6 := (show t'.ph = s.ph from M.ph).trans p6
    rw [p, eb, ep, el]; exact ⟨inv, fun _ => EL, fun _ => G.memS⟩
  out := hang_out k G inv g5 last fun j j1 j2 => by
    rcases Nat.eq_or_lt_of_le j1 with h | h
    · rw [← h]; exact la
    · exact EL _ (Or.inl ⟨j, h, j2, rfl⟩)

/-- **THE FIELD `sees`** -/
theorem sees_E {f₁ : ℝ} (hG : ∀ q, Gen.losses ℓ q = losses q) (hn : 73 * 1048576 ≤ c.n) (k : KLine x w) : SeesEndW ℓ QLow c K Kf x W (InvE x c.n) (⌈c.n⌉ + 2) (kSteps x (⌈c.n⌉₊ + 11)) f₁ := by
  intro s l T N Rs p6 ns R lo fr hX cr S go hqq
  obtain ⟨j, jn, R6, dn⟩ := go
  have hF := S.fine
  have kd : unitK ⟨true, l, 0⟩ N < 2 ↔ s.B.Γ.D s.B.o ≠ s.B.Γ.D (s.B.o - 1) := by
    refine Iff.trans ?_ (corner_sound S)
    first
      | exact (unitK_cases _ N).2.symm
      | exact (Pic.unitK_cases _ N).2.symm
      | (unfold unitK; split_ifs <;> simp_all)
  simp only [hG] at dn hqq ⊢
  generalize unitK ⟨true, l, 0⟩ N = q at dn hqq kd ⊢
  have o2 : s.B.o + 1 < s.B.n := by rcases dn with ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> omega
  have l36 : (losses q).length = 3 ∨ (losses q).length = 6 := by rcases dn with ⟨a, -⟩ | ⟨a, -⟩ | ⟨a, -⟩ <;> omega
  have six : (losses q).length ≤ 6 := by omega
  have j2 : j ≤ 2 := by rcases dn with ⟨-, a, -⟩ | ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> omega
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_neg (by omega)]
  have ao := s.B.a_le
  have on := s.B.o_lt
  have two := hF.two_edges
  have invE : InvE x c.n 6 s.mark.past s.B s.mark.lost := by have h := s.legal.2.2.1 ns (by omega); rwa [p6] at h
  have inv := invE.toInvW
  have EL := invE.endsL (by norm_num)
  have L3 := s.legal.1.2.2.1 ns (by omega)
  obtain ⟨lk, -, T', T9, eT, xT⟩ := s.legal.1.2.2.2.2.2.1 ns p6
  have left : ∀ i, s.B.a ≤ i → i ≤ s.B.o → LeftK x (s.B.Γ.p i) := fun i i1 i2 => (lk i i1 i2).1
  have la := left _ le_rfl ao
  have lf := left _ ao le_rfl
  have Fl := L3.1.last
  have G := memG_of L3.1 inv (invE.memS (by norm_num))
  have b4 : ∀ i, i < s.B.a → s.B.Γ.D i = 4 := by
    obtain ⟨q1, -, q3, -, q5, -, -⟩ := s.toL.legal.1 (show s.ph ≤ 6 by omega)
    obtain ⟨-, Bs, -⟩ := s.toL.mark.low.legal.2 (fun h => ns (q3.1 h)) (by rw [q1]; exact (show s.ph ≤ 6 by omega))
    rw [q1, q5] at Bs
    exact Bs.2.2 (show 4 ≤ s.ph by omega)
  have endr : ∀ j : ℕ, (s.B.Γ.p s.B.n).2 = -(j : ℤ) → x j ≤ (s.B.Γ.p s.B.n).1 := fun j hj => by
    have e : j = T' := by omega
    have q := kx_add k (T' - 9) 9
    rw [show T' - 9 + 9 = T' by omega] at q; push_cast at q; rw [e]; omega
  have deep := deep_of hn lo
  have big : -((⌈c.n⌉₊ + 11 : ℕ) : ℤ) + 7 ≤ (s.B.Γ.p s.B.o).2 := by
    have g := L3.2 s.B.o ao le_rfl 5
    unfold av at g
    rw [advFive] at g
    have r : (-((⌈c.n⌉₊ + 11 : ℕ) : ℝ) + 7) ≤ ((s.B.Γ.p s.B.o).2 : ℝ) := by push_cast at g ⊢; linarith [Nat.le_ceil c.n]
    exact_mod_cast r
  have low : (s.B.Γ.p s.B.n).2 + 7 ≤ (s.B.Γ.p s.B.o).2 := by
    have al := hF.a_lt
    have f := hF.far (s.B.o - 1) (by omega)
    rw [g5, advFive, advFive] at f
    have st := s.B.Γ.step (s.B.o - 1) (by omega)
    rw [show s.B.o - 1 + 1 = s.B.o by omega] at st
    have r := advFive_step (s.B.Γ.p (s.B.o - 1)) (s.B.Γ.D (s.B.o - 1))
    rw [← st] at r; omega
  have reg : ∀ X ∈ NearB x (s.B.Γ.p s.B.n).2, Nr 5 X (s.B.Γ.p s.B.o) → X ∈ regP (⌈c.n⌉ + 2) x s := fun X hX h =>
    ⟨ball_near h fr (by push_cast; linarith [Int.le_ceil c.n]), Or.inr (Or.inr (Or.inr (Or.inr ⟨p6, hX.1, by have := hX.2; rw [advFive, advFive]; omega⟩)))⟩
  have hZ : ∀ u ∈ fitW (⌈c.n⌉ + 2) (kSteps x (⌈c.n⌉₊ + 11)) s, FitsInZ (regP (⌈c.n⌉ + 2) x s) (kSteps x (⌈c.n⌉₊ + 11)) s.B u ∧ u.Coarse ∧ ∀ q ∈ kSteps x (⌈c.n⌉₊ + 11), q ∈ u.M := fun u hu => by
    obtain ⟨-, a, b, -, h⟩ := hu
    exact ⟨(h.resolve_left fun h => by have := h.1; omega).1, b, a⟩
  have Ge : ∀ i : Fin 7, (i : ℕ) < (losses q).length → Geo s.B (Rs i).t i ∧ (Rs i).t.Low := fun i hi => hqq i hi inv.low
  have pa : ∀ i : Fin 7, (Rs i).t.Γ.p (Rs i).t.a = s.B.Γ.p s.B.a := fun i => move_base (Rs i).way
  have LT : ∀ i : Fin 7, (i : ℕ) < (losses q).length → ∀ v, (Rs i).t.Ends v → LeftK x v := fun i hi v hv => EL v (ends_geo (Ge i hi).1 (Rs i).sound.fine (pa i) hv)
  have off : ∀ i : Fin 7, (i : ℕ) < (losses q).length → (Rs i).t.Off (kSteps x (⌈c.n⌉₊ + 11)) := fun i hi _ q' hq' =>
    off_line (left_ne (LT i hi _ (Or.inl ⟨_, (Rs i).sound.fine.a_lt, le_rfl, rfl⟩))) _ (dir6_lt _) q' hq'
  have hold : ∀ i : Fin 7, (i : ℕ) < (losses q).length → (3 ≤ (i : ℕ) → LeftK x (s.B.Γ.p (s.B.o + 1))) → Hold6 s (Rs i).t (s.mark.lost ∪ {lostPt s.B i}) := fun i hi h3 =>
    hold6_E k p6 G (inv6_loss k inv (Ge i hi).1 (Ge i hi).2 hF (Rs i).sound.fine (Rs i).way g5 (by omega) (by omega) lf (by omega) h3) ((Rs i).g.trans g5) (Fl.trans (pa i).symm) (by rw [pa i]; exact la) (LT i hi)
  have UU : ∀ fs : List ℝ, fs.length ≤ (losses q).length → (3 < fs.length → LeftK x (s.B.Γ.p (s.B.o + 1))) → (∀ u ∈ fitW (⌈c.n⌉ + 2) (kSteps x (⌈c.n⌉₊ + 11)) s, ∀ i (h : i < fs.length), (∃ j, LooksW j (u.cuts (s.B.steps i)) (s.B.stepAt i) ∧ fs[i] = seven j) ∨ fs[i] = f₁) →
      UnitW (regP (⌈c.n⌉ + 2) x s) (kSteps x (⌈c.n⌉₊ + 11)) f₁ (fitW (⌈c.n⌉ + 2) (kSteps x (⌈c.n⌉₊ + 11)) s) s.mark.past s.B fs fun i => (Rs i).t := fun fs h1 l' num =>
    unitW_six k hF (h1.trans six) o2 lf l' deep big low reg (fun u hu => ⟨(hZ u hu).1.seen, (hZ u hu).2⟩) G.mo num (fun i hi => (Ge i (by omega)).1) fun i hi => off i (by omega)
  have n1' := next_near k lf (by omega)
  by_cases c1 : ∃ b : ℕ, s.B.Γ.p (s.B.o + 1) = kn x b
  · obtain ⟨b, hb⟩ := c1
    refine ⟨List.replicate 3 f₁, fun i hi => hold i (by rw [List.length_replicate] at hi; omega) fun h => absurd h (by rw [List.length_replicate] at hi; omega),
      Or.inr ⟨UU _ (by rw [List.length_replicate]; omega) (fun h => absurd h (by rw [List.length_replicate]; omega)) fun u hu i h => Or.inr (by rw [List.getElem_replicate]), Or.inl ⟨rfl, b, hb, ?_⟩⟩⟩
    rw [hb]
    exact touch_out k G inv hF g5 b4 Fl left endr hn lo le_rfl s.B.o_lt (Or.inl rfl) lf (by rw [← s.B.Γ.step _ on]; exact hb) fun h => absurd h (by omega)
  have l1 := left_of_near n1'.1 fun b h => c1 ⟨b, h⟩
  by_cases c2 : (losses q).length = 6 ∧ ∃ b : ℕ, s.B.Γ.fin s.B.o = kn x b
  · obtain ⟨l6, b, hb⟩ := c2
    refine ⟨List.replicate 6 f₁, fun i hi => hold i (by rw [List.length_replicate] at hi; omega) fun _ => l1,
      Or.inr ⟨UU _ (by rw [List.length_replicate]; omega) (fun _ => l1) fun u hu i h => Or.inr (by rw [List.getElem_replicate]), Or.inr ⟨rfl, o2, b, hb, ?_⟩⟩⟩
    rw [hb]
    exact touch_out k G inv hF g5 b4 Fl left endr hn lo (Nat.le_succ _) o2 (Or.inr rfl) l1 hb fun _ => s.B.right s.B.o le_rfl o2
  have N1 : Nr 1 (s.B.Γ.p (s.B.o + 1)) (s.B.Γ.p s.B.o) := (node_nr s.B 1 (by omega)).mono (by norm_num)
  have N2 : Nr 2 (s.B.Γ.fin s.B.o) (s.B.Γ.p s.B.o) := ((nr_u (s.B.Γ.p (s.B.o + 1)) (s.B.Γ.D s.B.o)).trans N1).mono (by norm_num)
  have l2 : 3 < (losses q).length → LeftK x (s.B.Γ.fin s.B.o) := fun h => by
    refine left_of_near ?_ fun b e => c2 ⟨by omega, b, e⟩
    have f := (near_fan k l1 (by unfold Nr at N1; omega)).2 _ (dir6_lt (s.B.Γ.D s.B.o))
    rw [← u_dir6] at f; exact f
  have seat : ∀ {v}, LeftK x v → Nr 2 v (s.B.Γ.p s.B.o) → Seat (regP (⌈c.n⌉ + 2) x s) (kSteps x (⌈c.n⌉₊ + 11)) v := fun {v} l h => by
    have h' := h
    unfold Nr at h'
    have f := near_fan k l (by omega)
    refine ⟨reg _ ⟨f.1, by omega⟩ (h.mono (by norm_num)), fun e he => ?_, off_line (left_ne l)⟩
    have b2 : Nr 3 (v + U e) (s.B.Γ.p s.B.o) := ((nr_U v he).trans h).mono (by norm_num)
    have b3 := b2
    unfold Nr at b3
    exact reg _ ⟨f.2 e he, by omega⟩ (b2.mono (by norm_num))
  have s0 := seat lf (by unfold Nr; omega)
  have s1 := seat l1 (N1.mono (by norm_num))
  have W' : UnitAway (regP (⌈c.n⌉ + 2) x s) (kSteps x (⌈c.n⌉₊ + 11)) s.B (losses q).length := ⟨⟨s0.here, s0.fan⟩, s1.fan, fun h => (seat (l2 h) N2).fan, s0.off, fun _ => s1.off, fun _ => s.B.left_next o2, fun _ ne => s.B.left_tip le_rfl o2 ne⟩
  refine ⟨(losses q).map (fun f : ℕ => (f : ℝ) / 10000), fun i hi => hold i (by rw [List.length_map] at hi; exact hi) fun _ => l1, Or.inl ⟨rfl, ?_, UU _ (List.length_map _).le (fun _ => l1) fun u hu i h => ?_⟩⟩
  · rw [R6]
    have EG := go_ends jn dn o2 EL l1 l2
    exact hold6_E k p6 G (inv6_go k jn j2 G inv hn lo la EG) g5 Fl la EG
  · obtain ⟨F, cs, inK⟩ := hZ u hu
    have h' : i < (losses q).length := by rw [List.length_map] at h; exact h
    obtain ⟨j', l', ej⟩ := num_end (m := windowModel) (fun _ _ j l => ⟨j, l, rfl⟩) F hF cs (whole_k x _) inK (fun _ => o2) W' s1.off (fun h => (seat (l2 h) N2).off) kd i h'
    rw [List.getElem_map]
    exact Or.inl ⟨j', l', ej⟩

end

end KagomeFront

#print axioms KagomeFront.unit_ball
#print axioms KagomeFront.unitW_six
#print axioms KagomeFront.sees_E
