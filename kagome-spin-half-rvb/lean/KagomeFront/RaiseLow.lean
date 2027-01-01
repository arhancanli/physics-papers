/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseDef
import KagomeFront.RaiseState
import KagomeFront.RaiseHang
import KagomeFront.TurnCarry

/-! # `RaiseTo` at the raises to 1, 2, 3, 5 from raised boards.  NOT the whole of `RaiseB`

`raise_to`: from boards `Raised N` for every `N` (RaiseDef.lean) a state with `RaiseTo`.  `ends_left_raise_five`:  the field `memS` of the wrapper `InvE` is carried along, the memory does not change at the raise 4 to 5 (`RaisedFour.e`, `.p`). -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Win Pic Cost

theorem box_finite (C : ℤ) : {v : ℤ × ℤ | -C ≤ v.1 ∧ v.1 ≤ C ∧ -C ≤ v.2 ∧ v.2 ≤ C}.Finite :=
  (Set.finite_Icc ((-C, -C) : ℤ × ℤ) (C, C)).subset fun _ ⟨a, b, c, d⟩ => ⟨⟨a, c⟩, ⟨b, d⟩⟩

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

theorem raise_to (Rm : Room c K Kf) (k : KLine x w) (hm : 2 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂) {R : ℤ} {N' : ℕ} (s : State c K Kf (lawI c K Kf (lawF f c.n) x W (InvW x c.n)))
    (p4 : s.ph ≤ 4) (p3 : s.ph ≠ 3) (ns : ¬ s.start) (tu : s.turn) (R1 : Round s) (sec : s.ph = 4 → (s.B.Γ.p s.B.o).1 < 0)
    (H : ∀ N : ℕ, ∃ (t : State c K Kf (lawF f c.n)) (fr z cc Z : ℕ), TurnMove s.mark.low t ∧ Raised N s.mark.low.ph s.mark.low.B t.B fr z cc Z) : ∃ t, RaiseTo R (kSteps x N') s t := by
  have E := sameI s (by omega)
  have inv : InvW x c.n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have n0 : 0 < c.n := by rw [le_div_iff₀ (by norm_num)] at hm; linarith
  obtain ⟨N₀, hN₀⟩ := s.B.right_bound (box_finite (max R ⌈c.n + 2⌉))
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = N₀.toNat + (⌈c.n + 3⌉).toNat + (|(s.B.Γ.p s.B.o).1| + |(s.B.Γ.p s.B.o).2|).toNat := ⟨_, rfl⟩
  obtain ⟨t₀, fr, z, cc, Z, M₀, Ra⟩ := H N
  rw [E.B, E.ph] at Ra
  obtain ⟨t, M, e1, -, e3, ext, ⟨ex1, ex2⟩, em⟩ := turned_K3 Rm hm hW hW2 s.toL p4 ns tu R1 M₀ s.mark.lost
  rw [← e1] at Ra ex1
  have U' := Ra.up
  have tp : t.ph = s.ph + 1 := M.ph
  have af := U'.af; have fo := U'.fo; have fz := U'.fz; have on := s.B.o_lt
  have q2 : ⌈c.n + 3⌉ ≤ (N : ℤ) := by omega
  have nN : c.n + 3 ≤ (N : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast q2)
  have bdN : ∀ v, (∀ j, av j v ≤ c.n + 2) → Bd N v := fun v h j => by
    have a := h j
    unfold av at a
    have a : ((advance j v : ℤ) : ℝ) ≤ (N : ℝ) := by linarith
    exact_mod_cast a
  have bo : Bd N (s.B.Γ.p s.B.o) := fun j => (advance_abs j _).trans (by omega)
  have rN : ∀ v, v ∈ {v : ℤ × ℤ | -(max R ⌈c.n + 2⌉) ≤ v.1 ∧ v.1 ≤ max R ⌈c.n + 2⌉ ∧ -(max R ⌈c.n + 2⌉) ≤ v.2 ∧ v.2 ≤ max R ⌈c.n + 2⌉} → s.B.Right v → s.B.RightN N v := fun v hv r => (hN₀ v hv r).mono (by omega)
  have near : ∀ v, (∀ j, av j v ≤ c.n + 2) → v ∈ {v : ℤ × ℤ | -(max R ⌈c.n + 2⌉) ≤ v.1 ∧ v.1 ≤ max R ⌈c.n + 2⌉ ∧ -(max R ⌈c.n + 2⌉) ≤ v.2 ∧ v.2 ≤ max R ⌈c.n + 2⌉} := fun v h => by
    have q : ∀ j, advance j v ≤ ⌈c.n + 2⌉ := fun j => by have a := (h j).trans (Int.le_ceil _); unfold av at a; exact_mod_cast a
    have a0 := q 0; have a3 := q 3; have a2 := q 2; have a5 := q 5
    rw [(adv_xy v).1] at a0; rw [(adv_xy v).2.2.2.1] at a3; rw [(adv_xy v).2.2.1] at a2; rw [advFive] at a5
    have m := le_max_right R ⌈c.n + 2⌉
    exact ⟨by omega, by omega, by omega, by omega⟩
  have right : ∀ v, v ∈ {v : ℤ × ℤ | -(max R ⌈c.n + 2⌉) ≤ v.1 ∧ v.1 ≤ max R ⌈c.n + 2⌉ ∧ -(max R ⌈c.n + 2⌉) ≤ v.2 ∧ v.2 ≤ max R ⌈c.n + 2⌉} → s.B.Right v → (s.ph = 0 ∧ v ∈ s.B.colL) ∨ t.B.Right v := fun v hv r => by
    rcases Nat.eq_zero_or_pos s.ph with p | p
    · exact (U'.first (Ra.col p) Ra.strip bo (rN v hv r)).imp (fun h => ⟨p, h⟩) id
    · exact Or.inr (U'.grow Ra.strip bo (Ra.base p).1 (Ra.base p).2 (rN v hv r))
  have fr' : s.B.o = fr + 1 → t.B.Right (s.B.Γ.p s.B.o) := by
    rcases Nat.eq_zero_or_pos s.ph with p | p
    · exact U'.first_front (Ra.col p) Ra.strip bo
    · exact U'.grow_front Ra.strip bo (Ra.base p).1
  have foot : s.ph ≤ 2 → ∃ a : ℕ, 1 ≤ a ∧ s.B.Γ.p s.B.a = (x a, -(a : ℤ)) := fun p => by
    obtain ⟨F, -⟩ := s.toL.legal.2.2.1 ns (by change s.ph ≤ 6; omega)
    obtain ⟨a, a1, a2⟩ := F.foot
    have l := F.last
    have e0 : s.toL.mark.past.e = 0 := inv.mem0 (by omega)
    rw [e0] at l
    exact ⟨a, a1, l.symm.trans a2⟩
  have pa : t.B.Γ.p t.B.a = s.B.Γ.p s.B.a := by have := U'.p 0 (Nat.zero_le _); rwa [Nat.add_zero, Nat.add_zero] at this
  have Da : t.B.Γ.D t.B.a = s.B.Γ.D s.B.a := by have := U'.D 0 (by omega); rwa [Nat.add_zero, Nat.add_zero] at this
  have GEO : GeoQ (regP R x s ∩ regP R x t) s.B t.B := U'.geo (fun X hX r => by
    have hb : X ∈ {v : ℤ × ℤ | -(max R ⌈c.n + 2⌉) ≤ v.1 ∧ v.1 ≤ max R ⌈c.n + 2⌉ ∧ -(max R ⌈c.n + 2⌉) ≤ v.2 ∧ v.2 ≤ max R ⌈c.n + 2⌉} := by
      obtain ⟨h1, -, h2, h3, -, h4⟩ : hexa R X := hX.1.1
      have m := le_max_left R ⌈c.n + 2⌉
      exact ⟨by omega, by omega, by omega, by omega⟩
    rcases right X hb r with ⟨p, l1, l2⟩ | q
    swap
    · exact q
    exfalso
    obtain ⟨a, a1, e⟩ := foot (by omega)
    rw [e] at l1 l2
    dsimp only at l1 l2
    have h := hX.2.2
    rw [tp, p] at h
    rcases h with h | ⟨-, -, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · omega
    · have h := h (-X.2).toNat (by omega) (by omega)
      have l := (k.lip a ((-X.2).toNat - a)).1
      rw [show a + ((-X.2).toNat - a) = (-X.2).toNat by omega] at l
      omega
    all_goals omega) fr'
  refine ⟨t, M, GEO, ?_, e3, em, fun p => ⟨(ex1 pa).trans (inv.mem0 (by omega)), U'.g, Da.le, fun v hv => U'.ends hv, ?_, ?_⟩, fun p => absurd p p3, fun p => ?_⟩
  · intro e s' hs hK
    obtain ⟨g1, -, -⟩ := GEO.start e
    rw [g1] at hs
    have key : ∀ b : ℕ, s.B.Γ.p s.B.o ≠ kn x b := fun b h => by
      rcases Nat.lt_or_ge 3 s.ph with p | p
      · have a := sec (by omega)
        have b' := k.pos b
        rw [h] at a; change x b < 0 at a; omega
      · have a := inv.right (by omega) _ (Or.inl ⟨s.B.o, by omega, le_rfl, rfl⟩) b (by rw [h]; rfl)
        rw [h] at a; exact lt_irrefl _ a
    obtain ⟨j, d', -, d6, st, hk⟩ := hK
    rcases fine_ends (dir6_lt _) d6 hs hk with ⟨a, -⟩ | ⟨a, -⟩
    · exact key (j + 1) a
    · exact key j (a.trans st)
  · -- base
    intro i hi j e je
    obtain ⟨a, a1, pk⟩ := foot p
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · rw [pa, pk] at e ⊢
      have e : -(a : ℤ) = -(j : ℤ) := e
      obtain rfl : a = j := by omega
      exact le_rfl
    rcases Nat.eq_zero_or_pos s.ph with p0 | p0
    · have q := (Ra.col p0).q i hi.le
      rw [pk] at q
      rw [q] at e ⊢
      dsimp only at e ⊢
      have l := (k.lip a (j - a)).1
      rwa [show a + (j - a) = j by omega] at l
    · rcases Ra.low p0 p i hi with ⟨i', i1, e'⟩ | ⟨h1, h2⟩
      · rw [e'] at e ⊢; exact inv.base p0 (by omega) i' i1.le j e je
      have Ba : s.B.Base s.ph := by have := (s.mark.low.legal.2 (fun h => ns (E.start.1 h)) (by rw [E.ph]; omega)).2.1; rwa [E.B, E.ph] at this
      have up := path_ge (q := s.B.Γ.p) (e := s.B.Γ.D) (L := s.B.n) (fun i hi => s.B.Γ.step i hi) 2 0 s.B.a 0 (by omega) (fun i _ hi => by rcases Ba.2.1 p0 (by omega) i (by omega) with h | h <;> rw [h] <;> decide)
      rw [Nat.zero_add, pk, (adv_xy _).2.2.1, (adv_xy _).2.2.1] at up
      dsimp only at up
      have j0 : ((-(s.B.Γ.p 0).2).toNat : ℤ) = -(s.B.Γ.p 0).2 := Int.toNat_of_nonneg (by omega)
      have jj : (-(s.B.Γ.p 0).2).toNat ≤ j := by omega
      have b0 := inv.base p0 (by omega) 0 (Nat.zero_le _) (-(s.B.Γ.p 0).2).toNat (by omega) (le_trans (by exact_mod_cast jj) je)
      rcases h2 with h2 | h2
      · rw [h2]
        have l := (k.lip (-(s.B.Γ.p 0).2).toNat (j - (-(s.B.Γ.p 0).2).toNat)).1
        rw [show (-(s.B.Γ.p 0).2).toNat + (j - (-(s.B.Γ.p 0).2).toNat) = j by omega] at l
        omega
      · exfalso
        have h3 : N ≤ j := by omega
        have h3 : (N : ℝ) ≤ j := by exact_mod_cast h3
        linarith
  · -- hang
    intro y far r h
    rcases Nat.eq_zero_or_pos s.ph with p0 | p0
    · obtain ⟨a, a1, pk⟩ := foot p
      refine hang_col k pk (fun v hv r => (right v (near v fun j => (hv j).trans (by linarith)) r).imp And.right id) (fun v v1 v2 hv => ?_) far r h
      have lo := (Ra.strip v (bdN v hv)).1
      have tg : t.B.g = 1 := by rw [U'.g, (Ra.col p0).g0]; norm_num
      rw [tg, (adv_xy v).2.1] at lo
      have cr := U'.col_right (Ra.col p0) (-(a : ℤ) - 1 - v.2).toNat
      have s0 : ((-(a : ℤ) - 1 - v.2).toNat : ℤ) = -(a : ℤ) - 1 - v.2 := Int.toNat_of_nonneg (by omega)
      rw [pk, s0] at cr
      dsimp only at cr
      have cr := cr (by omega)
      have ev : ((x a + 1, -(a : ℤ) - 1 - (-(a : ℤ) - 1 - v.2)) : ℤ × ℤ) = v := Prod.ext (by dsimp only; omega) (by dsimp only; omega)
      rwa [ev] at cr
    · exact hang_of_grow (fun v hv r => (right v (near v fun j => (hv j).trans (by linarith)) r).resolve_left fun h => by omega) far h
  · -- raise to 5
    have tg : t.B.g = 5 := by rw [t.dir_eq, if_pos (by omega), tp, p]; norm_num
    refine ⟨ex1 pa, ext, ex2, U'.g, Da.le, pa, fun v hv => U'.ends hv, fun v v' h => ?_, fun v hv r => (right v (near v fun j => (hv j).trans (by linarith)) r).resolve_left fun h => by omega, ?_, ?_⟩
    · have ee : t.mark.past.e = s.mark.past.e := ex1 pa
      unfold cutZ cutBy at h ⊢
      rcases h with (h | ⟨i, i1, h1, h2⟩) | h | h
      · exact Or.inl (Or.inl h)
      · rw [ee] at i1
        exact Or.inl (Or.inr ⟨i, i1, h1.trans (ext i i1.le), h2.trans (ext (i + 1) i1)⟩)
      · exact Or.inr (Or.inl (U'.edges h))
      · exact Or.inr (Or.inr h)
    · have b : Bd N ((0 : ℤ), -(N : ℤ)) := fun j => by unfold advance adv; dsimp only; split_ifs <;> omega
      have q := (Ra.strip _ b).2
      rw [tg, advFive, advFive] at q
      dsimp only at q
      have q : (t.B.Γ.p t.B.n).2 ≤ -(N : ℤ) := by omega
      have q : ((t.B.Γ.p t.B.n).2 : ℝ) ≤ -(N : ℝ) := by exact_mod_cast q
      linarith
    · have q := Ra.top p
      have q : (N : ℝ) ≤ ((t.B.Γ.p 0).2 : ℝ) := by exact_mod_cast q
      linarith

end

/-- **`endsL` at the raise 4 to 5**: the ends of the older lines lie strictly left of `K'` -/
theorem ends_left_raise_five {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w : ℤ} (hn : 30 * 1048576 ≤ c.n) (k : KLine x w) (s t : State c K Kf Λ) (p4 : s.ph = 4) (R : Round s) (col : (s.B.Γ.p s.B.a).1 = 0) (M : TurnMove s t) : ∀ v, t.B.Ends v → LeftK x v := by
  obtain ⟨a', m, h1, h2, h3, h4, h5⟩ := M.chain
  have n30 : (30 : ℝ) ≤ c.n / 1048576 := by rw [le_div_iff₀ (by norm_num)]; exact hn
  have ao := s.B.a_le
  have big : ∀ i, s.B.a ≤ i → i ≤ s.B.o → 30 ≤ advance ((s.tag i : ℤ) - 1) (s.B.Γ.p i) ∧ 30 ≤ advance (s.tag i) (s.B.Γ.p i) ∧ s.tag i ≤ 4 := fun i i1 i2 => by
    have tl := s.tag_le i i1 i2
    obtain ⟨r1, r2⟩ := R i i1 i2 (by omega)
    have r1 := n30.trans r1; have r2 := n30.trans r2
    unfold av at r1 r2
    exact ⟨by exact_mod_cast r1, by exact_mod_cast r2, by omega⟩
  have ta : 2 ≤ s.tag s.B.a := by
    obtain ⟨b1, b2, b3⟩ := big s.B.a le_rfl ao
    by_contra q
    rcases (show s.tag s.B.a = 0 ∨ s.tag s.B.a = 1 by omega) with e | e
    · rw [e] at b2; rw [show ((0 : ℕ) : ℤ) = 0 by rfl, (adv_xy _).1, col] at b2; omega
    · rw [e, show ((1 : ℕ) : ℤ) - 1 = 0 by norm_num, (adv_xy _).1, col] at b1; omega
  have node : ∀ i, s.B.a ≤ i → i ≤ s.B.o → 30 ≤ (s.B.Γ.p i).2 ∨ (s.B.Γ.p i).1 ≤ -30 := fun i i1 i2 => by
    obtain ⟨b1, b2, b3⟩ := big i i1 i2
    have mo := s.tag_mono s.B.a i le_rfl i1 i2
    rcases (show s.tag i = 2 ∨ s.tag i = 3 ∨ s.tag i = 4 by omega) with e | e | e
    · rw [e, show ((2 : ℕ) : ℤ) = 2 by rfl, (adv_xy _).2.2.1] at b2; exact Or.inl b2
    · rw [e, show ((3 : ℕ) : ℤ) - 1 = 2 by norm_num, (adv_xy _).2.2.1] at b1; exact Or.inl b1
    · rw [e, show ((4 : ℕ) : ℤ) - 1 = 3 by norm_num, (adv_xy _).2.2.2.1] at b1; exact Or.inr (by omega)
  have new : ∀ j, j ≤ m → 30 ≤ (t.B.Γ.p (t.B.a + j)).2 ∨ (t.B.Γ.p (t.B.a + j)).1 ≤ -30 := fun j hj => by
    rw [(h5 j hj).1]; exact node _ (by omega) (by omega)
  have fin : ∀ (v p : ℤ × ℤ), Nr 1 v p → (30 ≤ p.2 ∨ p.1 ≤ -30) → LeftK x v := fun v p h q j e => by
    have := k.pos j
    unfold Nr at h
    rcases q with q | q <;> omega
  rintro v (⟨i, i1, i2, rfl⟩ | ⟨i, i1, i2, -, rfl⟩)
  · have q := new (i - t.B.a) (by omega)
    rw [show t.B.a + (i - t.B.a) = i by omega] at q
    exact fin _ _ (by unfold Nr; omega) q
  · have q := new (i + 1 - t.B.a) (by omega)
    rw [show t.B.a + (i + 1 - t.B.a) = i + 1 by omega] at q
    exact fin _ _ (nr_u _ _) q

end KagomeFront

#print axioms KagomeFront.raise_to
#print axioms KagomeFront.ends_left_raise_five
