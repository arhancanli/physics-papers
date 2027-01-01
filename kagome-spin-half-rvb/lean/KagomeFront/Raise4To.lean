/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Raise4Make
import KagomeFront.RaiseLow

/-! # `RaiseTo` at the raise 3 to 4

`raise_four`: in the state `s` with `ph = 3` the premises of the field `turn` (safe, `Round`, `Sector`, `Due`) give a state `t` with `RaiseTo R (kSteps x N') s t`, and its memory is a simple path.  No premise about boards is left.  The two boards: `make4`; the region: `Pair4.geoQ`; the invariant: `inv_raise_plan`, applied to the old board prolonged (`Long`). -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

theorem raise_four (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (K3 : 0 ≤ c.K₃) (hf : K ≤ c.η * Kf) (h2 : 8 + K ≤ c.K₂) (k : KLine x w) (big : 32 ≤ c.n / 1048576) (hW : (W : ℝ) + 2 ≤ c.n / 1048576) (hW2 : (W : ℝ) ≤ c.K₂)
    {R : ℤ} {N' : ℕ} (C : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W (InvW x c.n))) (Fin 7)) (s : State c K Kf (lawI c K Kf (lawF f c.n) x W (InvW x c.n))) (p3 : s.ph = 3) (ns : ¬ s.start) (tu : s.turn) (sf : (ruleOf C).safe c s) (R1 : Round s)
    (S : (ruleOf C).Sector c s) (d : Due s) : ∃ t, RaiseTo R (kSteps x N') s t ∧ ∀ i j, i < j → j ≤ t.mark.past.e → t.mark.past.p i ≠ t.mark.past.p j := by
  have hm : 2 ≤ c.n / 1048576 := le_trans (by norm_num) big
  have n1 : 2097152 ≤ c.n := by have q := hm; rw [le_div_iff₀ (by norm_num)] at q; linarith
  have n0 : 0 ≤ c.n := by linarith
  have E := sameI s (by omega)
  have iffs := (s.legal.1.1 (by omega)).2.2.2.2.2.2 (by omega)
  have inv : InvW x c.n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  rw [p3] at inv
  have Ph : s.mark.low.ph = 3 := by rw [E.ph]; exact p3
  have ns' : ¬ s.mark.low.start := fun h => ns (E.start.1 h)
  have al := s.B.a_le; have on := s.B.o_lt
  obtain ⟨-, Ba, -, -, l, T₁, N₁, So, -⟩ := s.mark.low.legal.2 ns' (by omega)
  have F : s.B.Fine := by rw [← E.B]; exact So.fine
  rw [E.B, E.ph, p3] at Ba
  obtain ⟨Fi, sz⟩ := s.toL.legal.2.2.1 ns (by change s.ph ≤ 6; omega)
  have sz : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, av j (s.B.Γ.p i) ≤ c.n := sz
  have e0 : s.mark.past.e = 0 := inv.mem0 le_rfl
  have pA : s.mark.past.p 0 = s.B.Γ.p s.B.a := by have l : s.mark.past.p s.mark.past.e = s.B.Γ.p s.B.a := Fi.last; rwa [e0] at l
  have inj : ∀ i j, i ≤ s.B.n → j ≤ s.B.n → s.B.Γ.p i = s.B.Γ.p j → i = j := fun i j hi hj e => by
    rcases lt_trichotomy i j with q | q | q
    exacts [absurd e (s.B.Γ.simple i j q hj), q, absurd e.symm (s.B.Γ.simple j i q hi)]
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, c.n + 3 ≤ (M₁ : ℝ) := exists_nat_ge _
  obtain ⟨B', L⟩ := s.B.prolong F M₁
  obtain ⟨Q, hQ⟩ : ∃ Q : ℤ, Q = max R ⌈c.n + 2⌉ := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ := s.B.right_bound (box_finite Q)
  obtain ⟨N₂, hN₂⟩ := B'.right_bound (box_finite Q)
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = N₀.toNat + N₂.toNat + (⌈c.n + 3⌉).toNat := ⟨_, rfl⟩
  have q2 : ⌈c.n + 3⌉ ≤ (N : ℤ) := by omega
  have nN : c.n + 3 ≤ (N : ℝ) := (Int.le_ceil _).trans (by exact_mod_cast q2)
  have hs : ∀ i, s.B.a ≤ i → i ≤ s.B.o → Bd ((N : ℤ) - 1) (s.B.Γ.p i) := fun i i1 i2 j => by
    have a := sz i i1 i2 j
    unfold av at a
    have a : ((advance j (s.B.Γ.p i) : ℤ) : ℝ) ≤ (((N : ℤ) - 1 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast a
  have near : ∀ v, (∀ j, av j v ≤ c.n + 1) → v ∈ {v : ℤ × ℤ | -Q ≤ v.1 ∧ v.1 ≤ Q ∧ -Q ≤ v.2 ∧ v.2 ≤ Q} := fun v h => by
    have q : ∀ j, advance j v ≤ ⌈c.n + 2⌉ := fun j => by
      have a : av j v ≤ ((⌈c.n + 2⌉ : ℤ) : ℝ) := (h j).trans (le_trans (by linarith) (Int.le_ceil _))
      unfold av at a; exact_mod_cast a
    have a0 := q 0; have a3 := q 3; have a2 := q 2; have a5 := q 5
    rw [(adv_xy v).1] at a0; rw [(adv_xy v).2.2.2.1] at a3; rw [(adv_xy v).2.2.1] at a2; rw [advFive] at a5
    have m := le_max_right R ⌈c.n + 2⌉
    rw [← hQ] at m
    exact ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨t₀, q₀, fr, z, cc, M₀, H⟩ := make4 P Rm hη hK K3 hf h2 big (Coins.still _) (s := s.mark.low) Ph ns' (iffs.2.2 tu) (E.safe sf) (E.round R1) (E.sector S) (E.due d) N (by rw [E.B]; exact hs)
  rw [E.B] at H
  obtain ⟨t, M, e1, -, e3, ext, -, em⟩ := turned_K3 Rm hm hW hW2 s.toL (by change s.ph ≤ 4; omega) ns tu R1 M₀ s.mark.lost
  rw [← e1] at H
  have tp : t.ph = 4 := by have a : t.ph = s.ph + 1 := M.ph; omega
  have hab := H.m.h.ab; have haf := H.m.h.af; have hfo := H.m.h.fo; have hx0 := H.m.h.x0
  have GEO : GeoQ (regP R x s ∩ regP R x t) s.B t.B := H.geoQ (fun v hv => by
      have h := hv.2.2
      rw [tp] at h
      rcases h with h | ⟨-, h, -⟩ | ⟨-, h⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> omega) fun v hv r => by
      refine (hN₀ v ?_ r).mono (by omega)
      obtain ⟨h1, -, h2, h3, -, h4⟩ : hexa R v := hv.1.1
      have m := le_max_left R ⌈c.n + 2⌉
      rw [← hQ] at m
      exact ⟨by omega, by omega, by omega, by omega⟩
  -- the memory is the erased part
  have pastp : ∀ i, i ≤ t.mark.past.e → t.mark.past.p i = s.B.Γ.p (s.B.a + i) ∧ s.B.a + i ≤ s.B.o := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨(ext 0 (Nat.zero_le _)).trans pA, al⟩
    | succ i ih =>
      intro hi
      obtain ⟨h1, h2⟩ := ih (by omega)
      rcases em i (by omega) with ⟨q, -⟩ | ⟨k', k1, k2, h3, h4⟩
      · have q : i < s.mark.past.e := q
        omega
      · have k1 : s.B.a ≤ k' := k1
        have k2 : k' < s.B.o := k2
        have h3 : t.mark.past.p i = s.B.Γ.p k' := h3
        have e : k' = s.B.a + i := inj _ _ (by omega) (by omega) (h3.symm.trans h1)
        subst e
        exact ⟨h4, by omega⟩
  obtain ⟨Ft, -⟩ := t.legal.2.2.1 M.start (by omega)
  have pq := H.m.h.p 0 (Nat.zero_le _)
  rw [Nat.add_zero, Nat.add_zero] at pq
  have ee : s.B.a + t.mark.past.e = q₀ := by
    have l := Ft.last
    rw [(pastp _ le_rfl).1] at l
    exact inj _ _ (by have := (pastp _ le_rfl).2; omega) (by omega) (l.trans pq)
  have tq : s.tag q₀ ≤ 2 := by
    by_contra q
    have tl := s.tag_le q₀ (by omega) (by omega)
    obtain ⟨-, r2⟩ := R1 q₀ (by omega) (by omega) (by omega)
    rw [show s.tag q₀ = 3 by omega] at r2
    have r2 := big.trans r2
    unfold av at r2
    have r2 : 32 ≤ advance 3 (s.B.Γ.p q₀) := by exact_mod_cast r2
    rw [Col4.A3, hx0] at r2; omega
  have tg : ∀ i, i ≤ t.mark.past.e → t.mark.past.t i ≤ 2 := by
    have up : ∀ m i, i + m = t.mark.past.e → t.mark.past.t i ≤ t.mark.past.t t.mark.past.e := by
      intro m
      induction m with
      | zero => intro i hi; rw [show i = t.mark.past.e by omega]
      | succ m ih => intro i hi; exact (Ft.step i (by omega)).2.trans (ih (i + 1) (by omega))
    intro i hi
    obtain ⟨a'', m, c1, c2, c3, c4, c5⟩ := M.chain
    have c0 := c5 0 (Nat.zero_le _)
    have c0 : t.B.Γ.p t.B.a = s.B.Γ.p a'' ∧ t.tag t.B.a = s.tag a'' := c0
    have c3 : a'' + m ≤ s.B.o := c3
    have e : a'' = q₀ := inj _ _ (by omega) (by omega) (c0.1.symm.trans pq)
    have a := up (t.mark.past.e - i) i (by omega)
    have b := Ft.tag
    rw [c0.2, e] at b
    omega
  refine ⟨t, ⟨M, GEO, ?_, e3, em, fun q => absurd q (by omega), fun _ => ?_, fun q => absurd q (by omega)⟩, memS_raise_four (B := s.B) (a' := q₀) (by omega) (by omega) (by omega) fun i hi => (pastp i hi).1⟩
  · intro e s' hs hK
    obtain ⟨g1, -, -⟩ := GEO.start e
    rw [g1] at hs
    have key : ∀ b : ℕ, s.B.Γ.p s.B.o ≠ kn x b := fun b h => by
      have a := inv.right le_rfl _ (Or.inl ⟨s.B.o, by omega, le_rfl, rfl⟩) b (by rw [h]; rfl)
      rw [h] at a; exact lt_irrefl _ a
    obtain ⟨j, d', -, d6, st, hk⟩ := hK
    rcases fine_ends (dir6_lt _) d6 hs hk with ⟨a, -⟩ | ⟨a, -⟩
    · exact key (j + 1) a
    · exact key j (a.trans st)
  · rw [e3]
    have H' := L.pair H
    refine inv_raise_plan k n1 (L.inv inv) (H'.raised n0 (by push_cast; linarith) (fun i hi => ?_) ?_ (fun v hv => ?_) (fun v hv r => (hN₂ v (near v hv) r).mono (by omega)) (by rw [L.a]; omega) (fun i hi => ?_) tg fun i hi => (Ft.sec i hi).2)
    · rw [L.a] at hi
      rw [L.D _ (by omega)]; exact Ba.2.1 (by norm_num) (by norm_num) i hi
    · obtain ⟨j, j1, j2⟩ := Fi.foot
      have j2 : s.mark.past.p 0 = kn x j := j2
      exact ⟨j, j1, by rw [L.a, L.p _ (by omega)]; exact pA.symm.trans j2⟩
    · have a := hv 3
      unfold av at a
      have a : ((advance 3 v : ℤ) : ℝ) ≤ (((M₁ : ℤ) - 2 : ℤ) : ℝ) := by push_cast; linarith
      have a := Int.cast_le.1 a
      have b := L.r M₁
      rw [← L.n, H.m.h.g3] at b
      have b' := (adv_ku_self 3 (s.B.Γ.p s.B.n) M₁).1
      rw [← b, Col4.A3, Col4.A3] at b'
      rw [Col4.A3] at a
      have := H.m.h.west s.B.n (by omega) le_rfl
      omega
    · rw [L.a, L.p _ (by have := (pastp i hi).2; omega)]; exact (pastp i hi).1

end

end KagomeFront

#print axioms KagomeFront.raise_four
