/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.RaiseBend
import KagomeFront.RaiseCore
import KagomeFront.RaiseState

/-! # The way out: the raise if the last corner of the old plan is the new front

`way_off`: the shifted plan meets neither older nodes nor ends of older lines.  Everything follows from ONE number, the advance `g + 1` of the front (`Due`, third part; `g` the old direction): a base node has the advance `<= 0`, and a node that was cut two or three phases before the new one has the advance `<= -n/2^20`; so a node of the chain that is near the way out is not older than the phase `g - 1`, and then
`Walk.ray_free`, `Walk.end_on_ray` (the winding number of a simple path) exclude it, applied to the straight board.
`bend_state`: the state with the bent board.  Used in RaiseWay.lean (`way_out`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

section
variable {c : Params} {K Kf : ℝ} {Λ : Law}

/-- the first node of the chain is not in front of `e_0` -/
theorem foot_neg (s : State c K Kf Λ) (h1 : 1 ≤ s.ph) (h5 : s.ph ≤ 5) : advance s.B.g (s.B.Γ.p s.B.a) ≤ 0 := by
  have g := s.dir_eq
  rw [if_pos h5] at g
  rw [g]
  rcases Nat.lt_or_ge s.ph 4 with q | q
  · obtain ⟨i, i', e, -⟩ := s.below (by omega)
    obtain ⟨-, -, b1, b2, b3⟩ := below_table i i'
    rw [e]
    unfold av at b1 b2 b3
    rcases (show s.ph = 1 ∨ s.ph = 2 ∨ s.ph = 3 by omega) with p | p | p <;> rw [p]
    · exact Int.cast_nonpos.1 b1
    · exact Int.cast_nonpos.1 b2
    · exact Int.cast_nonpos.1 b3
  · obtain ⟨i, i', e⟩ := s.above q (by omega)
    obtain ⟨b1, b2⟩ := above_table i i'
    rw [e]
    unfold av at b1 b2
    rcases (show s.ph = 4 ∨ s.ph = 5 by omega) with p | p <;> rw [p]
    · exact Int.cast_nonpos.1 b1
    · exact Int.cast_nonpos.1 b2

/-- **The way out is free.**  `t`: the state with the straight plan. -/
theorem way_off (h : Room c K Kf) (big : 32 ≤ c.n / 1048576) {t : State c K Kf Λ} (h1 : 1 ≤ t.ph) (h5 : t.ph ≤ 5) (R : Round t) (E : t.B.Tagged t.tag) (F : t.B.Fine)
    (st : ∀ k, t.B.o ≤ k → k < t.B.n → t.B.Γ.D k = t.B.g) (la : t.B.Γ.D (t.B.o - 1) = t.B.g) (hi : 7 ≤ advance t.B.g (t.B.Γ.p t.B.o)) :
    (∀ i, i < t.B.o → ∀ j, t.B.o ≤ j → j ≤ t.B.n → t.B.Γ.p i ≠ t.B.Γ.p j + u (t.B.g + 1)) ∧ (∀ i, i < t.B.o → t.B.Γ.p i ≠ t.B.Γ.p t.B.o + u (t.B.g + 1) + u (t.B.g + 1)) ∧
      ∀ k, t.B.a ≤ k → k + 1 < t.B.o → t.B.Γ.D (k + 1) ≠ t.B.Γ.D k → (∀ j, t.B.o ≤ j → j ≤ t.B.n → t.B.Γ.fin k ≠ t.B.Γ.p j + u (t.B.g + 1)) ∧ t.B.Γ.fin k ≠ t.B.Γ.p t.B.o + u (t.B.g + 1) + u (t.B.g + 1) := by
  have foot := foot_neg t h1 h5
  have g := t.dir_eq
  rw [if_pos h5] at g
  have on := t.B.o_lt; have al := F.a_lt
  have e0 := adv_s0 t.B.g
  have k1 : ∀ P : ℤ × ℤ, P + ku 1 (t.B.g + 1) = P + u (t.B.g + 1) := fun P => by have := ku_succ 0 (t.B.g + 1) P; rw [ku_zero] at this; exact this.symm
  have k2 : ∀ P : ℤ × ℤ, P + ku 2 (t.B.g + 1) = P + u (t.B.g + 1) + u (t.B.g + 1) := fun P => by have := ku_succ 1 (t.B.g + 1) P; rw [k1] at this; exact this.symm
  have dj : ∀ j, t.B.o ≤ j → j < t.B.n → t.B.Γ.D (j - 1) = t.B.g := fun j j1 j2 => by
    rcases Nat.eq_or_lt_of_le j1 with q | q
    · rw [← q]; exact la
    · exact st _ (by omega) (by omega)
  have up : ∀ j, t.B.o ≤ j → j ≤ t.B.n → 7 ≤ advance t.B.g (t.B.Γ.p j) := fun j j1 j2 => by
    have a := (t.B.Γ.ray_adv (g := t.B.g) t.B.o (j - t.B.o) (by omega) (fun k a b => st k (by omega) (by omega))).1
    rw [show t.B.o + (j - t.B.o) = j by omega] at a; omega
  have old : ∀ i, t.B.a ≤ i → i ≤ t.B.o → (t.tag i : ℤ) ≤ t.B.g - 2 → advance t.B.g (t.B.Γ.p i) ≤ -32 := fun i i1 i2 hh => by
    have a := tag_ge h R (by omega) i1 i2
    obtain ⟨r1, r2⟩ := R i i1 i2 (by omega)
    have o3 := advance_opp3 (t.B.g - 3) (t.B.Γ.p i)
    rw [show t.B.g - 3 + 3 = t.B.g by ring] at o3
    have b : c.n / 1048576 ≤ av (t.B.g - 3) (t.B.Γ.p i) := by
      rcases (show (t.tag i : ℤ) = t.B.g - 3 ∨ (t.tag i : ℤ) = t.B.g - 2 by omega) with q | q
      · rw [q] at r2; exact r2
      · rw [q, show t.B.g - 2 - 1 = t.B.g - 3 by ring] at r1; exact r1
    have b' : ((32 : ℤ) : ℝ) ≤ ((advance (t.B.g - 3) (t.B.Γ.p i) : ℤ) : ℝ) := le_trans (by push_cast; exact big) b
    have b' := Int.cast_le.1 b'
    omega
  have N : ∀ j, t.B.o ≤ j → j < t.B.n → ∀ r : ℕ, 1 ≤ r → ∀ i, i < j → t.B.Γ.p i ≠ t.B.Γ.p j + ku r (t.B.g + 1) := fun j j1 j2 r hr i hi e => by
    have a1 := advance_side t.B.g (t.B.Γ.p j) r
    rw [← e] at a1
    have a2 := up j j1 j2.le
    rcases Nat.lt_or_ge i t.B.a with q | q
    · have := t.B.slit i q.le; omega
    refine Walk.ray_free t.B.target j2 (fun k a b => st k (by omega) b) (by rw [dj j j1 j2]; omega) (by rw [dj j j1 j2]; omega) (i₀ := i) (fun j' q1 q2 => ?_) r hr i le_rfl hi e
    rcases Nat.lt_or_ge j' t.B.o with jo | jo
    · have T : t.B.g ≤ t.tag i + 1 := by
        by_contra hh
        have := old i q (by omega) (by omega); omega
      have e' := E j' (by omega) jo
      have m := t.tag_mono i (j' + 1) q (by omega) (by omega)
      omega
    · rw [st j' jo (by omega)]; omega
  refine ⟨fun i hi j j1 j2 => ?_, fun i hi => ?_, fun k kk1 kk2 tu => ?_⟩
  · rcases Nat.lt_or_ge j t.B.n with q | q
    · rw [← k1]; exact N j j1 q 1 le_rfl i (by omega)
    · intro e
      have a := congrArg (advance t.B.g) e
      rw [advance_add, e0, show j = t.B.n by omega] at a
      have := t.B.target i (by omega); omega
  · rw [← k2]; exact N _ le_rfl on 2 (by norm_num) i hi
  · have q1 : advance t.B.g (t.B.Γ.fin k) = advance t.B.g (t.B.Γ.p (k + 1)) + adv t.B.g (ux (t.B.Γ.D k)) (uy (t.B.Γ.D k)) := advance_add _ _ _
    have q2 := adv_le_one t.B.g (t.B.Γ.D k)
    have Tp : ∀ j, t.B.o ≤ j → j < t.B.n → ∀ r : ℕ, 1 ≤ r → t.B.Γ.fin k ≠ t.B.Γ.p j + ku r (t.B.g + 1) := fun j j1 j2 r hr e => by
      have D1 := t.B.Γ.end_on_ray t.B.target (c := j) (by omega) j2 (fun k' a b => st k' (by omega) b) (dj j j1 j2).ge (by rw [dj j j1 j2]; omega) tu (F.ends_ k kk1 (by omega) tu)
        (fun j' _ q2 t' ht' => N j j1 j2 t' ht' j' q2) hr e
      have a1 := advance_side t.B.g (t.B.Γ.p j) r
      rw [← e] at a1
      have a2 := up j j1 j2.le
      have e1 := E (k + 1) (by omega) kk2
      have b := old (k + 1 + 1) (by omega) (by omega) (by omega)
      have l := (t.B.Γ.lip t.B.g (k + 1) 1 (by omega)).1
      omega
    refine ⟨fun j j1 j2 => ?_, by rw [← k2]; exact Tp _ le_rfl on 2 (by norm_num)⟩
    rcases Nat.lt_or_ge j t.B.n with q | q
    · rw [← k1]; exact Tp j j1 q 1 le_rfl
    · intro e
      have a := congrArg (advance t.B.g) e
      rw [advance_add, e0, show j = t.B.n by omega] at a
      have := F.far (k + 1) kk2; omega
end

section
variable {t t' : Board} (hg : t'.g = t.g) (hn : t'.n = t.n + 1) (ha : t'.a = t.a) (ho : t'.o = t.o) (hp : ∀ i, i ≤ t.o → t'.Γ.p i = t.Γ.p i) (hD : ∀ i, i < t.o → t'.Γ.D i = t.Γ.D i)
  (hr : ∀ j, t.o ≤ j → t'.Γ.p (j + 1) = t.Γ.p j + u (t.g + 1)) (D0 : t'.Γ.D t.o = t.g + 1) (D1 : ∀ i, t.o < i → t'.Γ.D i = t.g)

include hg hn ha hp hD hr in
theorem RaiseFoot.bend {N ph : ℕ} {B : Board} (S : RaiseFoot N ph B t) (al : t.a < t.o) : RaiseFoot N ph B t' := by
  have p0 := hp 0 (Nat.zero_le _)
  have pn : advance t'.g (t'.Γ.p t'.n) = advance t.g (t.Γ.p t.n) := by rw [hg, (congrArg t'.Γ.p hn).trans (hr _ t.o_lt.le), advance_add, adv_s0, add_zero]
  refine ⟨fun v bv => ?_, fun p => ?_, fun p => ⟨fun i hi => ?_, ?_⟩, fun p q i hi => ?_, fun p => ?_⟩
  · rw [pn, p0, hg]; exact S.strip v bv
  · have C := S.col p
    exact ⟨C.g0, fun i hi => by rw [hp i (by omega), ha]; exact C.q i (by omega), by rw [ha, hD _ (by omega)]; exact C.Da, C.D0, C.Dp, C.rows, C.row⟩
  · rw [hp i (by omega)]; exact (S.base p).1 i (by omega)
  · rw [ha, hD _ (by omega)]; exact (S.base p).2
  · rw [hp i (by omega)]; exact S.low p q i (by omega)
  · rw [p0]; exact S.top p

include hg hn ha ho hp hD hr D0 D1 in
/-- the bent board satisfies `Up` with `c = 1` -/
theorem Pre.up1 {B : Board} {f z Z ph : ℕ} (H : Pre B t f z Z) (fz : f = z) (dz : B.Γ.D (z - 1) = B.g + 1) (p4 : ph ≤ 4) (p3 : ph ≠ 3) (g : B.g = ph) (U : B.Base ph) (foot : advance t.g (t.Γ.p t.a) ≤ 0) (hi : 7 ≤ advance t.g (t.Γ.p t.o))
    (off : ∀ i, i < t.o → ∀ j, t.o ≤ j → j ≤ t.n → t.Γ.p i ≠ t.Γ.p j + u (t.g + 1)) : Up B t' f z 1 Z := by
  have h1 := H.o; have h2 := H.hZ; have h3 := H.af; have h4 := H.zn; have h5 := H.Zn; have hG := H.g
  have tZ : t.o = Z := by omega
  have st : ∀ k, t.o ≤ k → k < t.n → t.Γ.D k = t.g := fun k a b => by rw [hG]; exact H.ray k (by omega) b
  have rise : ∀ k, k < B.a → 0 ≤ advance t.g (u (B.Γ.D k)) := fun k hk => by
    rw [hG, g]
    rcases (show ph = 0 ∨ ph = 1 ∨ ph = 2 ∨ ph = 4 by omega) with rfl | rfl | rfl | rfl
    · rw [U.1 rfl k hk]; decide
    · rcases U.2.1 le_rfl (by norm_num) k hk with e | e <;> rw [e] <;> decide
    · rcases U.2.1 (by norm_num) (by norm_num) k hk with e | e <;> rw [e] <;> decide
    · rw [U.2.2 le_rfl k hk]; decide
  have pa : t.Γ.p t.a = B.Γ.p B.a := H.p 0 (Nat.zero_le _)
  have pz : t.Γ.p t.o = B.Γ.p z := by
    have := H.p (z - B.a) le_rfl
    rwa [show t.a + (z - B.a) = t.o by omega, show B.a + (z - B.a) = z by omega] at this
  refine ⟨hg.trans hG, H.deep, H.af, H.fo, H.oo, H.fz, H.zn, H.fzo, by rw [ho, ha]; exact H.o, by rw [ha]; exact H.hZ, by omega, fun j hj => ?_, fun j hj => ?_, H.zg, H.lo, H.up, H.corner, H.atF, Or.inl ⟨rfl, fz, dz⟩, ?_, fun i i1 i2 => ?_, fun i i1 i2 j hj => ?_, H.side⟩
  · rw [ha, hp _ (by omega)]; exact H.p j hj
  · rw [ha, hD _ (by omega)]; exact H.D j hj
  · rw [← tZ, D0, hG]; push_cast; ring
  · rw [D1 _ (by omega), hG]
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [show Z + (i' + 1) = t.o + i' + 1 by omega, hr _ (by omega)]
    rcases Nat.lt_or_ge j B.a with q | q
    · intro e
      have a := congrArg (advance t.g) e
      rw [advance_add, adv_s0, add_zero, (t.Γ.ray_adv (g := t.g) t.o i' (by omega) (fun k a b => st k (by omega) (by omega))).1] at a
      have b := path_ge (q := B.Γ.p) (e := B.Γ.D) (L := B.a) (fun i hi => B.Γ.step i (by have := B.a_le; have := B.o_lt; omega)) t.g 0 (B.a - j) j (by omega) (fun k _ k2 => rise k (by omega))
      rw [show j + (B.a - j) = B.a by omega, mul_zero, add_zero, ← pa] at b
      omega
    · rcases Nat.lt_or_ge j z with r | r
      · have a := H.p (j - B.a) (by omega)
        rw [show B.a + (j - B.a) = j by omega] at a
        rw [← a]; exact off _ (by omega) _ (by omega) (by omega)
      · intro e
        have a := congrArg (advance B.g) e
        have b := (B.Γ.ray_adv (g := B.g) z (j - z) (by omega) (fun k a b => H.zg k (by omega) (by omega))).1
        rw [show z + (j - z) = j by omega] at b
        have d := t.flat st i' (by omega)
        rw [show t.g - 1 = B.g by omega, pz] at d
        rw [advance_add, b, d, hG, show B.g + 1 + 1 = B.g + 2 by ring, adv_s2] at a
        omega
end

section
variable {c : Params} {K Kf : ℝ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {ι : Type*} [Fintype ι]

/-- **the state with the bent board** -/
theorem bend_state (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (h2 : 8 + K ≤ c.K₂) (C : Coins (State c K Kf (lawF f c.n)) ι) {s t : State c K Kf (lawF f c.n)} (ns : ¬ s.start) (S : (ruleOf C).Sector c s) (M : TurnMove s t)
    {B' : Board} (F : B'.Fine) (hg : B'.g = t.B.g) (hn : B'.n = t.B.n + 1) (ha : B'.a = t.B.a) (ho : B'.o = t.B.o) (hp : ∀ i, i ≤ t.B.o → B'.Γ.p i = t.B.Γ.p i) (hD : ∀ i, i < t.B.o → B'.Γ.D i = t.B.Γ.D i)
    (hr : ∀ j, t.B.o ≤ j → B'.Γ.p (j + 1) = t.B.Γ.p j + u (t.B.g + 1)) (D0 : B'.Γ.D t.B.o = t.B.g + 1) (D1 : ∀ i, t.B.o < i → B'.Γ.D i = t.B.g) (st : ∀ k, t.B.o ≤ k → k < t.B.n → t.B.Γ.D k = t.B.g) (long : t.B.o + 2 ≤ t.B.n) :
    ∃ t' : State c K Kf (lawF f c.n), TurnMove s t' ∧ t'.B = B' := by
  have low := M.low; have pe := M.ph; have al := F.a_lt
  obtain ⟨E, U, Sm, -, -⟩ := t.legal.2 M.start (by omega)
  have gs := s.dir_eq
  rw [if_pos (by omega)] at gs
  have gt := t.dir_eq
  rw [if_pos (by omega), pe] at gt
  have gst : t.B.g = s.B.g + 1 := by rw [gt, gs]; push_cast; ring
  obtain ⟨T', N', K'⟩ := B'.kind_ex
  obtain ⟨L, hL⟩ : ∃ L, t.B.n = t.B.o + L := ⟨t.B.n - t.B.o, by omega⟩
  have gd : ∀ x, x < L → (dirs 0 [1, L]).getD (x + 1) 0 = -1 := fun x hx => by simp [dirs, List.getD_eq_getElem?_getD, hx]
  have sm : ([1, L] : List ℕ).sum = 1 + L := by simp
  have Ry : B'.Rays [1, L] := by
    refine ⟨by rw [dirs_sum, sm]; omega, fun x hx => ?_⟩
    rw [ho]
    rcases x with _ | x
    · have : (dirs 0 [1, L]).getD 0 0 = 0 := by simp [dirs]
      rw [this, Nat.add_zero, add_zero]
    · rw [gd x (by omega), D0, D1 _ (by omega)]; ring
  have kd := K'.small
  have ps : ∀ q ∈ ([1, L] : List ℕ).tail, 2 ≤ q := fun q hq => by
    have : q = L := by simpa using hq
    omega
  have ge' := P.ge [1, L] T' N' kd.1 ps
  have le' := P.le [1, L] T' N' kd.1 kd.2
  have two : ([1, L] : List ℕ).length = 2 := rfl
  rw [sm] at ge' le'
  rw [two] at le'
  generalize hv : f [1, L] T' N' = v at ge' le'
  have ge2 : (η : ℝ) * (1 + L) ≤ v + 14 * η := by exact_mod_cast ge'
  have le2 : (v : ℝ) ≤ η * (1 + L) + 6 * η * 2 := by exact_mod_cast le'
  have η0 : (0 : ℝ) ≤ η := Nat.cast_nonneg _
  have cn : (B'.n : ℝ) - B'.o = 1 + L := by
    have : B'.n = B'.o + (1 + L) := by omega
    rw [this]; push_cast; ring
  obtain ⟨a', m, c1, c2, c3, c4, c5⟩ := M.chain
  have fr : B'.Γ.p B'.o = s.B.Γ.p (a' + m) := by rw [ho, hp _ le_rfl, c2]; exact (c5 m le_rfl).1
  have nl : ¬ 2 * av (B'.g - 1) (B'.Γ.p B'.o) ≤ av B'.g (B'.Γ.p B'.o) := by
    rw [fr, hg, gst, show s.B.g + 1 - 1 = s.B.g by ring]; exact not_late Rm (by omega) S c3 c4
  have Us : B'.Base (s.ph + 1) := by
    have := U.same (B' := B') ha (fun i hi => hD i (by omega))
    rwa [pe] at this
  have leg : (lawF f c.n).legal (s.ph + 1) (s.clock + 1) False False False (v : ℝ) B' t.tag () :=
    ⟨fun h => h.elim False.elim (fun h => absurd h (Nat.succ_ne_zero _)), fun _ _ => ⟨fun i i1 i2 => by rw [hD i (by omega)]; exact E i (by omega) (by omega), Us,
      ⟨fun i i1 i2 j => by rw [hp _ (by omega)]; exact Sm.chain i (by omega) (by omega) j, fun j => by rw [ho, hp _ le_rfl]; exact Sm.front j⟩, ⟨fun h => h.elim, fun h => h.1⟩,
      [1, L], T', N', ⟨F, Ry, fun q hq => by
        have : q = 1 ∨ q = L := by simpa using hq
        omega, ps, K', fun _ _ => by simp⟩, by rw [hv]⟩⟩
  have en : advance (s.B.g + 1) (B'.Γ.p B'.n) = advance (s.B.g + 1) (t.B.Γ.p t.B.n) := by rw [(congrArg B'.Γ.p hn).trans (hr _ t.B.o_lt.le), advance_add, ← gst, adv_s0, add_zero]
  refine ⟨{ ph := s.ph + 1, clock := s.clock + 1, start := False, late := False, turn := False, V := v, B := B', tag := t.tag, mark := (), legal := leg
            dir_eq := by rw [if_pos (by omega), hg, gst, gs]; push_cast; ring
            below := fun p => by
              obtain ⟨i, i', e, -⟩ := t.below (by omega)
              exact ⟨i, i', by rw [ha, hp _ t.B.a_le]; exact e, fun q => absurd q (Nat.succ_ne_zero _)⟩
            above := fun p q => by
              obtain ⟨i, i', e⟩ := t.above (by omega) (by omega)
              exact ⟨i, i', by rw [ha, hp _ t.B.a_le]; exact e⟩
            cost_ge := fun _ _ => by rw [cn, hη]; linarith
            cost_last := fun _ _ _ => by rw [cn, hη]; linarith
            late_of := fun _ _ q => absurd q nl
            turn_late := id
            tag_le := fun i i1 i2 => by have := t.tag_le i (by omega) (by omega); omega
            tag_mono := fun i j a b d => t.tag_mono i j (by omega) b (by omega)
            fresh := fun p => absurd p (Nat.succ_ne_zero _) },
    { turn := M.turn, low := M.low, ph := rfl, start := id, late := False.elim
      chain := ⟨a', m, c1, by change B'.o = B'.a + m; omega, c3, c4, fun i hi => by
        change B'.Γ.p (B'.a + i) = _ ∧ t.tag (B'.a + i) = _
        rw [ha, hp _ (by omega)]; exact c5 i hi⟩
      far := by
        change c.n ≤ ((advance (s.B.g + 1) (B'.Γ.p B'.n) : ℤ) : ℝ)
        rw [en]; exact M.far
      cost := ?_ }, rfl⟩
  change (v : ℝ) ≤ c.η * (av (s.B.g + 1) (B'.Γ.p B'.n) - av (s.B.g + 1) (B'.Γ.p B'.o)) + c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
  have rl : av (s.B.g + 1) (B'.Γ.p B'.n) - av (s.B.g + 1) (B'.Γ.p B'.o) = L := by
    unfold av
    rw [en, ho, hp _ le_rfl, ← gst, congrArg t.B.Γ.p hL, (t.B.Γ.ray_adv (g := t.B.g) t.B.o L (by omega) (fun k a b => st k (by omega) (by omega))).1]
    push_cast; ring
  obtain ⟨z', w1, w2, w3, w4, -⟩ := s.B.corner
  have r0 : ((s.B.rr : ℤ) : ℝ) ≤ (s.B.n : ℝ) - s.B.o := by
    have : s.B.rr ≤ (s.B.n : ℤ) - s.B.o := by omega
    exact_mod_cast this
  have cs := s.cost_ge ns (by omega)
  have r1 := mul_le_mul_of_nonneg_left r0 Rm.η.le
  have k1 := Rm.K₁; have kJ := Rm.J; have k0 := Rm.K0
  have Y : 2 * c.η ≤ 1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁ := by linarith
  have Y2 := mul_le_mul_of_nonneg_right (show (8 : ℝ) ≤ c.K₂ by linarith) (show 0 ≤ 1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁ by linarith [Rm.η])
  rw [rl]
  have e1 : c.η * (L : ℝ) = η * L := by rw [hη]
  rw [hη] at Y
  linarith
end

end KagomeFront

#print axioms KagomeFront.way_off
#print axioms KagomeFront.Pre.up1
#print axioms KagomeFront.bend_state
