/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.QuietField
import KagomeFront.StartLost

/-! # The field `keep`, completed unit: `InvW` survives

PAPER (l. 411, 422, 568).  A completed unit adds at most two nodes and two ends of older lines to the chain, all within 3 steps of the front.  `FrontF`: what the distance of the front gives.
Phases 0 to 3: no node within 5 steps of the front is left of or on `K'` (`far_I`), so `right` holds for the new nodes.  Phases 4 and 5: the new nodes lie in `LateZ`, so `cutZ` does not grow and `NoCurve` survives; they have `x + y ≤ -27`, and `x ≤ -27` (phase 4) or they are strictly left of
`K'` (phase 5: `-2x - y ≥ w + 7` at the front, because the state is not late), while the memory has `x + y ≥ 1`, or `x ≥ 1` and lies on the right of `K'` but for its foot: `apart`.  Old points: the right side grows (`right_go`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

theorem adv_all (v : ℤ × ℤ) : advance 3 v = -v.1 ∧ advance 4 v = -v.1 - v.2 ∧ advance 5 v = -v.2 ∧ advance 0 v = v.1 ∧ advance 1 v = v.1 + v.2 ∧ advance 2 v = v.2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [advance, adv] <;> ring

/-- at most `r` steps of the lattice apart -/
def Nr (r : ℤ) (v f : ℤ × ℤ) : Prop := (v.1 - f.1 ≤ r ∧ -r ≤ v.1 - f.1) ∧ (v.2 - f.2 ≤ r ∧ -r ≤ v.2 - f.2) ∧ (v.1 + v.2 - f.1 - f.2 ≤ r ∧ -r ≤ v.1 + v.2 - f.1 - f.2)

theorem Nr.mono {a b : ℤ} {u v : ℤ × ℤ} (h : Nr a u v) (ab : a ≤ b) : Nr b u v := by unfold Nr at h ⊢; omega
theorem Nr.trans {a b : ℤ} {u v z : ℤ × ℤ} (h : Nr a u v) (h' : Nr b v z) : Nr (a + b) u z := by unfold Nr at h h' ⊢; omega
theorem nr_u (v : ℤ × ℤ) (d : ℤ) : Nr 1 (v + u d) v := by
  rcases u6 d with h | h | h | h | h | h <;> rw [h] <;> unfold Nr <;> rw [Prod.fst_add, Prod.snd_add] <;> dsimp only <;> omega

/-- the nodes of the plan near the front -/
theorem node_nr (B : Board) : ∀ j : ℕ, B.o + j ≤ B.n → Nr j (B.Γ.p (B.o + j)) (B.Γ.p B.o)
  | 0, _ => by unfold Nr; simp
  | j + 1, h => by
    have e : B.Γ.p (B.o + (j + 1)) = B.Γ.p (B.o + j) + u (B.Γ.D (B.o + j)) := B.Γ.step (B.o + j) (by omega)
    rw [e]
    exact ((nr_u _ _).trans (node_nr B j (by omega))).mono (by push_cast; omega)

/-- **what the distance of the front gives** -/
structure FrontF (x : ℕ → ℤ) (w : ℤ) (n : ℝ) (ph : ℕ) (f : ℤ × ℤ) : Prop where
  low : ph ≤ 3 → ∀ v, Nr 5 v f → NodeRight x v
  four : 4 ≤ ph → n / 524288 ≤ av 4 f
  ph4 : ph = 4 → n / 524288 ≤ av 3 f
  ph5 : ph = 5 → n / 524288 ≤ av 5 f ∧ w + 7 ≤ -2 * f.1 - f.2

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

theorem front_I (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)) (p5 : s.ph ≤ 5) (ns : ¬ s.start) (ty : s.Typical) : FrontF x w n s.ph (s.B.Γ.p s.B.o) := by
  have sec : ∀ q : ℕ, 1 ≤ q → s.ph = q → n / 524288 ≤ av ((q : ℤ) - 1) (s.B.Γ.p s.B.o) ∧ n / 524288 ≤ av (q : ℤ) (s.B.Γ.p s.B.o) := fun q q1 e => by
    have Sec := (ty.2.2 (by omega)).2 p5
    have dd : (ruleOf (Coins.still (WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n)))).dir s = (q : ℤ) := by
      unfold Rule.dir
      change (if s.ph ≤ 5 then (s.ph : ℤ) else 5) = _
      rw [if_pos p5, e]
    rw [dd] at Sec
    exact Sec
  refine ⟨fun p3 v hv j ej => ?_, fun p4 => ?_, fun p4 => ?_, fun p => ?_⟩
  · by_contra c
    refine far_I e1 hJ hn k s p5 ns ty (|v.1| + |v.2|) 0 v ⟨?_, nearK0_of ej (not_lt.1 c), Or.inl p3⟩ ?_
    · have a1 := le_abs_self v.1; have a2 := neg_abs_le v.1; have a3 := le_abs_self v.2; have a4 := neg_abs_le v.2; have a5 := abs_nonneg v.1; have a6 := abs_nonneg v.2
      change hexa (|v.1| + |v.2|) v
      unfold hexa
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
    · have b0 : s.B.beg 0 = s.B.Γ.p s.B.o := by unfold Board.beg; simp
      rw [b0]; unfold hexa; unfold Nr at hv; dsimp only; omega
  · rcases (show s.ph = 4 ∨ s.ph = 5 by omega) with h | h
    · exact (sec 4 (by norm_num) h).2
    · have q := (sec 5 (by norm_num) h).1
      rwa [show (((5 : ℕ) : ℤ) - 1) = 4 by norm_num] at q
  · have q := (sec 4 (by norm_num) p4).1
    rwa [show (((4 : ℕ) : ℤ) - 1) = 3 by norm_num] at q
  · refine ⟨(sec 5 (by norm_num) p).2, ?_⟩
    obtain ⟨tl, ll, -, -⟩ := s.legal.1.2.2.2.2.1 ns p
    by_contra c
    exact ty.2.1 (tl.2 (ll.2 (Or.inr (by omega))))

end

section
variable {x : ℕ → ℤ} {w : ℤ} {n : ℝ} {ph : ℕ} {f v : ℤ × ℤ}

/-- phases 4 and 5: nodes near the front, in whole numbers -/
theorem FrontF.num (F : FrontF x w n ph f) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (p4 : 4 ≤ ph) (p5 : ph ≤ 5) (h : Nr 3 v f) : v.1 + v.2 ≤ -27 ∧ (ph = 4 → v.1 ≤ -27) ∧ (ph = 5 → v.2 ≤ -27 ∧ w + 1 ≤ -2 * v.1 - v.2 ∧ LeftK x v) := by
  have n30 : (30 : ℝ) ≤ n / 524288 := by rw [le_div_iff₀ (by norm_num)]; linarith
  have a4 := n30.trans (F.four p4)
  unfold av at a4; rw [(adv_all f).2.1] at a4
  have a4 : (30 : ℤ) ≤ -f.1 - f.2 := by exact_mod_cast a4
  unfold Nr at h
  refine ⟨by omega, fun e => ?_, fun e => ?_⟩
  · have a3 := n30.trans (F.ph4 e)
    unfold av at a3; rw [(adv_all f).1] at a3
    have a3 : (30 : ℤ) ≤ -f.1 := by exact_mod_cast a3
    omega
  · obtain ⟨a5, lf⟩ := F.ph5 e
    have a5 := n30.trans a5
    unfold av at a5; rw [(adv_all f).2.2.1] at a5
    have a5 : (30 : ℤ) ≤ -f.2 := by exact_mod_cast a5
    refine ⟨by omega, by omega, fun j ej => ?_⟩
    have m := (k.mid j).2
    omega

/-- **nodes near the front lie in the zone of the late fronts** -/
theorem FrontF.zone (F : FrontF x w n ph f) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (p4 : 4 ≤ ph) (p5 : ph ≤ 5) (h : Nr 3 v f) : LateZ x n v := by
  obtain ⟨-, -, q5⟩ := F.num hn k p4 p5 h
  have a4 := F.four p4
  unfold Nr at h
  unfold av at a4; rw [(adv_all f).2.1] at a4
  rcases (show ph = 4 ∨ ph = 5 by omega) with e | e
  · have a3 := F.ph4 e
    unfold av at a3; rw [(adv_all f).1] at a3
    refine Or.inl ⟨?_, ?_⟩ <;> unfold av
    · rw [(adv_all v).1]
      have q : ((-f.1 - 3 : ℤ) : ℝ) ≤ ((-v.1 : ℤ) : ℝ) := by exact_mod_cast (by omega : -f.1 - 3 ≤ -v.1)
      push_cast at q a3 ⊢; linarith
    · rw [(adv_all v).2.1]
      have q : ((-f.1 - f.2 - 3 : ℤ) : ℝ) ≤ ((-v.1 - v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : -f.1 - f.2 - 3 ≤ -v.1 - v.2)
      push_cast at q a4 ⊢; linarith
  · obtain ⟨a5, -⟩ := F.ph5 e
    obtain ⟨v2, -, lk⟩ := q5 e
    unfold av at a5; rw [(adv_all f).2.2.1] at a5
    refine Or.inr ⟨?_, by omega, Or.inl lk⟩
    unfold av; rw [(adv_all v).2.2.1]
    have q : ((-f.2 - 3 : ℤ) : ℝ) ≤ ((-v.2 : ℤ) : ℝ) := by exact_mod_cast (by omega : -f.2 - 3 ≤ -v.2)
    push_cast at q a5 ⊢; linarith

/-- **the memory is not near the front** -/
theorem FrontF.mem (F : FrontF x w n ph f) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (p4 : 4 ≤ ph) (p5 : ph ≤ 5) (h : Nr 3 v f) {A : Past} {B : Board} {tag : ℕ → ℕ} {n' : ℝ} (Fi : A.Fits x n' B tag) (tags : ∀ i, i ≤ A.e → A.t i ≤ 2)
    (memR : ∀ i, 1 ≤ i → i ≤ A.e → NodeRight x (A.p i)) : ∀ i, i ≤ A.e → A.p i ≠ v := by
  rintro i hi rfl
  obtain ⟨q1, q4, q5⟩ := F.num hn k p4 p5 h
  have T := tags i hi
  have S := (Fi.sec i hi).2.1 (by omega)
  have t0 : A.t i = 0 := by
    by_contra c
    rcases (show A.t i = 1 ∨ A.t i = 2 by omega) with e | e <;> rw [e] at S
    · have a : 1 ≤ advance 1 (A.p i) := S.2
      rw [(adv_all _).2.2.2.2.1] at a; omega
    · have a := S.1
      rw [show (((2 : ℕ) : ℤ) - 1) = 1 by norm_num, (adv_all _).2.2.2.2.1] at a; omega
  rw [t0] at S
  have a : 1 ≤ advance 0 (A.p i) := S.2
  rw [(adv_all _).2.2.2.1] at a
  rcases (show ph = 4 ∨ ph = 5 by omega) with e | e
  · have := q4 e; omega
  · obtain ⟨v2, -, lk⟩ := q5 e
    have lk := lk (-(A.p i).2).toNat (by omega)
    rcases Nat.eq_zero_or_pos i with i0 | i1
    · obtain ⟨a0, -, ft⟩ := Fi.foot
      rw [i0, ft] at lk
      have e2 : (-(kn x a0).2).toNat = a0 := by change (-(-(a0 : ℤ))).toNat = a0; omega
      rw [e2] at lk
      exact absurd lk (lt_irrefl (x a0))
    · have := memR i i1 hi (-(A.p i).2).toNat (by omega); omega

end

/-- the edges of chain and older lines -/
def Board.CE (B : Board) (v v' : ℤ × ℤ) : Prop := ∃ k, B.a ≤ k ∧ k < B.o ∧ (v = B.Γ.p k ∧ v' = B.Γ.p (k + 1) ∨ B.Γ.D (k + 1) ≠ B.Γ.D k ∧ v = B.Γ.p (k + 1) ∧ v' = B.Γ.fin k)

theorem third_rev (a b : ℤ × ℤ) (r : ℤ) : third b a (3 - r) = third a b r := by unfold third; exact Prod.ext (by dsimp only; ring) (by dsimp only; ring)

/-- `NoCurve` survives when no new edge is added, up to orientation -/
theorem NoCurve.sub {x : ℕ → ℤ} {n : ℝ} {A : Past} {B t : Board} {y : ℤ × ℤ} (h : NoCurve x n A B y) (new : ∀ v v', t.CE v v' → (B.CE v v' ∨ B.CE v' v) ∨ Nb v v' ∧ LateZ x n v ∧ LateZ x n v') : NoCurve x n A t y := by
  have sub : ∀ v v', cutZ x n A t v v' → cutZ x n A B v v' ∨ cutZ x n A B v' v := by
    rintro v v' (c | c | c)
    · exact Or.inl (Or.inl c)
    · rcases new v v' c with (q | q) | q
      · exact Or.inl (Or.inr (Or.inl q))
      · exact Or.inr (Or.inr (Or.inl q))
      · exact Or.inl (Or.inr (Or.inr q))
    · exact Or.inl (Or.inr (Or.inr c))
  have fc : ∀ a b, fineCut (cutZ x n A t) a b → fineCut (cutZ x n A B) a b ∨ fineCut (cutZ x n A B) b a := by
    rintro a b ⟨p, q, r, c, r0, r2, rfl, rfl⟩
    rcases sub p q c with c | c
    · exact Or.inl ⟨p, q, r, c, r0, r2, rfl, rfl⟩
    · refine Or.inr ⟨q, p, 2 - r, c, by omega, by omega, ?_, ?_⟩
      · rw [← third_rev p q (r + 1)]; congr 1; ring
      · rw [← third_rev p q r]; congr 1; ring
  intro M q M1 cl ed
  refine h M q M1 cl fun i hi => ⟨(ed i hi).1, ?_⟩
  rcases (ed i hi).2 with c | c
  · exact fc _ _ c
  · exact (fc _ _ c).symm

section
variable {B : Board} {m : ℕ} {h : B.o + m < B.n} {v v' : ℤ × ℤ}

theorem ends_go (m2 : m ≤ 2) (e : (B.go m h).Ends v) : B.Ends v ∨ Nr 3 v (B.Γ.p B.o) := by
  rcases e with ⟨k, k1, k2, rfl⟩ | ⟨k, k1, k2, ne, rfl⟩
  · have k2 : k ≤ B.o + m := k2
    by_cases q : k ≤ B.o
    · exact Or.inl (Or.inl ⟨k, k1, q, rfl⟩)
    · obtain ⟨j, rfl⟩ : ∃ j, k = B.o + j := ⟨k - B.o, by omega⟩
      exact Or.inr ((node_nr B j (by omega)).mono (by omega))
  · have k2 : k < B.o + m := k2
    by_cases q : k < B.o
    · exact Or.inl (Or.inr ⟨k, k1, q, ne, rfl⟩)
    · obtain ⟨j, rfl⟩ : ∃ j, k = B.o + j := ⟨k - B.o, by omega⟩
      exact Or.inr (((nr_u (B.Γ.p (B.o + (j + 1))) (B.Γ.D (B.o + j))).trans (node_nr B (j + 1) (by omega))).mono (by push_cast; omega))

theorem ce_go (m2 : m ≤ 2) (e : (B.go m h).CE v v') : B.CE v v' ∨ Nb v v' ∧ Nr 3 v (B.Γ.p B.o) ∧ Nr 3 v' (B.Γ.p B.o) := by
  obtain ⟨k, k1, k2, q⟩ := e
  have k2 : k < B.o + m := k2
  by_cases c : k < B.o
  · exact Or.inl ⟨k, k1, c, q⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = B.o + j := ⟨k - B.o, by omega⟩
    have n1 := (node_nr B j (by omega)).mono (show (j : ℤ) ≤ 3 by omega)
    have n2 := node_nr B (j + 1) (by omega)
    have st : B.Γ.p (B.o + j + 1) = B.Γ.p (B.o + j) + u (B.Γ.D (B.o + j)) := B.Γ.step (B.o + j) (by omega)
    rcases q with ⟨rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact Or.inr ⟨⟨_, st⟩, n1, n2.mono (by push_cast; omega)⟩
    · exact Or.inr ⟨⟨_, rfl⟩, n2.mono (by push_cast; omega), ((nr_u (B.Γ.p (B.o + (j + 1))) (B.Γ.D (B.o + j))).trans n2).mono (by push_cast; omega)⟩

end

section
variable {ℓ : Gen.Line} {J : ℝ} {J₀ : ℕ} {δ c₂ ps pc n : ℝ} {lam : ℕ} {x : ℕ → ℤ} {w : ℤ}

/-- **the field `keep`, first half: a completed unit** -/
theorem keep_ahead (e1 : (1 : ℝ) ≤ ℓ.eta) (hJ : 2 * (ℓ.eta : ℝ) ≤ J) (hn : 30 * 1048576 ≤ n) (k : KLine x w) (s : WalkF ℓ (cstL ℓ J J₀ δ c₂ lam ps pc n) lam x w (InvW x n))
    (t : State (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawK (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) x (w + 6))) (ns : ¬ s.start) (p5 : s.ph ≤ 5) (ty : s.Typical) (M : UnitMove s.toL t)
    (go : ∃ (m : ℕ) (h : s.B.o + m < s.B.n), t.B = s.B.go m h) (ep : t.mark.past = s.mark.past) (el : t.mark.lost = s.mark.lost) : InvW x n t.ph t.mark.past t.B t.mark.lost := by
  obtain ⟨m, h, eB⟩ := go
  have ph : t.ph = s.ph := M.ph
  have F := front_I e1 hJ hn k s p5 ns ty
  have inv : InvW x n s.ph s.mark.past s.B s.mark.lost := s.legal.2.2.1 ns (by omega)
  have Fi := (s.legal.1.2.2.1 ns (by omega)).1
  have m2 : m ≤ 2 := by
    have o : t.B.o = s.B.o + m := by rw [eB]; rfl
    rcases M.path with A | ⟨y, V⟩
    · have q : t.B.o ≤ s.B.o + 2 := A.le
      omega
    · have q1 : y ≤ s.B.o + 1 := V.y_le
      have q2 := V.o_le
      omega
  rw [ph, ep, el, eB]
  refine ⟨inv.low, inv.mem0, fun p3 v hv => ?_, inv.base, fun p3 y hy => ?_, inv.col, inv.tags, inv.memR, inv.memO, fun p4 i hi v hv => ?_, fun p4 y hy => ?_⟩
  · rcases ends_go m2 hv with q | q
    · exact inv.right p3 v q
    · exact F.low p3 v (q.mono (by norm_num))
  · rcases inv.lostR p3 y hy with q | ⟨q, q' | ⟨q2, q'⟩⟩
    · exact Or.inl q
    · exact Or.inr ⟨q, Or.inl (q'.grow fun v => right_go)⟩
    · exact Or.inr ⟨q, Or.inr ⟨q2, q'.grow fun v => right_go⟩⟩
  · rcases ends_go m2 hv with q | q
    · exact inv.apart p4 i hi v q
    · exact F.mem hn k p4 p5 q Fi (inv.tags p4) (inv.memR p4) i hi
  · rcases inv.lostL p4 y hy with q | q | ⟨l, ⟨X, e, r, rg, t3⟩ | q⟩
    · exact Or.inl q
    · refine Or.inr (Or.inl (q.sub fun v v' c => ?_))
      rcases ce_go m2 c with c | ⟨c1, c2, c3⟩
      · exact Or.inl (Or.inl c)
      · exact Or.inr ⟨c1, F.zone hn k p4 p5 c2, F.zone hn k p4 p5 c3⟩
    · exact Or.inr (Or.inr ⟨l, Or.inl ⟨X, e, right_go r, rg, t3⟩⟩)
    · omega

end

end KagomeFront

#print axioms KagomeFront.keep_ahead
