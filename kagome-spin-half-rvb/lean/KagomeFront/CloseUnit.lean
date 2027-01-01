/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Close6

/-! # One unit in phase 6: `CloseK` with the premise `X ≤ η n / 2^21`, for every line -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Pic Cost

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

/-- what the result `i` of a unit in phase 6 is: phase 6 again, or a closed circuit; `L`: the lost points after the unit, a closed circuit keeps those outside the curve -/
def Six (s t : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (r : s.B.Result) (L : Set (ℤ × ℤ)) : Prop :=
  (UnitMove s t ∧ t.V = (r.fare f : ℝ) ∧ t.B = r.t ∧ t.mark.past = s.mark.past ∧ t.mark.lost = L) ∨
    (t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V ∧ t.B = s.B ∧ t.mark.past = s.mark.past ∧
      ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (fineCut (cutBy x P m)) t.mark.lost (3 * c.n) M q ∧ t.mark.lost = {y | y ∈ L ∧ wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y})

/-- one result with the property `Win` gives its probability to the chance -/
theorem chance_ge {S ι : Type*} [Fintype ι] (w : Coins S ι) (Win : S → Prop) (s : S) (i₀ : ι) (h : Win (w.next s i₀)) : w.p s i₀ ≤ w.chance Win s := by
  classical
  unfold Coins.chance
  have q := Finset.single_le_sum (f := fun i => if Win (w.next s i) then w.p s i else 0) (fun i _ => by split_ifs; exacts [w.p_nonneg s i, le_rfl]) (Finset.mem_univ i₀)
  simp only [if_pos h] at q
  exact q

/-- **One unit in phase 6 with any coins `p`.**  `H`: either the coins are such that the cost falls and every result that is possible has a chance of at least `p₀ ≥ pc`, or the completed unit touches `K'`. -/
theorem closeK_gen (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) (hpc : 0 < c.pc) {C : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7)}
    (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p6 : s.ph = 6) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (R : Round s) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o)) {p : Fin 7 → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) {Rs : Fin 7 → s.B.Result}
    (r1 : ∀ i, ((Rs i).fare f : ℝ) ≤ s.V + c.J) (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152) (h6 : c.pc ≤ p 6)
    (H : ((∀ i, p i = 0 ∨ c.p₀ ≤ p i) ∧ c.pc ≤ c.p₀ ∧ ∑ i, p i * (((Rs i).fare f : ℝ) - s.V) ≤ -c.q) ∨ ∃ j b, s.B.a ≤ j ∧ j ≤ (Rs 6).t.o ∧ (Rs 6).t.Γ.p j = kn x b) (fresh : Fin 7 → Set (ℤ × ℤ)) :
    ∃ D : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7), (∀ i, D.p s i = p i) ∧
      (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨
        ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧
      (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ ∀ i, p i ≠ 0 → Six s (D.next s i) (Rs i) (s.mark.lost ∪ fresh i) := by
  classical
  have deep : (s.B.Γ.p s.B.o).2 ≤ -73 := by
    have q : (73 : ℝ) ≤ av 5 (s.B.Γ.p s.B.o) := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) lo
    unfold av at q
    have q : (73 : ℤ) ≤ advance 5 (s.B.Γ.p s.B.o) := by exact_mod_cast q
    rw [adv_five] at q; omega
  have key : ∀ i, ∃ t, p i ≠ 0 → Six s t (Rs i) (s.mark.lost ∪ fresh i) := fun i => by
    rcases next6 Rm P hη hK k hn s p6 ns R sf.2.1 deep lo hX hc (Rs i) (r1 i) (s.mark.lost ∪ fresh i) with ⟨t, h⟩ | ⟨t, h⟩
    · exact ⟨t, fun _ => Or.inl h⟩
    · exact ⟨t, fun _ => Or.inr h⟩
  choose st hst using key
  have n6 : p 6 ≠ 0 := (hpc.trans_le h6).ne'
  let nx : Fin 7 → State c K Kf (lawK c K Kf (lawF f c.n) x W) := fun i => if p i = 0 then st 6 else st i
  have nx1 : ∀ i, p i ≠ 0 → nx i = st i := fun i h => if_neg h
  have pick : ∀ i, ∃ j, p j ≠ 0 ∧ nx i = st j := fun i => by
    by_cases h : p i = 0
    · exact ⟨6, n6, if_pos h⟩
    · exact ⟨i, h, if_neg h⟩
  have up : ∀ i, (nx i).V - s.V ≤ c.J := fun i => by
    obtain ⟨j, j1, j2⟩ := pick i
    rw [j2]
    rcases hst j j1 with ⟨-, e, -⟩ | ⟨-, -, e, -⟩
    · rw [e]; have := r1 j; linarith
    · rw [e]; have := Rm.J; linarith
  have ph : ∀ i, (nx i).ph = 7 ∨ UnitMove s (nx i) := fun i => by
    obtain ⟨j, j1, j2⟩ := pick i
    rw [j2]
    rcases hst j j1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inr e
    · exact Or.inl e
  let D : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7) := ⟨fun _ => p, fun _ => nx, fun _ => p0, fun _ => p1⟩
  refine ⟨D, fun i => rfl, ?_, fun i h => ?_, fun i h => ?_⟩
  · by_cases h7 : ∃ i, p i ≠ 0 ∧ (st i).ph = 7
    · right
      obtain ⟨i₀, i1, i2, i3⟩ : ∃ i, p i ≠ 0 ∧ (st i).ph = 7 ∧ c.pc ≤ p i := by
        rcases H with ⟨a1, a2, -⟩ | ⟨j, b, j1, j2, j3⟩
        · obtain ⟨i, i1, i2⟩ := h7
          exact ⟨i, i1, i2, a2.trans ((a1 i).resolve_left i1)⟩
        · refine ⟨6, n6, ?_, h6⟩
          rcases hst 6 n6 with ⟨e1, -, e3, -⟩ | ⟨e, -⟩
          · exfalso
            have u6 : (st 6).ph = 6 := e1.ph.trans p6
            have q := ((st 6).legal.2.2.2.2.2.1 e1.start u6).1 j
            rw [e3] at q
            have ea : (Rs 6).t.a = s.B.a := by
              rcases (Rs 6).way with A | ⟨y, A⟩
              · exact A.a
              · exact A.a
            exact lt_irrefl _ ((q (by omega) j2).1 b (by rw [j3]; rfl) |>.trans_eq (by rw [j3]; rfl))
          · exact e
      refine ⟨fun i => ⟨up i, ph i⟩, ?_⟩
      exact i3.trans (chance_ge (ruleOf D).toCoins (fun t => t.ph = 7) s i₀ (show (nx i₀).ph = 7 by rw [nx1 i₀ i1]; exact i2))
    · left
      push_neg at h7
      have un : ∀ i, p i ≠ 0 → UnitMove s (st i) ∧ (st i).V = ((Rs i).fare f : ℝ) := fun i h => by
        rcases hst i h with ⟨e, e', -⟩ | ⟨e, -⟩
        · exact ⟨e, e'⟩
        · exact absurd e (h7 i h)
      rcases H with ⟨a1, a2, a3⟩ | ⟨j, b, j1, j2, j3⟩
      · refine ⟨⟨a1, up, le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) a3⟩, fun i => ?_⟩
        · change p i * ((nx i).V - s.V) = _
          by_cases z : p i = 0
          · simp [z]
          · rw [nx1 i z, (un i z).2]
        · change UnitMove s (nx i)
          obtain ⟨j, j1, j2⟩ := pick i
          rw [j2]; exact (un j j1).1
      · exfalso
        rcases hst 6 n6 with ⟨e1, -, e3, -⟩ | ⟨e, -⟩
        · have u6 : (st 6).ph = 6 := e1.ph.trans p6
          have q := ((st 6).legal.2.2.2.2.2.1 e1.start u6).1 j
          rw [e3] at q
          have ea : (Rs 6).t.a = s.B.a := by
            rcases (Rs 6).way with A | ⟨y, A⟩
            · exact A.a
            · exact A.a
          exact lt_irrefl _ ((q (by omega) j2).1 b (by rw [j3]; rfl) |>.trans_eq (by rw [j3]; rfl))
        · exact h7 6 n6 e
  · change ¬ (nx i).start
    have h : (nx i).ph = 7 := h
    rcases ph i with _ | e
    · obtain ⟨j, j1, j2⟩ := pick i
      rw [j2] at h ⊢
      rcases hst j j1 with ⟨e, -⟩ | ⟨-, e, -⟩
      · exact e.start
      · exact e
    · exact e.start
  · change Six s (nx i) _ _
    rw [nx1 i h]; exact hst i h

/-- the edges near the front have directions at least `g - 1`, in phase 6 -/
theorem low6 (Rm : Room c K Kf) (hn : 1048576 ≤ c.n) {s : State c K Kf Λ} (p6 : s.ph = 6) (R : Round s) (E : s.B.Tagged s.tag) (deep : (s.B.Γ.p s.B.o).2 ≤ -73) (far : s.B.a + 34 ≤ s.B.o) : ∀ j, j < 34 → s.B.g - 1 ≤ s.B.Γ.D (s.B.o - 1 - j) := by
  intro j hj
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_neg (by omega)]
  have ao := s.B.a_le
  have on := s.B.o_lt
  obtain ⟨i, hi⟩ : ∃ i, i = s.B.o - 1 - j + 1 := ⟨_, rfl⟩
  have t4 : 4 ≤ s.tag i := by
    by_contra h
    have two : 2 ≤ s.tag i := (tag_two Rm R le_rfl s.B.a_le (State.above_zero Rm s (by omega) (by omega))).trans (s.tag_mono _ _ le_rfl (by omega) (by omega))
    have q := insec_xy (insec_of_round hn R (i := i) (by omega) (by omega) (by omega))
    have l := (s.B.Γ.lip 5 i (s.B.o - i) (by omega)).2
    rw [show i + (s.B.o - i) = s.B.o by omega, adv_five, adv_five] at l
    omega
  rw [hi] at t4
  rcases E (s.B.o - 1 - j) (by omega) (by omega) with e | e <;> omega

/-- `CloseK` with one more premise: the plan is hardly more than its last ray (first half of `Due`; typical paths have it, as in the steps (b) and (f)) -/
def CloseX (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (ι : Type) [Fintype ι] : Prop := ∀ (C : Coins (State c K Kf (lawK c K Kf Λ x W)) ι) (s : State c K Kf (lawK c K Kf Λ x W)), s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s →
  c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 →
  ∃ D : Coins (State c K Kf (lawK c K Kf Λ x W)) ι, (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨
    ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧ ∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start

/-- **`CloseX` for every line**, with the coins of the table.  `hb`: the trees of the line; `hL`: Lemmas 7.3, 7.4. -/
theorem closeK_line {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) :
    ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (w W : ℤ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 → 73 * 1048576 ≤ c.n →
      (c.J + K) / c.η + 40 ≤ c.n / 2097152 → 0 < c.pc → c.pc ≤ c.p₀ → KLine x w → CloseX c K Kf (lawF (costG ℓ) c.n) x W (Fin 7) := by
  classical
  obtain ⟨J₀, J₁, U⟩ := Board.fall_coinG Fl Nu hb hL
  refine ⟨J₀ + 64 * ℓ.eta, J₁, fun c K Kf x w W Rm hη hK hJ₀ hJ₁ hp hq hn hc c0 c1 k C s p6 ns sf R lo hX => ?_⟩
  obtain ⟨L1, -, -, -, -, L6, -⟩ := s.legal
  obtain ⟨m1, -, m3, m4, m5, m6, -⟩ := L1 (by omega)
  obtain ⟨-, rr9, -⟩ := L6 ns p6
  have ml := s.mark.low.legal.2 (fun h => ns (m3.1 h)) (by omega)
  rw [m4, m5, m6] at ml
  obtain ⟨q1, -, -, -, l, T, N, S, hV⟩ := ml
  have deep : (s.B.Γ.p s.B.o).2 ≤ -73 := by
    have q : (73 : ℝ) ≤ av 5 (s.B.Γ.p s.B.o) := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) lo
    unfold av at q
    have q : (73 : ℤ) ≤ advance 5 (s.B.Γ.p s.B.o) := by exact_mod_cast q
    rw [adv_five] at q; omega
  have dg : (ruleOf C).dir s = s.B.g := s.dir_eq.symm
  have cheap : ((costG ℓ l T N + (J₀ + 64 * ℓ.eta) : ℕ) : ℤ) ≤ ℓ.eta * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) := by
    have h := sf.1
    unfold Rule.X Rule.depth at h
    rw [dg, hη] at h
    have h : s.V - ℓ.eta * ((s.B.rr : ℤ) : ℝ) + c.J + c.K₁ + c.K₃ < ℓ.eta * (((advance s.B.g (s.B.Γ.p s.B.n) : ℤ) : ℝ) - ((s.B.rr : ℤ) : ℝ) - ((advance s.B.g (s.B.Γ.p s.B.a) : ℤ) : ℝ)) := h
    rw [hV] at h
    push_cast at hJ₀
    have : (((costG ℓ l T N + (J₀ + 64 * ℓ.eta) : ℕ) : ℤ) : ℝ) ≤ ((ℓ.eta * (advance s.B.g (s.B.Γ.p s.B.n) - advance s.B.g (s.B.Γ.p s.B.a)) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have far : s.B.a + 34 ≤ s.B.o := P.chain34 S (J := J₀ + 64 * ℓ.eta) (by omega) cheap
  obtain ⟨p, Rs, p0, p1, p2, r1, r2, p6', m, h, mm1, mm2, R6, -, hco, hqq⟩ := U s.B l T N S rr9 (low6 Rm (by linarith) p6 R q1 deep far) (by change ((costG ℓ l T N + _ : ℕ) : ℤ) ≤ _; push_cast at cheap ⊢; omega)
  have b1 : ∀ i, ((Rs i).fare (costG ℓ) : ℝ) ≤ s.V + c.J := fun i => by
    rw [hV]
    have : ((Rs i).fare (costG ℓ) : ℝ) ≤ (costG ℓ l T N : ℕ) + J₁ := by exact_mod_cast r1 i
    linarith
  have b2 : ∑ i, p i * (((Rs i).fare (costG ℓ) : ℝ) - s.V) ≤ -c.q := by
    rw [hV]
    have : ∑ i, p i * (((Rs i).fare (costG ℓ) : ℝ) - (costG ℓ l T N : ℕ)) ≤ -800 := r2
    linarith
  obtain ⟨D, -, h1, h2, -⟩ := closeK_gen (C := C) Rm P hη hK k hn c0 s p6 ns sf R lo p0 p1 (Rs := Rs) b1 hX hc (c1.trans (hp.trans p6')) (Or.inl ⟨fun i => (p2 i).imp id hp.trans, c1, b2⟩) fun _ => ∅
  exact ⟨D, h1, h2⟩

end KagomeFront

#print axioms KagomeFront.closeK_gen
#print axioms KagomeFront.closeK_line
