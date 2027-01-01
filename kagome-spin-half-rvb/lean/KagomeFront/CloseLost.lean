/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseArm
import KagomeFront.CloseReal

/-! # The field `CloseR` for the one law, from one statement about the unit at `K'`

**`closeR_arm`**: `CloseR` for `lawI` and the fitting states `fitLost` (memory of the arm and of the lost cells), for every line, from `SeesArm`.  `closeR_line` (CloseReal) cannot be used for these states: it lives on `lawK`, its states of phase 7 keep the OLD board and do not
carry the arm, so no state after a completed unit fits them (three more steps are cut).  Here the states of phase 7 carry the closed arm and the new board (`nextI`, `touchI`).
`SeesArm` has exactly two ways in which a unit can touch `K'`: its first edge ends there (three tries), or its second edge or overshoot does (six tries).  `fall6`: the coins of the table, the first half of the proof of `closeR_line`, copied by a script. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Pic Cost

/-- **coins with chosen next states**: the two cases of the field `close` -/
theorem coins_close {c : Params} {K Kf : ℝ} {Λ : Law} (s : State c K Kf Λ) {p : Fin 7 → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) (st : Fin 7 → State c K Kf Λ) (V : Fin 7 → ℝ) (hV : ∀ i, V i ≤ s.V + c.J) (J0 : 0 ≤ c.J) (hpc : 0 < c.pc) (h6 : c.pc ≤ p 6)
    (hst : ∀ i, p i ≠ 0 → (UnitMove s (st i) ∧ (st i).V = V i) ∨ ((st i).ph = 7 ∧ ¬ (st i).start ∧ (st i).V = s.V)) (H : ((∀ i, p i = 0 ∨ c.p₀ ≤ p i) ∧ c.pc ≤ c.p₀ ∧ ∑ i, p i * (V i - s.V) ≤ -c.q) ∨ (st 6).ph = 7) :
    ∃ D : Coins (State c K Kf Λ) (Fin 7), (∀ i, D.p s i = p i) ∧
      (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨ ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧
      (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ ∀ i, p i ≠ 0 → D.next s i = st i := by
  classical
  have n6 : p 6 ≠ 0 := (hpc.trans_le h6).ne'
  let nx : Fin 7 → State c K Kf Λ := fun i => if p i = 0 then st 6 else st i
  have nx1 : ∀ i, p i ≠ 0 → nx i = st i := fun i h => if_neg h
  have pick : ∀ i, ∃ j, p j ≠ 0 ∧ nx i = st j := fun i => by
    by_cases h : p i = 0
    · exact ⟨6, n6, if_pos h⟩
    · exact ⟨i, h, if_neg h⟩
  have up : ∀ i, (nx i).V - s.V ≤ c.J := fun i => by
    obtain ⟨j, j1, j2⟩ := pick i
    rw [j2]
    rcases hst j j1 with ⟨-, e⟩ | ⟨-, -, e⟩
    · rw [e]; have := hV j; linarith
    · rw [e]; linarith
  have ph : ∀ i, (nx i).ph = 7 ∨ UnitMove s (nx i) := fun i => by
    obtain ⟨j, j1, j2⟩ := pick i
    rw [j2]
    rcases hst j j1 with ⟨e, -⟩ | ⟨e, -⟩
    · exact Or.inr e
    · exact Or.inl e
  let D : Coins (State c K Kf Λ) (Fin 7) := ⟨fun _ => p, fun _ => nx, fun _ => p0, fun _ => p1⟩
  refine ⟨D, fun i => rfl, ?_, fun i _ => ?_, fun i h => nx1 i h⟩
  · by_cases h7 : ∃ i, p i ≠ 0 ∧ (st i).ph = 7
    · right
      obtain ⟨i₀, i1, i2, i3⟩ : ∃ i, p i ≠ 0 ∧ (st i).ph = 7 ∧ c.pc ≤ p i := by
        rcases H with ⟨a1, a2, -⟩ | e
        · obtain ⟨i, i1, i2⟩ := h7
          exact ⟨i, i1, i2, a2.trans ((a1 i).resolve_left i1)⟩
        · exact ⟨6, n6, e, h6⟩
      exact ⟨fun i => ⟨up i, ph i⟩, i3.trans (chance_ge (ruleOf D).toCoins (fun t => t.ph = 7) s i₀ (show (nx i₀).ph = 7 by rw [nx1 i₀ i1]; exact i2))⟩
    · left
      push_neg at h7
      have un : ∀ i, p i ≠ 0 → UnitMove s (st i) ∧ (st i).V = V i := fun i h => by
        rcases hst i h with e | ⟨e, -⟩
        · exact e
        · exact absurd e (h7 i h)
      rcases H with ⟨a1, a2, a3⟩ | e
      · refine ⟨⟨a1, up, le_of_eq_of_le (Finset.sum_congr rfl fun i _ => ?_) a3⟩, fun i => ?_⟩
        · change p i * ((nx i).V - s.V) = _
          by_cases z : p i = 0
          · simp [z]
          · rw [nx1 i z, (un i z).2]
        · change UnitMove s (nx i)
          obtain ⟨j, j1, j2⟩ := pick i
          rw [j2]; exact (un j j1).1
      · exact absurd e (h7 6 n6)
  · change ¬ (nx i).start
    obtain ⟨j, j1, j2⟩ := pick i
    rw [j2]
    rcases hst j j1 with ⟨e, -⟩ | ⟨-, e, -⟩
    · exact e.start
    · exact e

/-- **the coins of the table for a unit in phase 6** -/
theorem fall6 {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) :
    ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (W : ℤ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 → 73 * 1048576 ≤ c.n →
      ∀ (C : Coins (State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W)) (Fin 7)) (s : State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W)), s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) →
        ∃ (l : List ℕ) (T N : ℕ) (p : Fin 7 → ℝ) (Rs : Fin 7 → s.B.Result), s.B.Sound l T N ∧ (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, p i = 0 ∨ c.p₀ ≤ p i) ∧ (∀ i, ((Rs i).fare (costG ℓ) : ℝ) ≤ s.V + c.J) ∧ ∑ i, p i * (((Rs i).fare (costG ℓ) : ℝ) - s.V) ≤ -c.q ∧
          c.p₀ ≤ p 6 ∧ (∃ (j : ℕ) (h : s.B.o + j < s.B.n), (Rs 6).t = s.B.go j h ∧ s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length j) ∧ (∀ i : Fin 7, p i = coin (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) i) ∧ ∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q s.B l N i (Rs i).t (Rs i).l := by
  classical
  obtain ⟨J₀, J₁, U⟩ := Board.fall_coinD Fl Nu hb hL
  refine ⟨J₀ + 64 * ℓ.eta, J₁, fun c K Kf x W Rm hη hK hJ₀ hJ₁ hp hq hn C s p6 ns sf R lo => ?_⟩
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
  obtain ⟨p, Rs, p0, p1, p2, r1, r2, p6', m', h, mm1, mm2, R6, dn, -, hco, hqq⟩ := U s.B l T N S rr9 (low6 Rm (by linarith) p6 R q1 deep far) (by change ((costG ℓ l T N + _ : ℕ) : ℤ) ≤ _; push_cast at cheap ⊢; omega)
  have b1 : ∀ i, ((Rs i).fare (costG ℓ) : ℝ) ≤ s.V + c.J := fun i => by
    rw [hV]
    have : ((Rs i).fare (costG ℓ) : ℝ) ≤ (costG ℓ l T N : ℕ) + J₁ := by exact_mod_cast r1 i
    linarith
  have b2 : ∑ i, p i * (((Rs i).fare (costG ℓ) : ℝ) - s.V) ≤ -c.q := by
    rw [hV]
    have : ∑ i, p i * (((Rs i).fare (costG ℓ) : ℝ) - (costG ℓ l T N : ℕ)) ≤ -800 := r2
    linarith
  exact ⟨l, T, N, p, Rs, S, p0, p1, fun i => (p2 i).imp id hp.trans, b1, b2, hp.trans p6', ⟨m', h, R6, dn⟩, hco, hqq⟩

/-- **The next exact statement** (it replaces `SeesK`).  In every state of phase 6 (deep, `Round`, small excess), for the results `Rs` of Lemmas 7.3, 7.4, one of: the unit has the numbers of the table and ends on the board `(Rs 6).t`; or its first edge ends on `K'` and it has three
tries with the number `f₁`; or its second edge or overshoot ends on `K'` and it has six tries with `f₁`.  `Hold6`, `OutC`: the recorded points stay outside; `UnitSix`: what the tries need of the model. -/
def SeesArm (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (Ω : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (f₁ : ℝ) : Prop :=
  ∀ (s : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (l : List ℕ) (T N : ℕ) (Rs : Fin 7 → s.B.Result), s.ph = 6 → ¬ s.start → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 → s.B.Sound l T N →
    (∃ (j : ℕ) (h : s.B.o + j < s.B.n), (Rs 6).t = s.B.go j h ∧ s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length j) → (∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q s.B l N i (Rs i).t (Rs i).l) →
    ∃ fs : List ℝ, (∀ i : Fin 7, (i : ℕ) < fs.length → Hold6 s (Rs i).t (s.mark.lost ∪ {lostPt s.B i})) ∧
      ((fs = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000) ∧ Hold6 s (Rs 6).t s.mark.lost ∧ UnitSix (Ω s) K₀ m (fitLost Ω K₀ m s) s.mark.past s.B fs fun i => (Rs i).t) ∨
        UnitSix (Ω s) K₀ m (fitLost Ω K₀ m s) s.mark.past s.B fs (fun i => (Rs i).t) ∧
          ((fs = List.replicate 3 f₁ ∧ ∃ b : ℕ, s.B.Γ.p (s.B.o + 1) = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo s.B.o le_rfl s.B.o_lt) (s.B.Γ.p (s.B.o + 1))) (s.mark.past.len (s.B.upTo s.B.o le_rfl s.B.o_lt)) s.mark.lost) ∨
            (fs = List.replicate 6 f₁ ∧ ∃ (h : s.B.o + 1 < s.B.n) (b : ℕ), s.B.Γ.fin s.B.o = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h) (s.B.Γ.fin s.B.o)) (s.mark.past.len (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h)) s.mark.lost)))

/-- **The field `CloseR` for `lawI` and `fitLost`, for every line, from `SeesArm`** -/
theorem closeR_arm {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q)
    (hT : ∀ k, (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)) :
    ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (w W : ℤ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 → 73 * 1048576 ≤ c.n →
      (c.J + K) / c.η + 40 ≤ c.n / 2097152 → 0 < c.pc → c.pc ≤ c.p₀ → KLine x w → ∀ (I : Inv) (m : Model) (K₀ : Set Win.Step) (Ω : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) → Set (ℤ × ℤ)) (N' : ℕ) (f₁ : ℝ), 0 < f₁ → f₁ < 1 → c.pc ≤ (1 - f₁) ^ 6 →
      m.e₀ = ((0, 0), 1) → kSteps x N' ⊆ K₀ → c.n ≤ N' → (∀ s t, s.ph = 6 → UnitMove s t → Ω t ⊆ Ω s) → (∀ t, t.ph = 7 → Ω t = ∅) → SeesArm ℓ Q c K Kf x W I Ω K₀ m f₁ → CloseR c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) m.ens (fitLost Ω K₀ m) := by
  classical
  obtain ⟨J₀, J₁, U⟩ := fall6 Fl Nu P hb hL
  refine ⟨J₀, J₁, fun c K Kf x w W Rm hη hK hJ₀ hJ₁ hp hq hn hc c0 c1 k I m K₀ Ω N' f₁ f0 f1 hpc e0 kK hN small sev hS C s p6 ns sf R lo hX => ?_⟩
  have sf0 : (ruleOf (Coins.still _)).safe c s.toL := (sameL s).safe sf
  have R0 : Round s.toL := (sameL s).round R
  obtain ⟨l, T, N, p, Rs, S, p0, p1, p2, b1, b2, p6', go, hco, hqq⟩ := U c K Kf x W Rm hη hK hJ₀ hJ₁ hp hq hn (Coins.still _) s.toL p6 ns sf0 R0 lo
  obtain ⟨fs, H, h⟩ := hS s l T N Rs p6 ns R lo hX S go hqq
  have front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2 := sf.2.1
  have deep : (s.B.Γ.p s.B.o).2 ≤ -73 := by
    have q : (73 : ℝ) ≤ av 5 (s.B.Γ.p s.B.o) := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) lo
    unfold av at q
    have q : (73 : ℤ) ≤ advance 5 (s.B.Γ.p s.B.o) := by exact_mod_cast q
    rw [adv_five] at q; omega
  have J0 := Rm.J
  have sm : ∀ t, UnitMove s t ∨ t.ph = 7 → Ω t ⊆ Ω s := fun t h => h.elim (small s t p6) fun h => by rw [sev t h]; exact Set.empty_subset _
  have hZ : ∀ u ∈ fitLost Ω K₀ m s, Good (Ω s) K₀ m.e₀ c.n s.mark.past s.B s.mark.lost u := fun u hu => fit_good ns hu
  have fin : ∀ (p' : Fin 7 → ℝ) (B₆ : Board) (Ω₆ : Set (ℤ × ℤ)) (_ : ∀ u ∈ fitLost Ω K₀ m s, FitsIn Ω₆ K₀ B₆ (u.cuts (s.B.steps fs.length))) (_ : ∀ i, 0 ≤ p' i) (_ : ∑ i, p' i = 1) (_ : c.pc ≤ p' 6) (_ : ∀ i : Fin 7, p' i ≠ 0 → (i : ℕ) < fs.length ∨ i = 6) (_ : UnitSix (Ω s) K₀ m (fitLost Ω K₀ m s) s.mark.past s.B fs (fun i => (Rs i).t))
      (t₆ : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (_ : (UnitMove s t₆ ∧ t₆.V = ((Rs 6).fare (costG ℓ) : ℝ)) ∨ (t₆.ph = 7 ∧ ¬ t₆.start ∧ t₆.V = s.V))
      (_ : ∀ u ∈ fitLost Ω K₀ m s, Good Ω₆ K₀ m.e₀ c.n s.mark.past B₆ s.mark.lost (u.cuts (s.B.steps fs.length)) → u.cuts (s.B.steps fs.length) ∈ fitLost Ω K₀ m t₆)
      (_ : ((∀ i, p' i = 0 ∨ c.p₀ ≤ p' i) ∧ c.pc ≤ c.p₀ ∧ ∑ i, p' i * (((Rs i).fare (costG ℓ) : ℝ) - s.V) ≤ -c.q) ∨ t₆.ph = 7),
      ∃ D : Coins (State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (Fin 7), (∀ i, D.p s i = p' i) ∧
        (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨ ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧
        (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ ∀ u ∈ fitLost Ω K₀ m s, ∃ ws ls v, m.ens.Run u ws fs ls v ∧ ls.length = fs.length ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), p' i ≠ 0 → ls[(i : ℕ)] ∈ fitLost Ω K₀ m (D.next s i)) ∧ v ∈ fitLost Ω K₀ m (D.next s 6) := by
    intro p' B₆ Ω₆ win hp0 hp1 h6 zero US t₆ a6 f6 HH
    have six := US.six
    have key : ∀ i : Fin 7, ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), (p' i ≠ 0 → (UnitMove s t ∧ t.V = ((Rs i).fare (costG ℓ) : ℝ)) ∨ (t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V)) ∧
        ((i : ℕ) < fs.length → ∀ u, Good (Ω s) K₀ m.e₀ c.n s.mark.past (Rs i).t (s.mark.lost ∪ {lostPt s.B i}) u → u ∈ fitLost Ω K₀ m t) ∧ (i = 6 → t = t₆) := fun i => by
      by_cases e : i = 6
      · subst e; exact ⟨t₆, fun _ => a6, fun h => absurd h (by change ¬ (6 < fs.length); omega), fun _ => rfl⟩
      · by_cases hi : (i : ℕ) < fs.length
        · obtain ⟨t, a, b⟩ := nextI (m := m) (K₀ := K₀) (Ω := Ω) Rm P hη hK k hn s p6 ns R0 front deep lo hX hc (Rs i) (b1 i) _ (H i hi) e0 kK hN sm
          exact ⟨t, fun _ => a, fun _ => b, fun h => absurd h e⟩
        · exact ⟨s, fun h => absurd (zero i h) (by tauto), fun h => absurd h hi, fun h => absurd h e⟩
    choose st s1 s2 s3 using key
    obtain ⟨D, d1, d2, d3, d4⟩ := coins_close s hp0 hp1 st (fun i => ((Rs i).fare (costG ℓ) : ℝ)) b1 J0 c0 h6 s1 (by rw [s3 6 rfl]; exact HH)
    refine ⟨D, d1, d2, d3, fun u hu => ?_⟩
    obtain ⟨ws, ls, r, r1, r2⟩ := six_run hZ US win u hu
    have len : ls.length = fs.length := by simpa using (Ensemble.Run.length _ _ _ _ _ r).1
    have n6 : p' 6 ≠ 0 := (c0.trans_le h6).ne'
    exact ⟨ws, ls, _, r, len, fun i hi pi => by rw [d4 i pi]; exact s2 i (by omega) _ (r1 i hi), by rw [d4 6 n6, s3 6 rfl]; exact f6 u hu r2⟩
  obtain ⟨j, jn, R6, dn⟩ := go
  rcases h with ⟨hf, H6, US⟩ | ⟨US, tch⟩
  · obtain ⟨t₆, a6, f6⟩ := nextI (m := m) (K₀ := K₀) (Ω := Ω) Rm P hη hK k hn s p6 ns R0 front deep lo hX hc (Rs 6) (b1 6) _ H6 e0 kK hN sm
    have fl : fs.length = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length := by rw [hf, List.length_map]
    obtain ⟨D, d1, d2, d3, run⟩ := fin p (Rs 6).t (Ω s) (fun u hu => by rw [R6, fl]; exact hu.1.1.1.done dn) p0 p1 (c1.trans p6') (fun i h => by
      by_contra q
      rw [not_or] at q
      refine h ?_
      rw [hco i, coin, if_neg (show ¬ (i : ℕ) = 6 from fun e => q.2 (Fin.ext e)), List.getD_eq_default _ _ (by rw [length_probs]; omega)]
      simp) US t₆ a6 (fun u _ g => f6 _ g) (Or.inl ⟨p2, c1, b2⟩)
    obtain ⟨t1, t2, t3⟩ := hT (unitK ⟨true, l, 0⟩ N)
    refine ⟨D, d2, d3, Ensemble.real_unit t1 (by have := US.six; omega) t2 t3 (fun i => (d1 i).trans (hco i)) fun u hu => ?_⟩
    obtain ⟨ws, ls, v, r, len, r1, r2⟩ := run u hu
    rw [hf] at r
    exact ⟨ws, ls, v, r, fun i hi => r1 i hi (by rw [hco i]; exact (coin_pos_of t2 t3 (Or.inr (by omega))).ne'), r2⟩
  · have mono : ∀ (u : Cell) (ws : List Try) (X Y : ℤ × ℤ), EdgeIn u.M X Y → EdgeIn (u.cuts ws).M X Y := fun u ws X Y h d hd e q hq => (Cell.mem_cuts _ _).2 (Or.inl (h d hd e q hq))
    obtain ⟨n, n6, hf, t₆, a6, f6⟩ : ∃ n, n ≤ 6 ∧ fs = List.replicate n f₁ ∧ ∃ t₆ : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), (t₆.ph = 7 ∧ ¬ t₆.start ∧ t₆.V = s.V) ∧
        ∀ u ∈ fitLost Ω K₀ m s, Good ∅ K₀ m.e₀ c.n s.mark.past s.B s.mark.lost (u.cuts (s.B.steps fs.length)) → u.cuts (s.B.steps fs.length) ∈ fitLost Ω K₀ m t₆ := by
      rcases tch with ⟨hf, b, vb, out⟩ | ⟨hf, hn1, b, vb, out⟩
      · obtain ⟨t, a, b'⟩ := touchI (m := m) (K₀ := K₀) Rm k (by linarith) s p6 ns R0 front deep e0 kK hN (Ω₆ := ∅) (fun t h => (sev t h).subset) le_rfl (by omega) s.B.o_lt (s.B.Γ.nb s.B.o_lt) vb s.B rfl out
        exact ⟨3, by norm_num, hf, t, a, fun u hu g => b' _ g (fun i i1 i2 => mono _ _ _ _ (edge_chain hu.1.1.1.chain i1 i2)) ((edge_tried u s.B).1 (by rw [hf]; simp))⟩
      · obtain ⟨t, a, b'⟩ := touchI (m := m) (K₀ := K₀) Rm k (by linarith) s p6 ns R0 front deep e0 kK hN (Ω₆ := ∅) (fun t h => (sev t h).subset) (Nat.le_succ _) (by omega) hn1 ⟨_, rfl⟩ vb s.B rfl out
        refine ⟨6, le_rfl, hf, t, a, fun u hu g => b' _ g (fun i i1 i2 => ?_) ((edge_tried u s.B).2 (by rw [hf]; simp))⟩
        rcases Nat.lt_or_ge i s.B.o with q | q
        · exact mono _ _ _ _ (edge_chain hu.1.1.1.chain i1 q)
        · obtain rfl : i = s.B.o := by omega
          exact (edge_tried u s.B).1 (by rw [hf]; simp)
    have fl : fs.length = n := by rw [hf, List.length_replicate]
    obtain ⟨D, d1, d2, d3, run⟩ := fin (fun i : Fin 7 => earCoin f₁ n i) s.B ∅ (fun u hu => ⟨fun q hq => (Cell.mem_cuts _ _).2 (Or.inl (hu.1.1.1.chain q hq)), fun _ _ _ h => h.elim, fun h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩) (fun i => earCoin_nonneg f0.le f1.le n i) (earCoin_sum f₁ n6) ((hpc.trans (pow_le_pow_of_le_one (by linarith) (by linarith) n6)).trans_eq (if_pos rfl).symm) (fun i h => by
      by_contra q
      rw [not_or] at q
      refine h ?_
      change earCoin f₁ n i = 0
      rw [earCoin, if_neg (show ¬ (i : ℕ) = 6 from fun e => q.2 (Fin.ext e)), if_neg (by omega)]) US t₆ (Or.inr a6) f6 (Or.inr a6.1)
    refine ⟨D, d2, d3, Ensemble.real_ear f0 f1 n6 d1 fun u hu => ?_⟩
    obtain ⟨ws, ls, v, r, len, r1, r2⟩ := run u hu
    rw [hf] at r
    exact ⟨ws, ls, v, r, fun i hi => r1 i hi (earCoin_pos f0 f1 (Or.inr (by omega))).ne', r2⟩

end KagomeFront

#print axioms KagomeFront.closeR_arm
