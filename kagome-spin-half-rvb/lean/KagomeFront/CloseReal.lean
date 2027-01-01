/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseEars
import KagomeFront.Escape

/-! # The field `close` with real coins, for every line, from ONE geometric statement

`SeesK`: in a state of phase 6 the unit is a run of the model either with the numbers of the table, or, if one of its edges or its overshoot goes to `K'`, with the number `f₁` of Lemma 9.2 (`ears_uniform`) for at most six tries.
`closeR_line`: then the unit has real coins, and either the cost falls or the circuit closes with a chance of at least `(1 - f₁)^6 ≥ pc`.  `shut_arm`: the field `shut` for a law whose states of phase 7 carry the closed arm. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Pic Cost

variable {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

theorem coin_pos_of {fs : List ℕ} (pos : ∀ p ∈ Pic.probs fs, 0 < p) (pos' : 0 < Pic.full fs) {i : ℕ} (h : i = 6 ∨ i < fs.length) : 0 < coin fs i := by
  unfold coin
  refine div_pos ?_ (by positivity)
  split_ifs with a
  · exact_mod_cast pos'
  · have j : i < (Pic.probs fs).length := by rw [length_probs]; exact h.resolve_left a
    rw [List.getD_eq_getElem _ _ j]
    exact_mod_cast pos _ (List.getElem_mem j)

/-- **The field `close` away from `K'`**: the coins of the table are real -/
theorem close_table (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) (hpc : 0 < c.pc) {C : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7)}
    (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p6 : s.ph = 6) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (R : Round s) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o)) {p : Fin 7 → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) {Rs : Fin 7 → s.B.Result}
    (r1 : ∀ i, ((Rs i).fare f : ℝ) ≤ s.V + c.J) (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152) (h6 : c.pc ≤ p 6)
    (H : (∀ i, p i = 0 ∨ c.p₀ ≤ p i) ∧ c.pc ≤ c.p₀ ∧ ∑ i, p i * (((Rs i).fare f : ℝ) - s.V) ≤ -c.q) (fresh : Fin 7 → Set (ℤ × ℤ)) {m : Ensemble} {z : State c K Kf (lawK c K Kf (lawF f c.n) x W) → Set m.St} {fs : List ℕ} (hp : ∀ i : Fin 7, p i = coin fs i)
    (t1 : ∀ f ∈ fs, f ≤ 10000) (n6 : fs.length ≤ 6) (t2 : ∀ p ∈ Pic.probs fs, 0 < p) (t3 : 0 < Pic.full fs) (run : RunsAt m z s Rs fresh (fs.map fun f : ℕ => (f : ℝ) / 10000)) :
    ∃ D : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7), (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨
        ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧ (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ m.RealAt D z s := by
  obtain ⟨D, d1, d2, d3, d4⟩ := closeK_gen (C := C) Rm P hη hK k hn hpc s p6 ns sf R lo p0 p1 (Rs := Rs) r1 hX hc h6 (Or.inl H) fresh
  refine ⟨D, d2, d3, Ensemble.real_unit t1 n6 t2 t3 (fun i => (d1 i).trans (hp i)) fun u hu => ?_⟩
  obtain ⟨ws, ls, v, r, a1, a2⟩ := run u hu
  have len : ls.length = fs.length := by simpa using (Ensemble.Run.length _ _ _ _ _ r).1
  exact ⟨ws, ls, v, r, fun i hi => a1 i hi _ (d4 i (by rw [hp i]; exact (coin_pos_of t2 t3 (Or.inr (by omega))).ne')), a2 _ (d4 6 (by rw [hp 6]; exact (coin_pos_of t2 t3 (Or.inl rfl)).ne'))⟩

/-- **What is left of the field `close`: the next exact statement.**  In every state of phase 6 (deep, `Round`), for the results `Rs` of Lemmas 7.3, 7.4: the unit is a run with the numbers of the table, or (`K'` in the window: an edge of the unit or the overshoot ends on `K'`) a run of `n` tries with the number `f₁` -/
def SeesK (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (W : ℤ) (m : Ensemble) (z : State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W) → Set m.St)
    (fresh : ∀ s : State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W), (Fin 7 → s.B.Result) → Fin 7 → Set (ℤ × ℤ)) (f₁ : ℝ) : Prop :=
  ∀ (s : State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W)) (l : List ℕ) (T N : ℕ) (Rs : Fin 7 → s.B.Result), s.ph = 6 → ¬ s.start → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.B.Sound l T N →
    (∃ (j : ℕ) (h : s.B.o + j < s.B.n), 1 ≤ j ∧ j ≤ 2 ∧ (Rs 6).t = s.B.go j h) → (∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q s.B l N i (Rs i).t (Rs i).l) →
    RunsAt m z s Rs (fresh s Rs) ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map fun f : ℕ => (f : ℝ) / 10000) ∨
      ∃ (n i₀ b : ℕ) (v : ℤ × ℤ), n ≤ (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ∧ s.B.o ≤ i₀ ∧ i₀ ≤ s.B.o + 2 ∧ i₀ < s.B.n ∧ Nb (s.B.Γ.p i₀) v ∧ v = kn x b ∧ RunsAt m z s Rs (fresh s Rs) (List.replicate n f₁)

/-- **The field `close` with real coins for every line**; `hT`: the numbers of the table are chances -/
theorem closeR_line {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q)
    (hT : ∀ k, (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)) :
    ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (w W : ℤ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 → 73 * 1048576 ≤ c.n →
      (c.J + K) / c.η + 40 ≤ c.n / 2097152 → 0 < c.pc → c.pc ≤ c.p₀ → KLine x w → ∀ (m : Ensemble) (z : State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W) → Set m.St) (fresh) (f₁ : ℝ), 0 < f₁ → f₁ < 1 → c.pc ≤ (1 - f₁) ^ 6 → SeesK ℓ Q c K Kf x W m z fresh f₁ →
      ∀ (C : Coins (State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W)) (Fin 7)) (s : State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W)), s.ph = 6 → ¬ s.start → (ruleOf C).safe c s → Round s →
        c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 →
        ∃ D : Coins (State c K Kf (lawK c K Kf (lawF (costG ℓ) c.n) x W)) (Fin 7), (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨
          ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧ (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ m.RealAt D z s := by
  classical
  obtain ⟨J₀, J₁, U⟩ := Board.fall_coinG Fl Nu hb hL
  refine ⟨J₀ + 64 * ℓ.eta, J₁, fun c K Kf x w W Rm hη hK hJ₀ hJ₁ hp hq hn hc c0 c1 k en z fresh f₁ f0 f1 hpc hS C s p6 ns sf R lo hX => ?_⟩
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
  obtain ⟨p, Rs, p0, p1, p2, r1, r2, p6', m', h, mm1, mm2, R6, -, hco, hqq⟩ := U s.B l T N S rr9 (low6 Rm (by linarith) p6 R q1 deep far) (by change ((costG ℓ l T N + _ : ℕ) : ℤ) ≤ _; push_cast at cheap ⊢; omega)
  have b1 : ∀ i, ((Rs i).fare (costG ℓ) : ℝ) ≤ s.V + c.J := fun i => by
    rw [hV]
    have : ((Rs i).fare (costG ℓ) : ℝ) ≤ (costG ℓ l T N : ℕ) + J₁ := by exact_mod_cast r1 i
    linarith
  have b2 : ∑ i, p i * (((Rs i).fare (costG ℓ) : ℝ) - s.V) ≤ -c.q := by
    rw [hV]
    have : ∑ i, p i * (((Rs i).fare (costG ℓ) : ℝ) - (costG ℓ l T N : ℕ)) ≤ -800 := r2
    linarith
  have n6 : (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ≤ 6 := by rw [← length_probs]; exact (Nu _).2.2
  rcases hS s l T N Rs p6 ns R lo S ⟨m', h, mm1, mm2, R6⟩ hqq with r | ⟨n, i₀, b, v, e1, e2, e3, e4, e5, e6, r⟩
  · obtain ⟨t1, t2, t3⟩ := hT (unitK ⟨true, l, 0⟩ N)
    exact close_table (C := C) Rm P hη hK k hn c0 s p6 ns sf R lo p0 p1 b1 hX hc (c1.trans (hp.trans p6')) ⟨fun i => (p2 i).imp id hp.trans, c1, b2⟩ (fresh s Rs) hco t1 n6 t2 t3 r
  · obtain ⟨D, d1, d2, d3⟩ := close_ears (C := C) Rm P hη hK k hn s p6 ns sf R lo b1 hX hc (fresh s Rs) e2 e3 e4 e5 e6 f0 f1 (e1.trans n6) (hpc.trans (pow_le_pow_of_le_one (by linarith) (by linarith) (e1.trans n6))) r
    exact ⟨D, Or.inr d1, d2, d3⟩

/-- the closed arm as a memory: the old memory, the chain, the plan up to the node `i₀` and the edge to `v` on `K'` -/
def Past.shut (A : Past) (B : Board) (v : ℤ × ℤ) : Past := ⟨A.len B, A.arm B v, fun _ => 6⟩

/-- **The field `shut` for a law whose states of phase 7 carry the closed arm `A s`** (`Past.shut`; `closed_end_arm` gives `law7` for it).  `law7`: the law in phase 7; `fit`: in a fitting state the steps of `K'` and of the arm are cut, and its lost points are among those of the state; `D0`: the model -/
theorem shut_arm {St : Type*} {m : Ensemble} {ph : St → ℕ} {A : St → Past} {L : St → Set (ℤ × ℤ)} {z : St → Set m.St} {n : ℝ} (CutIn : m.St → ℤ × ℤ → ℤ × ℤ → Prop) (LostIn : m.St → Set (ℤ × ℤ))
    (D0 : ∀ u n M q, Surrounds (CutIn u) (LostIn u) n M q → m.Osc u 0) (law7 : ∀ s, ph s = 7 → ∃ M q, Surrounds (fineCut (cutBy x (A s).p (A s).e)) (L s) n M q)
    (fit : ∀ s, ph s = 7 → ∀ u ∈ z s, (∀ v w, fineCut (cutBy x (A s).p (A s).e) v w → CutIn u v w) ∧ LostIn u ⊆ L s) : ∀ s, ph s = 7 → ∀ u ∈ z s, m.Osc u 0 :=
  shut_of CutIn LostIn D0 fun s h u hu => by
    obtain ⟨M, q, H⟩ := law7 s h
    exact ⟨_, _, n, M, q, H, fit s h u hu⟩

end KagomeFront

#print axioms KagomeFront.closeR_line
#print axioms KagomeFront.shut_arm
