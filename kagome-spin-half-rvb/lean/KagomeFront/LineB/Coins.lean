/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.UnitCoins
import KagomeFront.LineB.Nine

/-! # The unit with the coins of the table, for every line

`unit_state_coinG`: as `unit_state_coin` (UnitCoins): the probabilities are those of the table of the line, result `i` is the board after the loss of step `i`, with the addition `Q` (lost cells).  `LegalisesG ℓ Q`: Lemmas 7.3, 7.4 with `Q`.
 -/

namespace KagomeFront

open Pic Cost

open Finset

variable {ℓ : Gen.Line}

/-- `Board.Next`, and the new board with its plan has the property `Q` -/
def Board.NextQG (ℓ : Gen.Line) (B : Board) (v : ℕ) (Q : Board → List ℕ → Prop) : Prop := ∃ t : Board, Renew B t ∧ t.g = B.g ∧ t.Fine ∧
  ∃ l T N, t.Rays l ∧ (∀ q ∈ l, 1 ≤ q) ∧ (∀ q ∈ l.tail, 2 ≤ q) ∧ t.Kind T N ∧ N ≠ 1 ∧ Gen.oldCost ℓ ⟨true, l, 0⟩ T N ≤ v ∧ Q t l

/-- Lemmas 7.3 and 7.4 with an addition: from a plan after the loss of step `i` one gets a legal plan, and it has the property `Q B l N i` -/
def LegalisesG (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) : Prop := ∃ J : ℕ, ∀ (B : Board) (l : List ℕ) (r T N i x : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J → i < 6 →
    ((x + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → B.PlanWG ℓ l r T N i x → B.NextQG ℓ (x + ℓ.allow) (Q B l N i)

theorem legalises_trueG (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) : LegalisesG ℓ (fun _ _ _ _ _ _ => True) := by
  obtain ⟨J, L⟩ : LegaliseWholeG ℓ := ⟨_, legalise_wholeG Fl Mo⟩
  refine ⟨J, fun B l r T N i x F room h i6 ch p => ?_⟩
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6⟩ := L B l r T N i x F room h i6 ch p
  exact ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, trivial⟩

/-- `unit_whole` with `Q` -/
theorem unit_whole_qG {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) : ∃ J C : ℕ, ∀ (B : Board) (l : List ℕ) (r T N : ℕ), B.Fine → 9 ≤ B.rr → B.GoodL ℓ l r T N J →
    let K := unitK ⟨true, l, 0⟩ N
    let ps := probs (Gen.losses ℓ K)
    (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧
      (∀ i, i < ps.length → ((cs.getD i 0 + J : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) → B.NextQG ℓ (cs.getD i 0 + ℓ.allow) (Q B l N i)) ∧ (∀ i, i < ps.length → cs.getD i 0 ≤ Gen.oldCost ℓ ⟨true, l, 0⟩ T N + C) ∧
      (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs).sum + full (Gen.losses ℓ K) * (1000 * edgesK K) ≤
        Gen.oldCost ℓ ⟨true, l, 0⟩ T N * ps.sum + full (Gen.losses ℓ K) * H ℓ.w K T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) := by
  obtain ⟨J₁, C, W⟩ := Gen.whole_w Fl hb
  obtain ⟨J₂, L⟩ := hL
  refine ⟨J₁ + J₂, C, fun B l r T N F room h => ?_⟩
  intro K ps
  rcases W B l r T N (h.mono (Nat.le_add_right _ _)) with s | ⟨cs, c1, c2, c4, c3⟩
  · exact Or.inl s
  · refine Or.inr ⟨cs, c1, fun i hi ch => ?_, c4, c3⟩
    have i6 : i < 6 := lt_of_lt_of_le hi (probs_sixG _)
    exact L B l r T N i _ F room (h.mono (Nat.le_add_left _ _)) i6 (le_trans (Int.ofNat_le.2 (Nat.add_le_add_left (Nat.le_add_left _ _) _)) ch) (c2 i hi)

/-- `Board.fall` with NAMED coins: the probabilities are those of the table (`coin`), and result `i` belongs to the loss of step `i` (`Q`).  **(8.1) with Lemmas 7.2 to 7.4 and 8.2 to 8.5, line A, as one step of a walk between boards.**  Index `6`: the unit is completed. -/
theorem Board.fall_coinG {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) : ∃ J₀ J₁ : ℕ, ∀ (B : Board) (l : List ℕ) (T N : ℕ), B.Sound l T N → 9 ≤ B.rr → (∀ j, j < 34 → B.g - 1 ≤ B.Γ.D (B.o - 1 - j)) →
    ((Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J₀ : ℕ) : ℤ) ≤ ℓ.eta * (advance B.g (B.Γ.p B.n) - advance B.g (B.Γ.p B.a)) →
    ∃ (p : Fin 7 → ℝ) (R : Fin 7 → B.Result), (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, p i = 0 ∨ 1 / 10 ^ 24 ≤ p i) ∧ (∀ i, (R i).fare (costG ℓ) ≤ Gen.oldCost ℓ ⟨true, l, 0⟩ T N + J₁) ∧
      ∑ i, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) ≤ -800 ∧
      1 / 10 ^ 24 ≤ p 6 ∧ ∃ (m : ℕ) (h : B.o + m < B.n), 1 ≤ m ∧ m ≤ 2 ∧ (R 6).t = B.go m h ∧ (N ≠ 0 → l.tail = [] → m = 2) ∧
        (∀ i : Fin 7, p i = coin (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) i) ∧ ∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q B l N i (R i).t (R i).l := by
  obtain ⟨J, C, U⟩ := unit_whole_qG Fl hb hL
  refine ⟨J + 64 * ℓ.eta + C, C + ℓ.allow, fun B l T N S rm low cheap => ?_⟩
  obtain ⟨r, G⟩ := Board.Fine.goodG Fl (J := J + 64 * ℓ.eta) (by omega) S.fine rm S.rays S.pos S.pos' S.kind low (by push_cast at cheap ⊢; omega)
  obtain ⟨m, h, l', T', N', m1, m2, S', hc, two⟩ := S.successG rm
  have even : ¬ (unitK ⟨true, l, 0⟩ N = 3 ∧ N = 1) := by
    rintro ⟨a, rfl⟩
    rcases l with _ | ⟨L, _ | ⟨L', q⟩⟩
    · have q := S.rays.1
      have on := B.o_lt
      rw [dirs_sum, List.sum_nil] at q
      omega
    · rw [Board.unit_one] at a; simp at a
    · have o := S.odd rfl (by simp)
      have o : L % 2 = 1 := o
      rw [Board.unit_more, if_neg (by omega), if_pos o] at a; omega
  have u := (U B l r T N S.fine rm (G.mono (by omega))).resolve_left even
  obtain ⟨cs, c1, c2, c4, c3⟩ := u
  obtain ⟨s1, s2, s3⟩ := probs_sumG Fl.toGood (unitK ⟨true, l, 0⟩ N)
  obtain ⟨n1, n2, n3⟩ := Nu (unitK ⟨true, l, 0⟩ N)
  have pl : (probs (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N))).length = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length := length_probs _
  generalize hps : probs (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) = ps at pl c1 c2 c3 c4 s1 s3 n3
  generalize hF : full (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) = F at c3 s1 s2 n2
  generalize hZ : 10000 ^ (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length = Z at s1 n1 n2
  have Z0 : 0 < Z := by rw [← hZ]; positivity
  -- the boards
  let R₀ : B.Result := ⟨B.go m h, l', T', N', Or.inl (Board.go_ahead m1 m2 h), rfl, S'⟩
  have ex : ∀ i, ∃ R : B.Result, i < ps.length → R.fare (costG ℓ) ≤ cs.getD i 0 + ℓ.allow ∧ Q B l N i R.t R.l := fun i => by
    by_cases hi : i < ps.length
    · have b := c4 i hi
      obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, a7⟩ := c2 i hi (by push_cast at cheap ⊢; omega)
      exact ⟨⟨t, l₁, T₁, N₁, Or.inr w, g, ⟨Ft, a1, a2, a3, a4, fun k => absurd k a5⟩⟩, fun _ => ⟨a6, a7⟩⟩
    · exact ⟨R₀, fun k => absurd k hi⟩
  choose Rf hR using ex
  have cost₀ : R₀.fare (costG ℓ) + H ℓ.w (unitK ⟨true, l, 0⟩ N) T N (if Beg.lone ⟨true, l, 0⟩ then 4 else l.headD 0 - 1) = Gen.oldCost ℓ ⟨true, l, 0⟩ T N := hc
  let p : ℕ → ℝ := fun i => if i = 6 then (F : ℝ) / Z else ((ps.getD i 0 : ℕ) : ℝ) / Z
  let R : ℕ → B.Result := fun i => if i < ps.length then Rf i else R₀
  have z : (0 : ℝ) < Z := by exact_mod_cast Z0
  have zb : (Z : ℝ) ≤ 10 ^ 24 := by exact_mod_cast n1
  have big : ∀ x : ℕ, 0 < x → 1 / 10 ^ 24 ≤ (x : ℝ) / Z := fun x hx => by
    have : (1 : ℝ) ≤ x := by exact_mod_cast hx
    exact div_le_div₀ (by linarith) this z zb
  have p6 : p 6 = (F : ℝ) / Z := if_pos rfl
  have pi : ∀ i, i < 6 → p i = ((ps.getD i 0 : ℕ) : ℝ) / Z := fun i hi => if_neg (by omega)
  have R6 : R 6 = R₀ := if_neg (by omega)
  have sm := sum_range_getD ps 6 n3
  refine ⟨fun i => p i, fun i => R i, fun i => ?_, ?_, fun i => ?_, fun i => ?_, ?_, ?_, m, h, m1, m2, ?_, two, fun i => ?_, fun i hi => ?_⟩
  · change 0 ≤ p i
    simp only [p]; split_ifs <;> positivity
  · rw [Fin.sum_univ_eq_sum_range p 7, Finset.sum_range_succ, p6, Finset.sum_congr rfl (fun i hi => pi i (Finset.mem_range.1 hi)), ← Finset.sum_div, ← add_div, div_eq_one_iff_eq z.ne']
    rw [← s1, ← sm]; push_cast; rfl
  · change p i = 0 ∨ 1 / 10 ^ 24 ≤ p i
    simp only [p]
    split_ifs with c
    · exact Or.inr (big F s2)
    · rcases Nat.lt_or_ge (i : ℕ) ps.length with c' | c'
      · right
        rw [List.getD_eq_getElem _ _ c']
        exact big _ (s3 _ (List.getElem_mem c'))
      · left; rw [List.getD_eq_default _ _ c']; simp
  · change (R i).fare (costG ℓ) ≤ _
    simp only [R]
    split_ifs with c
    · have := (hR i c).1; have := c4 i c; omega
    · omega
  · have key := unit_mean (P := fun i => ps.getD i 0) (v := fun i => (R i).fare (costG ℓ)) (c := fun i => cs.getD i 0) (E := ℓ.allow) (W := R₀.fare (costG ℓ)) Z0 (by rw [sm]; exact s1) (fun i _ hp => by
      have c : i < ps.length := by
        by_contra c
        exact hp (List.getD_eq_default _ _ (by omega))
      change (R i).fare (costG ℓ) ≤ _
      simp only [R, if_pos c]
      exact (hR i c).1) (zip_range ℓ.allow ps cs 6 c1 n3) cost₀ (by rw [sm]; exact c3) n2
    have e : ∑ i : Fin 7, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) = ∑ i ∈ range 7, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) :=
      Fin.sum_univ_eq_sum_range (fun i => p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ))) 7
    change ∑ i : Fin 7, p i * (((R i).fare (costG ℓ) : ℝ) - (Gen.oldCost ℓ ⟨true, l, 0⟩ T N : ℕ)) ≤ -800
    rw [e, Finset.sum_range_succ, p6, R6]
    refine le_trans (le_of_eq ?_) key
    congr 1
  · change 1 / 10 ^ 24 ≤ p 6
    rw [p6]; exact big F s2
  · change (R 6).t = _
    rw [R6]
  · change p i = _
    have z' : (10000 : ℝ) ^ (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length = (Z : ℝ) := by rw [← hZ]; push_cast; rfl
    rw [coin, hps, hF, z']
    simp only [p]
    split_ifs <;> rfl
  · have hi' : (i : ℕ) < ps.length := by rw [pl]; exact hi
    have e : R i = Rf i := if_pos hi'
    change Q B l N i (R i).t (R i).l
    rw [e]; exact (hR i hi').2

/-- **`UnitS` with the coins of the table** -/
def UnitQG (ℓ : Gen.Line) (c : Params) (K Kf : ℝ) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) : Prop := ∀ (C : Coins (State c K Kf (lawF (costG ℓ) c.n)) (Fin 7)) (s : State c K Kf (lawF (costG ℓ) c.n)), s.ph ≤ 5 → ¬ s.start → ¬ s.turn → (ruleOf C).safe c s →
  (1 ≤ s.ph → Round s ∧ (ruleOf C).Sector c s) →
  ∃ D : Coins (State c K Kf (lawF (costG ℓ) c.n)) (Fin 7), (ruleOf D).Fall c s ∧ (∀ i, UnitMove s (D.next s i)) ∧ (s.late → (ruleOf D).Two c.p₀ State.turn (fun t => t.B.Half) s) ∧
    ∃ l T N, s.B.Sound l T N ∧ s.V = (costG ℓ l T N : ℕ) ∧ (∀ i : Fin 7, D.p s i = coin (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)) i) ∧
      (∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → ∃ l', (D.next s i).B.Rays l' ∧ Q s.B l N i (D.next s i).B l') ∧
      ∃ (m : ℕ) (h : s.B.o + m < s.B.n), (D.next s 6).B = s.B.go m h

theorem UnitQG.unitF {c : Params} {K Kf : ℝ} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (h : UnitQG ℓ c K Kf Q) : UnitF (costG ℓ) c K Kf := fun C s a b d e f => by
  obtain ⟨D, u1, u2, u3, -⟩ := h C s a b d e f
  exact ⟨D, u1, u2, u3⟩

/-- **`At.unit` for line A with NAMED coins.**  `UnitS`, and: the probabilities are those of the table for the unit that the plan asks for, the result `i` is the board after the loss of step `i`, the result `6` the board in which the unit is cut. -/
theorem unit_state_coinG {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q) : ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → 0 ≤ c.K₂ → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 →
    73 * 1048576 ≤ c.n → UnitQG ℓ c K Kf Q := by
  classical
  obtain ⟨J₀, J₁, U⟩ := Board.fall_coinG Fl Nu hb hL
  refine ⟨J₀ + 64 * ℓ.eta, J₁, fun c K Kf Rm hη hK hK₂ hJ₀ hJ₁ hp hq hn C s h5 st tu sf RS => ?_⟩
  obtain ⟨E, -, -, -, l, T, N, S, hV⟩ := s.legal.2 st (by omega)
  have rm : 9 ≤ s.B.rr := by
    have h : (9 : ℝ) ≤ ((s.B.rr : ℤ) : ℝ) := sf.2.2 h5
    exact_mod_cast h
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
  obtain ⟨p, R, p0, p1, p2, r1, r2, p6, m, h, m1, m2, R6, two, hco, hqq⟩ := U s.B l T N S rm (low_of Rm hn RS E h5 far) (by change ((costG ℓ l T N + _ : ℕ) : ℤ) ≤ _; push_cast at cheap ⊢; omega)
  choose nx n1 n2 n3 n4 using fun i => next_stateF P hη hK hK₂ s h5 st sf.2.1 (R i)
  let D : Coins (State c K Kf (lawF (costG ℓ) c.n)) (Fin 7) := ⟨fun _ => p, fun _ => nx, fun _ => p0, fun _ => p1⟩
  have one : ∀ P : State c K Kf (lawF (costG ℓ) c.n) → Prop, P (nx 6) → c.p₀ ≤ (ruleOf D).chance P s := fun P hP => by
    unfold Coins.chance
    have q := Finset.single_le_sum (f := fun i => if P (nx i) then p i else 0) (fun i _ => by split_ifs; exacts [p0 i, le_rfl]) (Finset.mem_univ (6 : Fin 7))
    simp only [if_pos hP] at q
    exact (hp.trans p6).trans q
  have rdy := Board.go_ready h m1 m2
  refine ⟨D, ⟨fun i => ?_, fun i => ?_, ?_⟩, n1, fun lt => ⟨fun hh => ?_, fun _ => ?_⟩, l, T, N, S, hV, hco, fun i hi => ⟨(R i).l, ?_, ?_⟩, m, h, ?_⟩
  · rcases p2 i with e | e
    · exact Or.inl e
    · exact Or.inr (hp.trans e)
  · change (nx i).V - s.V ≤ c.J
    rw [n2, hV]
    have : ((R i).fare (costG ℓ) : ℝ) ≤ (costG ℓ l T N : ℕ) + J₁ := by exact_mod_cast r1 i
    linarith
  · change ∑ i, p i * ((nx i).V - s.V) ≤ -c.q
    simp only [n2, hV]
    linarith
  · -- the front is on the last ray: two edges are cut
    have hh : s.B.Γ.D s.B.o = s.B.g ∧ s.B.Γ.D (s.B.o - 1) = s.B.g := hh
    refine one _ (n4 6 lt ?_)
    rw [R6]
    have m2' : m = 2 := two (fun N0 => ?_) ?_
    · rcases rdy with r | ⟨r, -⟩
      · exact r
      · omega
    · rcases S.kind with ⟨r, -, C'⟩ | ⟨-, -, h3⟩
      · have r0 : r = 0 := by have := C'.N; omega
        subst r0
        exact C'.corner (by change s.B.Γ.D (s.B.o - 1 - 0) - s.B.Γ.D s.B.o = 0; rw [Nat.sub_zero, hh.1, hh.2]; ring)
      · have := S.fine.a_lt; omega
    · have f := dirs_last l 0 (by rintro rfl; have a := S.rays.1; rw [dirs_sum, List.sum_nil] at a; have := s.B.o_lt; omega) S.pos
      rw [S.rays.1] at f
      have on := s.B.o_lt
      have e := S.rays.2 (s.B.n - s.B.o - 1) (by omega)
      rw [show s.B.o + (s.B.n - s.B.o - 1) = s.B.n - 1 by omega, s.B.last (s.B.n - 1) (by omega), f, hh.1] at e
      rw [← List.length_eq_zero_iff, List.length_tail]; omega
  · refine one _ ?_
    rcases rdy with r | ⟨-, r⟩
    · exact Or.inl (n4 6 lt (by rw [R6]; exact r))
    · right; change (nx 6).B.Half; rw [n3, R6]; exact r
  · change (nx i).B.Rays _; rw [n3]; exact (R i).sound.rays
  · change Q s.B l N i (nx i).B _; rw [n3]; exact hqq i hi
  · change (nx 6).B = _; rw [n3, R6]

/-- the statement of `unit_state_coinG` -/
def UnitCoinG (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) : Prop := ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → 0 ≤ c.K₂ → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 →
    73 * 1048576 ≤ c.n → UnitQG ℓ c K Kf Q

theorem unitCoinB {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (hb : Gen.BeginningsK Gen.lineB) (hL : LegalisesG Gen.lineB Q) : UnitCoinG Gen.lineB Q := unit_state_coinG Gen.fullB numB (fareG Gen.fullB Gen.upperB aboveB) hb hL
theorem unitCoinC {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (hb : Gen.BeginningsK Gen.lineC) (hL : LegalisesG Gen.lineC Q) : UnitCoinG Gen.lineC Q := unit_state_coinG Gen.fullC numC (fareG Gen.fullC Gen.upperC aboveC) hb hL

end KagomeFront

#print axioms KagomeFront.unitCoinB
#print axioms KagomeFront.unitCoinC

namespace KagomeFront

end KagomeFront
