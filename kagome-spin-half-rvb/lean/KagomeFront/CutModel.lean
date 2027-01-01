/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.AssembledE
import KagomeFront.BackFront
import KagomeFront.SaneI

/-! # A model of the assumptions in which chain, memory and circuit are really cut

`cutModel`: a state is the set of the steps that are cut; a try cuts ONE step, a loss cuts nothing and the step may be tried again; all ratios are 1.  `zcut s`: in `u` are cut `K'`, all edges of the memory of `s`, and all steps of the chain with the overshoots at its corners.
`zcut_closed`: a state of the model that fits a state of phase 7 contains a circuit of cut steps with winding number 1 round `e_0`.  `runs_cut`, `last_cut`, `begin_cut`, `fail_cut`, `close_cut`: the fields of `LeftE`.
What this does NOT show: that a step is tried only once (`opn`, windows), and that a lost cell lies outside.
`turn_blind`: why `LeftT` does not do: its clause for the raise speaks of EVERY next state; if a fitting state has the memory cut, then it has EVERY memory cut that the law allows. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Pic Cost

/-- the fields of `Zok` but for the raise, `osc`, `shut` -/
structure ZokE (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (g : Set (ℤ × ℤ) → Set (ℤ × ℤ)) (m : Ensemble) (z : State c K Kf (lawI c K Kf Λ x W I) → Set m.St) (h : ℝ) (up : ℕ)
    (pick : State c K Kf (lawI c K Kf Λ x W I) → ℕ) : Prop where
  last : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), ¬ s.start → Round s → LastMove s t → t.mark.past = s.mark.past → (∀ i, t.B.Γ.p i = s.B.Γ.p i) → t.B.n ≤ s.B.n → t.mark.lost = g s.mark.lost → z s ⊆ z t
  fail : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), (ruleOf (Coins.still _)).failed c s → t.start → t.ph = 0 → t.B.Γ.p t.B.a = kn x (pick s) → t.mark.lost = g s.mark.lost → z s ⊆ z t
  begin_ : ∀ s t t' : State c K Kf (lawI c K Kf Λ x W I), s.start → s.ph = 0 → ¬ s.Low → (ruleOf (Coins.still _)).Fresh c s t → t.B.a + c.lam = t.B.o → (∀ k, t.B.Γ.D k = 0) → t.mark.past.e = 0 → t.mark.lost = g s.mark.lost →
    t'.start → t'.ph = 0 → (∀ a : ℕ, s.B.Γ.p s.B.a = kn x a → 1 ≤ x (a - up) → t'.B.Γ.p t'.B.a = kn x (a - up)) → t'.mark.lost = g (s.mark.lost ∪ lostLine t.B) →
      ∀ u ∈ z s, ∃ ws fs ls v, m.Run u ws fs ls v ∧ (fs.map (fun f => 1 - f)).prod = c.ps ∧ (∀ l ∈ ls, l ∈ z t') ∧ v ∈ z t

section moves
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ} {I : Inv} {g : Set (ℤ × ℤ) → Set (ℤ × ℤ)} {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop}

theorem last_E (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hW : w + 6 ≤ W) (w2 : 27 + (w : ℝ) ≤ c.K₂) (b1 : K / c.η + 1 ≤ c.n / 1048576) (b2 : 9 + c.K₂ + w ≤ c.n / 4) (Kp : Keep c K Kf (lawF f c.n) x W I g Q)
    {m : Ensemble} {z : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set m.St} {h : ℝ} {up : ℕ} {pick} (Z : ZokE c K Kf (lawF f c.n) x W I g m z h up pick) : LastR c K Kf (lawI c K Kf (lawF f c.n) x W I) m z := by
  intro C s p5 ns tn sf R S d
  obtain ⟨t, M, e1, e2, -, -, e5, e6, -⟩ := lastK_state (C := Coins.still _) Rm P hη hK k hW w2 b1 b2 s.toL p5 ns tn ((sameL s).safe sf) ((sameL s).sector S) d
  have M' : LastMove s.toL (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)) := ⟨M.turn, M.low, M.ph, M.start, M.a, M.o, M.chain, M.below, M.cost⟩
  have i := Kp.last s _ ns p5 M' e1 e5 e6 rfl
  have h1 : (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).start → Bare (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).B := fun h => absurd h M.start
  have h7 : (t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).ph ≠ 7 := by change t.ph ≠ 7; rw [M.ph]; norm_num
  have M2 := M'.toI (I := I) h1 (fun _ _ => i) h7
  exact ⟨Coins.to ((t.relabel (by rw [M.ph]; norm_num) (g s.mark.lost)).toI (I := I) h1 (fun _ _ => i) h7), fun _ => ⟨M2, Z.last s _ ns R M2 e1 e5 e6 rfl⟩⟩

theorem begin_E (P : Fare f η) (Rm : Room c K Kf) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (hK₀ : 14 * (η : ℝ) ≤ c.K₀) (l3 : 3 ≤ c.lam) (lf : (c.lam : ℝ) ≤ Kf) (hn : 4 * Kf + 8 ≤ c.n) (ps0 : 0 < c.ps) (ps1 : c.ps < 1) (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂)
    (Kp : Keep c K Kf (lawF f c.n) x W I g Q) {m : Ensemble} {z : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set m.St} {h : ℝ} {up : ℕ} (hup : (up : ℝ) ≤ c.K₂) {pick}
    (Z : ZokE c K Kf (lawF f c.n) x W I g m z h up pick) : BeginR c K Kf (lawI c K Kf (lawF f c.n) x W I) m z := by
  intro C s st p0
  have H := sameI s (by omega)
  have K2 : 0 ≤ c.K₂ := by have := Rm.K₂; have := Rm.Kf2; linarith
  have n6 : 6 ≤ c.n := by have := Rm.Kf2; linarith
  obtain ⟨_, _, t, t', D, -, q1, -, -, r1, r2, r3, r4, r5, F, r6, -⟩ := begins_f P Rm hη hK hK₀ l3 lf hn ps0.le ps1.le (up := 0) (by push_cast; exact K2) (Coins.still _) s.mark.low (H.start.2 st) (H.ph.trans p0)
  obtain ⟨a, a1, ea⟩ := s.legal.1.2.1 st
  have xa : 1 ≤ x a := by have := (s.legal.2.1 st).1; rw [ea] at this; exact this
  have eb : t.B.Γ.p t.B.a = kn x a := (show t.B.Γ.p t.B.a = s.mark.low.B.Γ.p s.mark.low.B.a from F.base).trans (by rw [H.B]; exact ea)
  have sz : ∀ j, |av j (kn x a)| ≤ c.n / 4 := fun j => by have := s.mark.low.legal.1 (Or.inl (H.start.2 st)) j; rw [H.B, ea] at this; exact this
  have an : (a : ℝ) ≤ c.n / 4 := by
    have := (abs_le.1 (sz 5)).2
    unfold av at this; rw [adv5] at this
    change ((-(-(a : ℤ)) : ℤ) : ℝ) ≤ _ at this
    rw [neg_neg] at this; exact_mod_cast this
  obtain ⟨t1, ht1⟩ : ∃ t1 : State c K Kf (lawK c K Kf (lawF f c.n) x W), t1 = freshOver t F.ph F.start n6 F.far a1 xa eb (fun j => by have := (abs_le.1 (sz j)).2; linarith) (g s.mark.lost) := ⟨_, rfl⟩
  have i1 := Kp.first s t1 st p0 (by rw [ht1]; exact F.ph) (by rw [ht1]; exact F.start) (by rw [ht1]; exact eb.trans ea.symm) (by rw [ht1]; rfl) (by rw [ht1]; rfl)
  have h7 : t1.ph ≠ 7 := by rw [ht1]; change t.ph ≠ 7; rw [show t.ph = 0 from F.ph]; norm_num
  have fresh : (ruleOf (Coins.still _)).Fresh c s (t1.toI (I := I) (fun h => absurd h (by rw [ht1]; exact F.start)) (fun _ _ => i1) h7) := by
    subst ht1
    refine ⟨F.ph, F.start, F.clock, eb.trans ea.symm, F.X, F.depth, F.far, ?_, F.late⟩
    exact F.front
  -- the next start after a loss
  obtain ⟨b, b1, b2, b3, b4, b5⟩ : ∃ b : ℕ, b ≤ a ∧ 1 ≤ x b ∧ x b ≤ x a ∧ x a - up ≤ x b ∧ (1 ≤ x (a - up) → b = a - up) := by
    by_cases q : 1 ≤ x (a - up)
    · have l := k.lip (a - up) up
      have : up ≤ a := by
        by_contra h
        rw [show a - up = 0 by omega, k.zero] at q; omega
      rw [Nat.sub_add_cancel this] at l
      exact ⟨a - up, by omega, q, l.1, by omega, fun _ => rfl⟩
    · exact ⟨a, le_rfl, xa, le_rfl, by omega, fun h => absurd h q⟩
  have b0 : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with e | e
    · rw [e, k.zero] at b2; omega
    · exact e
  obtain ⟨t2, s1, s2, s3, s4, s5, s6⟩ := start_K (c := c) (K := K) (Kf := Kf) (f := f) (W := W) k wK b0 ((Nat.cast_le.2 b1).trans an) (g (s.mark.lost ∪ lostLine t.B))
  obtain ⟨T1, hT1⟩ : ∃ T1, T1 = t1.toI (I := I) (fun h => absurd h (by rw [ht1]; exact F.start)) (fun _ _ => i1) h7 := ⟨_, rfl⟩
  obtain ⟨T2, hT2⟩ : ∃ T2, T2 = t2.toI (I := I) (fun _ => ⟨by rw [s3]; exact b2, s5, s6⟩) (fun h => absurd s1 h) (by rw [s2]; norm_num) := ⟨_, rfl⟩
  have T1s : ¬ T1.start := by rw [hT1]; change ¬ t1.start; rw [ht1]; exact F.start
  have T2s : T2.start := by rw [hT2]; exact s1
  have T2b : T2.B.Γ.p T2.B.a = kn x b := by rw [hT2]; exact s3
  rw [← hT1] at fresh
  let N' : Coins (State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (Fin 7) := ⟨fun _ => D.p s.mark.low, fun _ i => if i = 6 then T1 else T2, fun _ => D.p_nonneg _, fun _ => D.p_sum _⟩
  have ch : D.chance (fun t => ¬ t.start) s.mark.low = N'.chance (fun t => ¬ t.start) s := by
    refine chance_eq (P := fun t => ¬ t.start) (P' := fun t => ¬ t.start) D N' (fun _ => rfl) fun i => Or.inr ?_
    change ¬ (D.next s.mark.low i).start ↔ ¬ (if i = 6 then T1 else T2).start
    by_cases j : i = 6
    · rw [if_pos j, j, r4]; exact iff_of_true F.start T1s
    · rw [if_neg j, r5 i j]; exact iff_of_false (fun h => h q1) (fun h => h T2s)
  refine ⟨N', le_trans r6 (le_of_eq ch), fun i => ?_, fun lo => ?_⟩
  · change (ruleOf _).Fresh c s (if i = 6 then T1 else T2) ∨ ((if i = 6 then T1 else T2).start ∧ (if i = 6 then T1 else T2).ph = 0 ∧ _ ≤ av 0 ((if i = 6 then T1 else T2).B.Γ.p (if i = 6 then T1 else T2).B.a) ∧
      av 0 ((if i = 6 then T1 else T2).B.Γ.p (if i = 6 then T1 else T2).B.a) ≤ _)
    by_cases j : i = 6
    · rw [if_pos j]; exact Or.inl ⟨fresh.ph, fresh.start, fresh.clock, fresh.base, fresh.X, fresh.depth, fresh.far, fresh.front, fresh.late⟩
    · rw [if_neg j]
      refine Or.inr ⟨T2s, by rw [hT2]; exact s2, ?_, ?_⟩
      · rw [T2b, ea, av0_kn, av0_kn]
        have : (x a : ℝ) - up ≤ x b := by exact_mod_cast b4
        linarith
      · rw [T2b, ea, av0_kn, av0_kn]; exact_mod_cast b3
  · refine Ensemble.real_start (win := 6) ps0 ps1 r3 fun u hu => ?_
    have lt1 : lostLine T1.B = lostLine t.B := by rw [hT1]; change lostLine t1.B = _; rw [ht1]; rfl
    obtain ⟨ws, fs, ls, v, z1, z2, z3, z4⟩ := Z.begin_ s T1 T2 st p0 lo fresh (by rw [hT1]; change t1.B.a + _ = t1.B.o; rw [ht1]; exact r1) (by rw [hT1]; change ∀ k, t1.B.Γ.D k = 0; rw [ht1]; exact r2)
      (by rw [hT1]; change t1.mark.past.e = 0; rw [ht1]; rfl) (by rw [hT1]; change t1.mark.lost = _; rw [ht1]; rfl) T2s (by rw [hT2]; exact s2)
      (fun a' ha' q => by
        have : a' = a := kn_row (ha'.symm.trans ea)
        subst this
        rw [T2b, b5 q]) (by rw [lt1, hT2]; exact s4) u hu
    exact ⟨ws, fs, ls, v, z1, z2, fun j j6 l hl => by change l ∈ z (if j = 6 then T1 else T2); rw [if_neg j6]; exact z3 l hl, by change v ∈ z (if (6 : Fin 7) = 6 then T1 else T2); rw [if_pos rfl]; exact z4⟩

theorem fail_E (k : KLine x w) (wK : (w : ℝ) ≤ c.K₂) {m : Ensemble} {z : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set m.St} {h : ℝ} {up : ℕ} {pick} (pk : PickOk x pick) (Z : ZokE c K Kf (lawF f c.n) x W I g m z h up pick) :
    FailR c K Kf (lawI c K Kf (lawF f c.n) x W I) m z := by
  intro C s fa
  have fa' : (ruleOf (Coins.still _)).failed c s := SameB.failed (C := C) ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl⟩ fa
  obtain ⟨a1, a2, a3, a4⟩ := pk s fa'
  have b0 : 1 ≤ pick s := by
    rcases Nat.eq_zero_or_pos (pick s) with e | e
    · rw [e, k.zero] at a1; omega
    · exact e
  obtain ⟨t, s1, s2, s3, s4, s5, s6⟩ := start_K (c := c) (K := K) (Kf := Kf) (f := f) (W := W) k wK b0 a2 (g s.mark.lost)
  have e : av 0 (t.B.Γ.p t.B.a) = x (pick s) := by rw [s3, av0_kn]
  refine ⟨Coins.to (t.toI (I := I) (fun _ => ⟨by rw [s3]; exact a1, s5, s6⟩) (fun h => absurd s1 h) (by rw [s2]; norm_num)), fun _ => ⟨s1, s2, ?_, ?_, Z.fail s _ fa' s1 s2 s3 s4⟩⟩
  · exact a4.trans (le_of_eq e.symm)
  · exact (le_of_eq e).trans a3
end moves

/-! ## The model -/

/-- a state: the steps that are cut -/
@[reducible] def cutModel : Ensemble where
  St := Set Win.Step
  Step := Win.Step
  R _ := {1}
  cut u s := insert s u
  lose u _ := u
  Tries _ _ f := 0 ≤ f ∧ f ≤ 1
  unit _ _ _ h := h
  split _ _ f _ y hy := ⟨1, rfl, 1, rfl, by have e : y = 1 := hy; rw [e]; ring⟩

theorem cut_osc (u : cutModel.St) {d : ℝ} (h : 0 ≤ d) : cutModel.Osc u d := fun a ha b hb => by
  have e : a = 1 := ha; have e' : b = 1 := hb
  rw [e, e', sub_self, abs_zero]; exact h

theorem cut_run : ∀ (ws : List Win.Step) (fs : List ℝ) (u : Set Win.Step), ws.length = fs.length → (∀ f ∈ fs, 0 ≤ f ∧ f ≤ 1) → ∃ (ls : List (Set Win.Step)) (v : Set Win.Step), cutModel.Run u ws fs ls v ∧ (∀ l ∈ ls, u ⊆ l) ∧ u ⊆ v ∧ ∀ s ∈ ws, s ∈ v
  | [], [], u, _, _ => ⟨[], u, by first | exact ⟨rfl, rfl⟩ | (simp only [Ensemble.Run]; done) | (simp only [Ensemble.Run]; trivial) | (rw [Ensemble.Run]; exact ⟨rfl, rfl⟩), by simp, subset_rfl, by simp⟩
  | [], f :: fs, _, l, _ => by simp at l
  | a :: ws, [], _, l, _ => by simp at l
  | a :: ws, f :: fs, u, l, h => by
    obtain ⟨ls, v, r, r1, r2, r3⟩ := cut_run ws fs (insert a u) (by simpa using l) fun g hg => h g (List.mem_cons_of_mem _ hg)
    have sub : u ⊆ insert a u := Set.subset_insert _ _
    refine ⟨u :: ls, v, ?_, fun b hb => ?_, sub.trans r2, fun s hs => ?_⟩
    · simp only [Ensemble.Run]
      exact ⟨h f List.mem_cons_self, ls, rfl, r⟩
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact subset_rfl
      · exact sub.trans (r1 b hb)
    · rcases List.mem_cons.1 hs with rfl | hs
      · exact r2 (Set.mem_insert _ _)
      · exact r3 s hs

theorem U_neg : ∀ d < 6, ∃ e, e < 6 ∧ Win.U e = (-(Win.U d).1, -(Win.U d).2) := fun d hd => by
  interval_cases d
  exacts [⟨3, by decide⟩, ⟨4, by decide⟩, ⟨5, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]

/-- the three steps of the coarse edge from `X` to `Y` are cut -/
def EdgeIn (u : Set Win.Step) (X Y : ℤ × ℤ) : Prop := ∀ d < 6, Y = X + Win.U d → ∀ s ∈ Win.fine X d, s ∈ u
/-- all edges of an arm are cut -/
def ArmIn (u : Set Win.Step) (P : ℕ → ℤ × ℤ) (m : ℕ) : Prop := ∀ i < m, EdgeIn u (P i) (P (i + 1))
/-- `K'` is cut -/
def LineIn (u : Set Win.Step) (x : ℕ → ℤ) : Prop := ∀ j, EdgeIn u (kn x (j + 1)) (kn x j)
/-- only the steps of `K'` -/
def lineSteps (x : ℕ → ℤ) : Set Win.Step := {s | ∃ j d, d < 6 ∧ kn x j = kn x (j + 1) + Win.U d ∧ s ∈ Win.fine (kn x (j + 1)) d}

theorem EdgeIn.mono {u v : Set Win.Step} (h : u ⊆ v) {X Y : ℤ × ℤ} (k : EdgeIn u X Y) : EdgeIn v X Y := fun d hd e s hs => h (k d hd e s hs)

theorem edge_chain {u : Set Win.Step} {B : Board} (h : ∀ s ∈ B.chainCut, s ∈ u) {k : ℕ} (k1 : B.a ≤ k) (k2 : k < B.o) : EdgeIn u (B.Γ.p k) (B.Γ.p (k + 1)) := fun d hd e s hs => by
  have on := B.o_lt
  rw [B.Γ.step k (by omega), u_dir6] at e
  obtain rfl := U_inj _ (dir6_lt _) d hd (add_left_cancel e)
  exact h s ⟨k, k1, k2, Or.inl hs⟩

/-- there is a cut step from `v` to `w` -/
def StepIn (u : Set Win.Step) (v w : ℤ × ℤ) : Prop := ∃ d, d < 6 ∧ w = v + Win.U d ∧ Win.stp v d ∈ u

theorem stepIn_of {u : Set Win.Step} {a b v w : ℤ × ℤ} {r : ℤ} (E : EdgeIn u a b) (r0 : 0 ≤ r) (r2 : r ≤ 2) (hv : v = third a b r) (hw : w = third a b (r + 1)) (nb : ∃ d, d < 6 ∧ w = v + Win.U d) : StepIn u v w := by
  obtain ⟨d, hd, e⟩ := nb
  have e1 : b.1 - a.1 = (Win.U d).1 := by have := congrArg Prod.fst e; rw [hv, hw] at this; simp only [third, Prod.fst_add] at this; linarith
  have e2 : b.2 - a.2 = (Win.U d).2 := by have := congrArg Prod.snd e; rw [hv, hw] at this; simp only [third, Prod.snd_add] at this; linarith
  have hb : b = a + Win.U d := Prod.ext (by rw [Prod.fst_add]; linarith) (by rw [Prod.snd_add]; linarith)
  refine ⟨d, hd, e, E d hd hb _ ?_⟩
  have o : v = Win.org a d r.toNat := by
    rw [hv]; unfold third Win.org Win.go
    rw [e1, e2]
    have q : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg r0
    rw [q]
  rw [o]
  unfold Win.fine
  obtain h | h | h : r.toNat = 0 ∨ r.toNat = 1 ∨ r.toNat = 2 := by omega
  all_goals rw [h]; simp

/-- **the circuit is really cut** -/
theorem closed_cut {u : Set Win.Step} {x : ℕ → ℤ} {P : ℕ → ℤ × ℤ} {m : ℕ} {L : Set (ℤ × ℤ)} {n : ℝ} {M : ℕ} {q : ℕ → ℤ × ℤ} (h1 : LineIn u x) (h2 : ArmIn u P m) (H : Surrounds (fineCut (cutBy x P m)) L n M q) : Surrounds (StepIn u) ∅ n M q := by
  have E : ∀ a b, cutBy x P m a b → EdgeIn u a b := by
    rintro a b (⟨j, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩)
    · exact h1 j
    · exact h2 i hi
  refine ⟨H.closed, fun i hi => ⟨(H.edge i hi).1, ?_⟩, H.round, H.off, H.size, fun z hz => hz.elim⟩
  obtain ⟨⟨d, e⟩, k⟩ := H.edge i hi
  rw [u_dir6] at e
  rcases k with ⟨a, b, r, c, r0, r2, hv, hw⟩ | ⟨a, b, r, c, r0, r2, hv, hw⟩
  · exact Or.inl (stepIn_of (E a b c) r0 r2 hv hw ⟨_, dir6_lt d, e⟩)
  · obtain ⟨d', h', n'⟩ := U_neg _ (dir6_lt d)
    refine Or.inr (stepIn_of (E a b c) r0 r2 hv hw ⟨d', h', ?_⟩)
    rw [e, n']; refine Prod.ext ?_ ?_ <;> simp

section
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {I : Inv} {ℓ : Gen.Line}

/-- **the states of the model that fit**: `K'`, the memory and the chain are cut -/
def zcut (s : State c K Kf (lawI c K Kf Λ x W I)) : Set cutModel.St := {u | LineIn u x ∧ (¬ s.start → ArmIn u s.mark.past.p s.mark.past.e ∧ (s.ph ≤ 6 → ∀ q ∈ s.B.chainCut, q ∈ u))}

theorem zcut_mono {s : State c K Kf (lawI c K Kf Λ x W I)} {u v : Set Win.Step} (h : u ⊆ v) (hu : u ∈ zcut s) : v ∈ zcut s :=
  ⟨fun j => (hu.1 j).mono h, fun ns => ⟨fun i hi => ((hu.2 ns).1 i hi).mono h, fun p q hq => h ((hu.2 ns).2 p q hq)⟩⟩

theorem zcut_univ (s : State c K Kf (lawI c K Kf Λ x W I)) : (Set.univ : Set Win.Step) ∈ zcut s :=
  ⟨fun _ _ _ _ _ _ => trivial, fun _ => ⟨fun _ _ _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩⟩

/-- **phase 7: a circuit of cut steps round `e_0`** -/
theorem zcut_closed (s : State c K Kf (lawI c K Kf Λ x W I)) (p7 : s.ph = 7) (ns : ¬ s.start) : ∀ u ∈ zcut s, ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), Surrounds (StepIn u) ∅ (3 * c.n) M q := fun u hu => by
  obtain ⟨M, q, H⟩ := s.legal.2.2.2 p7
  exact ⟨M, q, closed_cut hu.1 (hu.2 ns).1 H⟩

/-- **at the start only `K'` is cut** -/
theorem zcut_start (s : State c K Kf (lawI c K Kf Λ x W I)) (st : s.start) : lineSteps x ∈ zcut s := ⟨fun j d hd e q hq => ⟨j, d, hd, e, hq⟩, fun ns => absurd st ns⟩

theorem chain_done {B : Board} {len m : ℕ} {h : B.o + m < B.n} (D : B.Done len m) {u v : Set Win.Step} (hu : ∀ s ∈ B.chainCut, s ∈ u) (uv : u ⊆ v) (hv : ∀ i < len, Win.stp (B.stepAt i).1 (B.stepAt i).2 ∈ v) : ∀ s ∈ (B.go m h).chainCut, s ∈ v := fun s hs => by
  have F : FitsIn ∅ ∅ B ⟨∅, B.chainCut⟩ := ⟨fun s k => k, fun _ _ _ o => o.elim, fun o => o.elim, fun _ _ _ o => o.elim, fun _ _ _ o => o.elim⟩
  rcases (Cell.mem_cuts _ _).1 ((F.done (h := h) D).chain s hs) with k | ⟨y, hy, rfl⟩
  · exact uv (hu s k)
  · obtain ⟨i, i1, rfl⟩ := List.mem_map.1 hy
    exact hv i (List.mem_range.1 i1)

/-- the new chain is a part of the old one with its corners -/
def QChain (B : Board) (_ : List ℕ) (_ _ : ℕ) (t : Board) (_ : List ℕ) : Prop := ∀ s ∈ t.chainCut, s ∈ B.chainCut

/-- **field `runs`** -/
theorem runs_cut (Fl : ℓ.Full) : RunsU c K Kf (lawI c K Kf Λ x W I) cutModel zcut ℓ (TrT ℓ QChain) := by
  intro s l T N _ ns _ t ht _ u hu
  obtain ⟨-, q1, -⟩ := probs_sumG Fl.toGood (unitK ⟨true, l, 0⟩ N)
  have len6 : (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length ≤ 6 := by rcases losses_len ℓ (unitK ⟨true, l, 0⟩ N) with e | e <;> omega
  obtain ⟨ls, v, r, r1, r2, r3⟩ := cut_run ((List.range (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length).map fun i => Win.stp (s.B.stepAt i).1 (s.B.stepAt i).2) ((Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000)) u (by simp) fun g hg => by
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hg
    have e : (f : ℝ) ≤ 10000 := by exact_mod_cast le_of_full _ q1 f hf
    exact ⟨by positivity, by rw [div_le_one (by norm_num)]; exact e⟩
  have len : ls.length = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length := (Ensemble.Run.length _ _ _ _ _ r).1.trans (by simp)
  refine ⟨_, ls, v, r, fun i hi => zcut_mono (r1 _ (List.getElem_mem hi)) ?_, ?_⟩
  · obtain ⟨⟨e, k, -⟩, M, -, -⟩ := ht i (Or.inl (by omega))
    obtain ⟨-, l', -, q⟩ := k fun e => by rw [e] at hi; exact absurd hi (by rw [len]; simpa using len6)
    exact ⟨hu.1, fun _ => ⟨by rw [e]; exact (hu.2 ns).1, fun _ y hy => (hu.2 ns).2 (by have := M.low; omega) y (q y hy)⟩⟩
  · obtain ⟨⟨e, -, -⟩, M, -, k⟩ := ht 6 (Or.inr rfl)
    obtain ⟨k, h, D, b⟩ := k rfl
    refine ⟨fun j => (hu.1 j).mono r2, fun _ => ⟨by rw [e]; exact fun i hi => ((hu.2 ns).1 i hi).mono r2, fun _ => ?_⟩⟩
    rw [b]
    exact chain_done D ((hu.2 ns).2 (by have := M.low; omega)) r2 fun i hi => r3 _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

theorem chain_same {B t : Board} (ha : t.a = B.a) (ho : t.o = B.o) (hp : ∀ i, t.Γ.p i = B.Γ.p i) : ∀ s ∈ t.chainCut, s ∈ B.chainCut := by
  have o1 := t.o_lt
  have o2 := B.o_lt
  have dir : ∀ k, k ≤ t.o → dir6 (t.Γ.D k) = dir6 (B.Γ.D k) := fun k hk => by
    have e := t.Γ.step k (by omega)
    rw [hp, hp, B.Γ.step k (by omega), u_dir6, u_dir6] at e
    exact (U_inj _ (dir6_lt _) _ (dir6_lt _) (add_left_cancel e)).symm
  rintro s ⟨k, k1, k2, e⟩
  refine ⟨k, by omega, by omega, ?_⟩
  rw [hp, hp, dir k (by omega)] at e
  refine e.imp id fun ⟨n, q⟩ => ⟨fun z => n ?_, q⟩
  have a := dir k (by omega)
  have b := dir (k + 1) (by omega)
  rw [z, ← a] at b
  have T := t.Γ.turn k (by omega)
  unfold dir6 at b
  omega

theorem keep_true (h : ∀ ph A B L, I ph A B L) {g} {Q} : Keep c K Kf Λ x W I g Q := ⟨fun _ _ _ _ _ _ _ _ _ => h _ _ _ _, fun _ _ _ _ _ _ _ _ _ => h _ _ _ _, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h _ _ _ _, fun _ _ _ _ _ _ _ _ _ => h _ _ _ _, fun _ _ _ _ _ _ _ _ _ => h _ _ _ _⟩

/-- **fields `last`, `fail`, `begin_`**: every next state -/
theorem zok_cut (hps : c.ps = (1 / 2 : ℝ) ^ (3 * c.lam)) {h : ℝ} {up : ℕ} {pick} : ZokE c K Kf Λ x W I id cutModel zcut h up pick where
  last s t ns _ M e1 e5 _ _ u hu := ⟨hu.1, fun _ => by
    exact ⟨by rw [e1]; exact (hu.2 ns).1, fun _ y hy => (hu.2 ns).2 (by have := M.low; omega) y (chain_same M.a M.o e5 y hy)⟩⟩
  fail s t _ st _ _ _ u hu := ⟨hu.1, fun ns => absurd st ns⟩
  begin_ s t t' _ _ _ F ao D0 e0 _ st' _ _ _ u hu := by
    obtain ⟨ls, v, r, r1, r2, r3⟩ := cut_run ((List.range (3 * c.lam)).map fun i => Win.stp (Win.org (t.B.Γ.p (t.B.a + i / 3)) 0 (i % 3)) 0) (List.replicate (3 * c.lam) (1 / 2)) u (by simp) fun g hg => by
      rw [List.eq_of_mem_replicate hg]; norm_num
    refine ⟨_, _, ls, v, r, ?_, fun l hl => ⟨fun j => (hu.1 j).mono (r1 l hl), fun ns => absurd st' ns⟩, fun j => (hu.1 j).mono r2, fun _ => ⟨fun i hi => by rw [e0] at hi; exact absurd hi (Nat.not_lt_zero _), fun _ y => ?_⟩⟩
    · rw [List.map_replicate, List.prod_replicate, hps]; norm_num
    · rintro ⟨k, k1, k2, e⟩
      rw [D0, D0] at e
      rcases e with e | ⟨e, -⟩
      · rw [show dir6 0 = 0 from rfl] at e
        have key : ∀ a, a < 3 → y = Win.stp (Win.org (t.B.Γ.p k) 0 a) 0 → y ∈ v := fun a a3 q => by
          refine r3 _ (List.mem_map.2 ⟨3 * (k - t.B.a) + a, List.mem_range.2 (by omega), ?_⟩)
          rw [show (3 * (k - t.B.a) + a) / 3 = k - t.B.a by omega, show (3 * (k - t.B.a) + a) % 3 = a by omega, show t.B.a + (k - t.B.a) = k by omega, q]
        simp only [Win.fine, List.mem_cons, List.not_mem_nil, or_false] at e
        rcases e with e | e | e
        exacts [key 0 (by norm_num) e, key 1 (by norm_num) e, key 2 (by norm_num) e]
      · exact absurd rfl e

/-- **field `close`**: the six neighbours of `e_0`; every try succeeds -/
theorem close_cut (hn : 1 ≤ c.n) (J0 : 0 ≤ c.J) (pc1 : c.pc ≤ 1) : CloseR c K Kf (lawI c K Kf Λ x W I) cutModel zcut := by
  intro C s p6 ns _ _ _ _
  let t : State c K Kf (lawI c K Kf Λ x W I) := s.closedI p6 hexP 6 ∅ ⟨3 * 6, fineP hexP, hex_surrounds x hn⟩
  refine ⟨Coins.to t, Or.inr ⟨fun i => ⟨?_, Or.inl rfl⟩, ?_⟩, fun _ _ h => h, fun d hd u _ => cut_osc u (Finset.sum_nonneg fun i _ => ?_)⟩
  · change s.V - s.V ≤ c.J
    rw [sub_self]; exact J0
  · refine pc1.trans (le_of_eq ?_)
    unfold Coins.chance
    exact ((Coins.to t).p_sum s).symm.trans (Finset.sum_congr rfl fun i _ => (if_pos (show (fun t' : State c K Kf (lawI c K Kf Λ x W I) => t'.ph = 7) ((ruleOf (Coins.to t)).next s i) from rfl)).symm)
  · rcases ((Coins.to t).p_nonneg s i).eq_or_lt with e | e
    · rw [← e, zero_mul]
    · exact mul_nonneg e.le ((abs_nonneg _).trans (hd i e _ (zcut_univ _) 1 rfl 1 rfl))

/-- **the one statement about the raise that is used**: there is a next state whose chain is a part of the old one with its corners, and whose memory is the old memory with a piece of the old chain -/
def TurnCut (c : Params) (K Kf : ℝ) (Λ : Law) (x : ℕ → ℤ) (W : ℤ) (I : Inv) : Prop := ∀ s : State c K Kf (lawI c K Kf Λ x W I), s.ph ≤ 4 → ¬ s.start → ¬ (ruleOf (Coins.still _)).failed c s → s.turn → (ruleOf (Coins.still _)).safe c s → Round s → (ruleOf (Coins.still _)).Sector c s → Due s →
  ∃ t : State c K Kf (lawI c K Kf Λ x W I), TurnMove s t ∧ (∀ q ∈ t.B.chainCut, q ∈ s.B.chainCut) ∧ ∀ i, i < t.mark.past.e → (i < s.mark.past.e ∧ t.mark.past.p i = s.mark.past.p i ∧ t.mark.past.p (i + 1) = s.mark.past.p (i + 1)) ∨
    ∃ k, s.B.a ≤ k ∧ k < s.B.o ∧ t.mark.past.p i = s.B.Γ.p k ∧ t.mark.past.p (i + 1) = s.B.Γ.p (k + 1)

theorem turn_cut (T : TurnCut c K Kf Λ x W I) : TurnR c K Kf (lawI c K Kf Λ x W I) cutModel zcut := fun C s a1 a2 a3 a4 a5 a6 a7 a8 => by
  obtain ⟨t, M, h1, h2⟩ := T s a1 a2 a3 a4 a5 a6 a7 a8
  have key : zcut s ⊆ zcut t := fun u hu => by
    obtain ⟨b1, b2⟩ := hu.2 a2
    have b2 := b2 (by omega)
    refine ⟨hu.1, fun _ => ⟨fun i hi => ?_, fun _ q hq => b2 q (h1 q hq)⟩⟩
    rcases h2 i hi with ⟨i1, e, e'⟩ | ⟨k, k1, k2, e, e'⟩
    · rw [e, e']; exact b1 i i1
    · rw [e, e']; exact edge_chain b2 k1 k2
  exact ⟨Coins.to t, fun _ => ⟨M, key⟩⟩

/-- **Why the clause `Zok.turn` of `LeftT` does not do.**  It speaks of every next state.  If the fitting states have the memory cut (`hz`), then a state that fits before a raise has EVERY memory `A'` cut that the law allows after it -/
theorem turn_blind {m : Ensemble} {z : State c K Kf (lawI c K Kf Λ x W I) → Set m.St} (Cut : m.St → (ℕ → ℤ × ℤ) → ℕ → Prop) (hz : ∀ t, t.ph ≤ 6 → ¬ t.start → ∀ u ∈ z t, Cut u t.mark.past.p t.mark.past.e) (hI : ∀ ph A B L, I ph A B L)
    (Zt : ∀ s t : State c K Kf (lawI c K Kf Λ x W I), s.ph ≤ 4 → s.turn → Round s → TurnMove s t → (∀ i, i ≤ s.mark.past.e → t.mark.past.p i = s.mark.past.p i) → t.mark.lost = id s.mark.lost → z s ⊆ z t)
    {s t : State c K Kf (lawI c K Kf Λ x W I)} (p4 : s.ph ≤ 4) (R : Round s) (M : TurnMove s t) (L : t.mark.lost = s.mark.lost) {A' : Past} (F : A'.Fits x c.n t.B t.tag) (ext : ∀ i, i ≤ s.mark.past.e → A'.p i = s.mark.past.p i) : ∀ u ∈ z s, Cut u A'.p A'.e := by
  intro u hu
  have tp : t.ph ≠ 7 := by have := M.ph; omega
  obtain ⟨⟨l1, l2, l3, l4, l5, l6, -⟩, b, -, -⟩ := t.legal
  let t' : State c K Kf (lawI c K Kf Λ x W I) := State.over t t.late t.turn id t.turn_late ⟨t.mark.low, A', t.mark.lost⟩
    ⟨⟨l1, l2, fun p q => ⟨F, (l3 p q).2⟩, l4, l5, l6, fun h => absurd h tp⟩, b, fun _ _ => hI _ _ _ _, fun h => absurd h tp⟩
  have M' : TurnMove s t' := ⟨M.turn, M.low, M.ph, M.start, M.chain, M.far, M.cost, M.late⟩
  exact hz t' (by have := M.ph; change t.ph ≤ 6; omega) M.start u (Zt s t' p4 M.turn R M' ext L hu)
end

theorem chain_of_back {B t : Board} {l l' : List ℕ} {N i : ℕ} (F : B.Fine) (i6 : i < 6) (q : QBack B l N i t l') : ∀ s ∈ t.chainCut, s ∈ B.chainCut := by
  obtain ⟨⟨⟨r', T', σ, y, C, Dead, hD, n⟩, -⟩, bk⟩ := q
  exact n.chain (n.front F i6 C hD bk y n.renew)

/-- `LegalisesG` for the chain -/
theorem legalises_chain (Fl : ℓ.Full) (Mo : Cost.Mono ℓ.w) : LegalisesG ℓ QChain := by
  obtain ⟨J, H⟩ := legalisesG_back Fl Mo
  refine ⟨J, fun B l r T N i x F room h i6 ch p => ?_⟩
  obtain ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, q⟩ := H B l r T N i x F room h i6 ch p
  exact ⟨t, w, g, Ft, l₁, T₁, N₁, a1, a2, a3, a4, a5, a6, chain_of_back F i6 q⟩

/-- **THE MODEL OF THE ASSUMPTIONS**: all of `LeftE` at once, with chain, memory and circuit really cut -/
theorem leftE_cut (Fl : ℓ.Full) (U : ℓ.Upper) (Ab : ℓ.Above) (Mo : Cost.Mono ℓ.w) (e6 : ℓ.eta ≤ 1000000) {P : Type*} (dep : P → ℝ)
    (T : ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ ps pc n : ℝ) (lam : ℕ), 0 ≤ J → 7 ≤ lam → farL lam ≤ n → TurnCut (cstL ℓ J J₀ δ c₂ lam ps pc n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) n) (fun j => ((j : ℤ) + 1) / 2) (1 + 6) fun _ _ _ _ => True) : LeftE ℓ dep (fun _ => {1}) 1 := by
  have P' := fareG Fl U Ab
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have e6' : (ℓ.eta : ℝ) ≤ 1000000 := by exact_mod_cast e6
  refine ⟨QChain, legalises_chain Fl Mo, 1, 0, fun J J₀ δ c₂ hJ _ _ => ⟨7, fun lam hl => ⟨(1 / 2) ^ (3 * lam), 1, farL lam, by positivity, pow_lt_one₀ (by norm_num) (by norm_num) (by omega), by norm_num, le_rfl, fun p hp => ?_⟩⟩⟩
  have wl : (1 : ℤ) + 6 ≤ lam := by omega
  have Rm : Room (cstL ℓ J J₀ δ c₂ lam ((1 / 2) ^ (3 * lam)) 1 (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) := room_cst e1 hJ hp
  obtain ⟨r1, r2, r3, r4⟩ := relations e1 lam
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := consts e1 e6' hp (by norm_num : (0 : ℤ) ≤ 1) wl
  obtain ⟨pick, pk⟩ := exists_pick (c := cstL ℓ J J₀ δ c₂ lam ((1 / 2) ^ (3 * lam)) 1 (dep p)) (f := costG ℓ) (W := 1 + 6) (I := fun _ _ _ _ => True) Rm kline_half a4 a8
  obtain ⟨s, s1, s2, s3, s4, -⟩ := start_I (ℓ := ℓ) (J := J) (K₃ := J₀) (δ := δ) (c₂ := c₂) (ps := (1 / 2) ^ (3 * lam)) (pc := 1) (I := fun _ _ _ _ => True) e1 e6' hp kline_half wl
  have n1 : 1 ≤ dep p := by rw [le_div_iff₀ (by norm_num)] at a1; linarith
  have Kp : Keep (cstL ℓ J J₀ δ c₂ lam ((1 / 2) ^ (3 * lam)) 1 (dep p)) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawF (costG ℓ) (dep p)) (fun j => ((j : ℤ) + 1) / 2) (1 + 6) (fun _ _ _ _ => True) id QChain := keep_true fun _ _ _ _ => trivial
  have Z := zok_cut (c := cstL ℓ J J₀ δ c₂ lam ((1 / 2) ^ (3 * lam)) 1 (dep p)) (K := 14 * (ℓ.eta : ℝ)) (Kf := wideL lam) (Λ := lawF (costG ℓ) (dep p)) (x := fun j => ((j : ℤ) + 1) / 2) (W := 1 + 6) (I := fun _ _ _ _ => True) rfl (h := 1) (up := 0) (pick := pick)
  refine ⟨_, fun _ _ _ _ => True, cutModel, zcut, ⟨fun _ _ _ _ _ _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => trivial⟩, runs_cut Fl, turn_cut (T J J₀ δ c₂ _ _ _ lam hJ hl hp), last_E Rm P' rfl le_rfl kline_half le_rfl a5 a6 a7 Kp Z,
    begin_E P' Rm rfl le_rfl le_rfl (show 3 ≤ lam by omega) (by change (lam : ℝ) ≤ lam + 14; linarith) (r3.trans hp) (by change (0 : ℝ) < (1 / 2) ^ (3 * lam); positivity) (by change (1 / 2 : ℝ) ^ (3 * lam) < 1; exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)) kline_half a4 Kp (by change ((0 : ℕ) : ℝ) ≤ lam + 14 * ℓ.eta + 16; push_cast; positivity) Z,
    fail_E kline_half a4 pk Z, close_cut n1 hJ le_rfl, fun _ u _ => cut_osc u zero_le_one, fun _ _ u _ => cut_osc u le_rfl, s, s1, s2, s3, s4, lineSteps _, zcut_start s s1, subset_rfl⟩

end KagomeFront

#print axioms KagomeFront.zcut_closed
#print axioms KagomeFront.turn_blind
#print axioms KagomeFront.leftE_cut
