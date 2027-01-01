/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CoreStates
import KagomeFront.SeesArmEnd

/-! # The closing at `K'` for the states that hold the core

**`Crosses`**: the plan reaches `K'`, below `e_0`, comes from the left, and the target line lies at least eight rows below this place.  **`SeesEndW`**: `SeesEnd` in the one wording: `UnitW`, `fitW`, the region `regP`, and the premise `Crosses`.
 both statements have the premise that the front is within n/2 of `e_0` (`safe`; at hand in `closeR_core`): the law allows a front at distance n, and there a window leaves the region.
`closeR_core`, `close_C`: the proofs of `closeR_fitK` (SeesArmEnd) and `close_F` (CloseF), word for word, for the states that hold the core; new is only `run_core`.  `seesEndW_of_end`: `SeesEnd` as it was proved so far (`seesEnd_band`) gives `SeesEndW`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Win Pic Cost

/-- **the plan `p o, .., p n` of phase 6 reaches `K'` first at `kn x b`** (I17: below `e_0`; I18: at least eight rows above the target line; before that it runs on the left of `K'`) -/
def Crosses (x : ℕ → ℤ) (p : ℕ → ℤ × ℤ) (o n b : ℕ) : Prop := 1 ≤ b ∧ (p n).2 + 8 ≤ -(b : ℤ) ∧ ∃ k, o < k ∧ k ≤ n ∧ p k = kn x b ∧ ∀ i, o ≤ i → i < k → LeftK x (p i)

/-- the definition is met: a straight piece in row -4, then down beyond `K'` -/
theorem crosses_ex : KLine (fun j => (j : ℤ) / 2) 1 ∧ Crosses (fun j => (j : ℤ) / 2) (fun i => if i ≤ 5 then ((i : ℤ) - 3, -4) else ((i : ℤ) - 3, 1 - i)) 0 13 4 := by
  refine ⟨⟨by norm_num, fun j => by push_cast; omega, fun j => by omega⟩, by norm_num, by norm_num, 5, by norm_num, by norm_num, by norm_num [kn], fun i _ h j e => ?_⟩
  have h' : i ≤ 5 := by omega
  dsimp only at e ⊢
  rw [if_pos h'] at e ⊢
  dsimp only at e ⊢; omega

/-- `SeesEnd` for the states that hold the core -/
def SeesEndK (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (Ω : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (f₁ : ℝ) : Prop :=
  ∀ (s : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (l : List ℕ) (T N : ℕ) (Rs : Fin 7 → s.B.Result), s.ph = 6 → ¬ s.start → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → (∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 → s.B.Sound l T N →
    (∃ (j : ℕ) (h : s.B.o + j < s.B.n), (Rs 6).t = s.B.go j h ∧ s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length j) → (∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q s.B l N i (Rs i).t (Rs i).l) →
    ∃ fs : List ℝ, (∀ i : Fin 7, (i : ℕ) < fs.length → Hold6 s (Rs i).t (s.mark.lost ∪ {lostPt s.B i})) ∧
      ((fs = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000) ∧ Hold6 s (Rs 6).t s.mark.lost ∧ UnitSix (Ω s) K₀ m (fitKC Ω K₀ m s) s.mark.past s.B fs fun i => (Rs i).t) ∨
        UnitSix (Ω s) K₀ m (fitKC Ω K₀ m s) s.mark.past s.B fs (fun i => (Rs i).t) ∧
          ((fs = List.replicate 3 f₁ ∧ ∃ b : ℕ, s.B.Γ.p (s.B.o + 1) = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo s.B.o le_rfl s.B.o_lt) (s.B.Γ.p (s.B.o + 1))) (s.mark.past.len (s.B.upTo s.B.o le_rfl s.B.o_lt)) s.mark.lost) ∨
            (fs = List.replicate 6 f₁ ∧ ∃ (h : s.B.o + 1 < s.B.n) (b : ℕ), s.B.Γ.fin s.B.o = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h) (s.B.Γ.fin s.B.o)) (s.mark.past.len (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h)) s.mark.lost)))

/-- **THE statement that is left for phase 6**: a unit against the fitting states, or a closing at `K'` -/
def SeesEndW (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (R : ℤ) (K₀ : Set Win.Step) (f₁ : ℝ) : Prop :=
  ∀ (s : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (l : List ℕ) (T N : ℕ) (Rs : Fin 7 → s.B.Result), s.ph = 6 → ¬ s.start → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → (∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 → (∃ b, Crosses x s.B.Γ.p s.B.o s.B.n b) → s.B.Sound l T N →
    (∃ (j : ℕ) (h : s.B.o + j < s.B.n), (Rs 6).t = s.B.go j h ∧ s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length j) → (∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q s.B l N i (Rs i).t (Rs i).l) →
    ∃ fs : List ℝ, (∀ i : Fin 7, (i : ℕ) < fs.length → Hold6 s (Rs i).t (s.mark.lost ∪ {lostPt s.B i})) ∧
      ((fs = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000) ∧ Hold6 s (Rs 6).t s.mark.lost ∧ UnitW (regP R x s) K₀ f₁ (fitW R K₀ s) s.mark.past s.B fs fun i => (Rs i).t) ∨
        UnitW (regP R x s) K₀ f₁ (fitW R K₀ s) s.mark.past s.B fs (fun i => (Rs i).t) ∧
          ((fs = List.replicate 3 f₁ ∧ ∃ b : ℕ, s.B.Γ.p (s.B.o + 1) = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo s.B.o le_rfl s.B.o_lt) (s.B.Γ.p (s.B.o + 1))) (s.mark.past.len (s.B.upTo s.B.o le_rfl s.B.o_lt)) s.mark.lost) ∨
            (fs = List.replicate 6 f₁ ∧ ∃ (h : s.B.o + 1 < s.B.n) (b : ℕ), s.B.Γ.fin s.B.o = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h) (s.B.Γ.fin s.B.o)) (s.mark.past.len (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h)) s.mark.lost)))

section
variable {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} {c : Params} {K Kf : ℝ} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {R : ℤ} {K₀ : Set Win.Step} {m : Model} {f₁ : ℝ}

theorem seesEndK_of_W (g : LegK K₀) (M : Cored K₀ f₁ m)
    (reach : ∀ s : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), s.ph = 6 → ¬ s.start → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 → ∃ b, Crosses x s.B.Γ.p s.B.o s.B.n b)
    (H : SeesEndW ℓ Q c K Kf x W I R K₀ f₁) : SeesEndK ℓ Q c K Kf x W I (regP R x) K₀ m f₁ := by
  intro s l T N Rs p6 ns rd lo fr hX S go hqq
  obtain ⟨fs, h1, h2⟩ := H s l T N Rs p6 ns rd lo fr hX (reach s p6 ns rd lo hX) S go hqq
  have e : fitW R K₀ s = fitKC (regP R x) K₀ m s := fitW_late g M.e0 (by omega)
  rw [← e]
  exact ⟨fs, h1, h2.imp (fun ⟨a, b, d⟩ => ⟨a, b, d.toSix M⟩) fun ⟨a, b⟩ => ⟨a.toSix M, b⟩⟩

/-- **nothing that was proved for `SeesEnd` is lost** -/
theorem seesEndW_of_end (g : LegK K₀) (M : Cored K₀ f₁ m) (H : SeesEnd ℓ Q c K Kf x W I (regP R x) K₀ m f₁) : SeesEndW ℓ Q c K Kf x W I R K₀ f₁ := by
  intro s l T N Rs p6 ns rd lo _ hX _ S go hqq
  obtain ⟨fs, h1, h2⟩ := H s l T N Rs p6 ns rd lo hX S go hqq
  have e : fitW R K₀ s ⊆ fitK (regP R x) K₀ m s := by rw [fitW_late g M.e0 (by omega)]; exact fun _ h => h.1
  exact ⟨fs, h1, h2.imp (fun ⟨a, b, d⟩ => ⟨a, b, UnitW.of M d e⟩) fun ⟨a, b⟩ => ⟨UnitW.of M a e, b⟩⟩
end

theorem closeR_core {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q)
    (hT : ∀ k, (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)) :
    ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (w W : ℤ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 → 73 * 1048576 ≤ c.n →
      (c.J + K) / c.η + 40 ≤ c.n / 2097152 → 0 < c.pc → c.pc ≤ c.p₀ → KLine x w → ∀ (I : Inv) (m : Model) (K₀ : Set Win.Step) (Ω : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) → Set (ℤ × ℤ)) (N' : ℕ) (f₁ : ℝ), 0 < f₁ → f₁ < 1 → c.pc ≤ (1 - f₁) ^ 6 →
      m.e₀ = ((0, 0), 1) → kSteps x N' ⊆ K₀ → c.n ≤ N' → (∀ s t, s.ph = 6 → UnitMove s t → Ω t ⊆ Ω s) → (∀ t, t.ph = 7 → Ω t = ∅) → WholeK K₀ → Cored K₀ f₁ m → SeesEndK ℓ Q c K Kf x W I Ω K₀ m f₁ → CloseR c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) m.ens (fitKC Ω K₀ m) := by
  classical
  obtain ⟨J₀, J₁, U⟩ := fall6 Fl Nu P hb hL
  refine ⟨J₀, J₁, fun c K Kf x w W Rm hη hK hJ₀ hJ₁ hp hq hn hc c0 c1 k I m K₀ Ω N' f₁ f0 f1 hpc e0 kK hN small sev hW Mc hS C s p6 ns sf R lo hX => ?_⟩
  have sf0 : (ruleOf (Coins.still _)).safe c s.toL := (sameL s).safe sf
  have R0 : Round s.toL := (sameL s).round R
  obtain ⟨l, T, N, p, Rs, S, p0, p1, p2, b1, b2, p6', go, hco, hqq⟩ := U c K Kf x W Rm hη hK hJ₀ hJ₁ hp hq hn (Coins.still _) s.toL p6 ns sf0 R0 lo
  obtain ⟨fs, H, h⟩ := hS s l T N Rs p6 ns R lo sf.2.1 hX S go hqq
  have front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2 := sf.2.1
  have deep : (s.B.Γ.p s.B.o).2 ≤ -73 := by
    have q : (73 : ℝ) ≤ av 5 (s.B.Γ.p s.B.o) := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) lo
    unfold av at q
    have q : (73 : ℤ) ≤ advance 5 (s.B.Γ.p s.B.o) := by exact_mod_cast q
    rw [adv_five] at q; omega
  have J0 := Rm.J
  have sm : ∀ t, UnitMove s t ∨ t.ph = 7 → Ω t ⊆ Ω s := fun t h => h.elim (small s t p6) fun h => by rw [sev t h]; exact Set.empty_subset _
  have hZ : ∀ u ∈ fitKC Ω K₀ m s, GoodZ (Ω s) K₀ m.e₀ c.n s.mark.past s.B s.mark.lost u := fun u hu => K_good ns hu.1
  have fin : ∀ (p' : Fin 7 → ℝ) (B₆ : Board) (Ω₆ : Set (ℤ × ℤ)) (_ : ∀ u ∈ fitKC Ω K₀ m s, FitsInZ Ω₆ K₀ B₆ (u.cuts (s.B.steps fs.length))) (_ : ∀ i, 0 ≤ p' i) (_ : ∑ i, p' i = 1) (_ : c.pc ≤ p' 6) (_ : ∀ i : Fin 7, p' i ≠ 0 → (i : ℕ) < fs.length ∨ i = 6) (_ : UnitSix (Ω s) K₀ m (fitKC Ω K₀ m s) s.mark.past s.B fs (fun i => (Rs i).t))
      (t₆ : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (_ : (UnitMove s t₆ ∧ t₆.V = ((Rs 6).fare (costG ℓ) : ℝ)) ∨ (t₆.ph = 7 ∧ ¬ t₆.start ∧ t₆.V = s.V))
      (_ : ∀ u ∈ fitKC Ω K₀ m s, GoodZ Ω₆ K₀ m.e₀ c.n s.mark.past B₆ s.mark.lost (u.cuts (s.B.steps fs.length)) → u.cuts (s.B.steps fs.length) ∈ fitK Ω K₀ m t₆)
      (_ : ((∀ i, p' i = 0 ∨ c.p₀ ≤ p' i) ∧ c.pc ≤ c.p₀ ∧ ∑ i, p' i * (((Rs i).fare (costG ℓ) : ℝ) - s.V) ≤ -c.q) ∨ t₆.ph = 7),
      ∃ D : Coins (State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (Fin 7), (∀ i, D.p s i = p' i) ∧
        (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨ ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧
        (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ ∀ u ∈ fitKC Ω K₀ m s, ∃ ws ls v, m.ens.Run u ws fs ls v ∧ ls.length = fs.length ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), p' i ≠ 0 → ls[(i : ℕ)] ∈ fitKC Ω K₀ m (D.next s i)) ∧ v ∈ fitKC Ω K₀ m (D.next s 6) := by
    intro p' B₆ Ω₆ win hp0 hp1 h6 zero US t₆ a6 f6 HH
    have six := US.six
    have key : ∀ i : Fin 7, ∃ t : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I), (p' i ≠ 0 → (UnitMove s t ∧ t.V = ((Rs i).fare (costG ℓ) : ℝ)) ∨ (t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V)) ∧
        ((i : ℕ) < fs.length → ∀ u, GoodZ (Ω s) K₀ m.e₀ c.n s.mark.past (Rs i).t (s.mark.lost ∪ {lostPt s.B i}) u → u ∈ fitK Ω K₀ m t) ∧ (i = 6 → t = t₆) := fun i => by
      by_cases e : i = 6
      · subst e; exact ⟨t₆, fun _ => a6, fun h => absurd h (by change ¬ (6 < fs.length); omega), fun _ => rfl⟩
      · by_cases hi : (i : ℕ) < fs.length
        · obtain ⟨t, a, b⟩ := nextZ (m := m) (K₀ := K₀) (Ω := Ω) Rm P hη hK k hn s p6 ns R0 front deep lo hX hc (Rs i) (b1 i) _ (H i hi) e0 kK hN sm
          exact ⟨t, fun _ => a, fun _ => b, fun h => absurd h e⟩
        · exact ⟨s, fun h => absurd (zero i h) (by tauto), fun h => absurd h hi, fun h => absurd h e⟩
    choose st s1 s2 s3 using key
    obtain ⟨D, d1, d2, d3, d4⟩ := coins_close s hp0 hp1 st (fun i => ((Rs i).fare (costG ℓ) : ℝ)) b1 J0 c0 h6 s1 (by rw [s3 6 rfl]; exact HH)
    refine ⟨D, d1, d2, d3, fun u hu => ?_⟩
    obtain ⟨ws, ls, r, r1, r2⟩ := six_runZ hW hZ US win u hu
    have len : ls.length = fs.length := by simpa using (Ensemble.Run.length _ _ _ _ _ r).1
    have n6 : p' 6 ≠ 0 := (c0.trans_le h6).ne'
    have rc := run_core Mc _ _ _ _ _ r hu.2
    exact ⟨ws, ls, _, r, len, fun i hi pi => ⟨by rw [d4 i pi]; exact s2 i (by omega) _ (r1 i hi), rc.1 _ (List.getElem_mem _)⟩, ⟨by rw [d4 6 n6, s3 6 rfl]; exact f6 u hu r2, rc.2⟩⟩
  obtain ⟨j, jn, R6, dn⟩ := go
  rcases h with ⟨hf, H6, US⟩ | ⟨US, tch⟩
  · obtain ⟨t₆, a6, f6⟩ := nextZ (m := m) (K₀ := K₀) (Ω := Ω) Rm P hη hK k hn s p6 ns R0 front deep lo hX hc (Rs 6) (b1 6) _ H6 e0 kK hN sm
    have fl : fs.length = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length := by rw [hf, List.length_map]
    obtain ⟨D, d1, d2, d3, run⟩ := fin p (Rs 6).t (Ω s) (fun u hu => by rw [R6, fl]; exact hu.1.1.done dn) p0 p1 (c1.trans p6') (fun i h => by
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
        ∀ u ∈ fitKC Ω K₀ m s, GoodZ ∅ K₀ m.e₀ c.n s.mark.past s.B s.mark.lost (u.cuts (s.B.steps fs.length)) → u.cuts (s.B.steps fs.length) ∈ fitK Ω K₀ m t₆ := by
      rcases tch with ⟨hf, b, vb, out⟩ | ⟨hf, hn1, b, vb, out⟩
      · obtain ⟨t, a, b'⟩ := touchZ (m := m) (K₀ := K₀) Rm k (by linarith) s p6 ns R0 front deep e0 kK hN (Ω₆ := ∅) (fun t h => (sev t h).subset) le_rfl (by omega) s.B.o_lt (s.B.Γ.nb s.B.o_lt) vb s.B rfl out
        exact ⟨3, by norm_num, hf, t, a, fun u hu g => b' _ g (fun i i1 i2 => mono _ _ _ _ (edge_chain hu.1.1.chain i1 i2)) ((edge_tried u s.B).1 (by rw [hf]; simp))⟩
      · obtain ⟨t, a, b'⟩ := touchZ (m := m) (K₀ := K₀) Rm k (by linarith) s p6 ns R0 front deep e0 kK hN (Ω₆ := ∅) (fun t h => (sev t h).subset) (Nat.le_succ _) (by omega) hn1 ⟨_, rfl⟩ vb s.B rfl out
        refine ⟨6, le_rfl, hf, t, a, fun u hu g => b' _ g (fun i i1 i2 => ?_) ((edge_tried u s.B).2 (by rw [hf]; simp))⟩
        rcases Nat.lt_or_ge i s.B.o with q | q
        · exact mono _ _ _ _ (edge_chain hu.1.1.chain i1 q)
        · obtain rfl : i = s.B.o := by omega
          exact (edge_tried u s.B).1 (by rw [hf]; simp)
    have fl : fs.length = n := by rw [hf, List.length_replicate]
    obtain ⟨D, d1, d2, d3, run⟩ := fin (fun i : Fin 7 => earCoin f₁ n i) s.B ∅ (fun u hu => ⟨fun q hq => (Cell.mem_cuts _ _).2 (Or.inl (hu.1.1.chain q hq)), fun _ _ _ h => h.elim, fun h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩) (fun i => earCoin_nonneg f0.le f1.le n i) (earCoin_sum f₁ n6) ((hpc.trans (pow_le_pow_of_le_one (by linarith) (by linarith) n6)).trans_eq (if_pos rfl).symm) (fun i h => by
      by_contra q
      rw [not_or] at q
      refine h ?_
      change earCoin f₁ n i = 0
      rw [earCoin, if_neg (show ¬ (i : ℕ) = 6 from fun e => q.2 (Fin.ext e)), if_neg (by omega)]) US t₆ (Or.inr a6) f6 (Or.inr a6.1)
    refine ⟨D, d2, d3, Ensemble.real_ear f0 f1 n6 d1 fun u hu => ?_⟩
    obtain ⟨ws, ls, v, r, len, r1, r2⟩ := run u hu
    rw [hf] at r
    exact ⟨ws, ls, v, r, fun i hi => r1 i hi (earCoin_pos f0 f1 (Or.inr (by omega))).ne', r2⟩

theorem close_C {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q)
    (hT : ∀ k, (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)) :
    ∃ J₁ : ℝ, 0 ≤ J₁ ∧ ∀ (J : ℝ) (J₀ : ℕ) (δ c₂ f₁ n : ℝ) (lam : ℕ) (x : ℕ → ℤ) (w : ℤ) (I : Inv) (m : Model), J₁ ≤ J → farL lam ≤ n → 2097152 * ((J + 14 * (ℓ.eta : ℝ)) / ℓ.eta + 40) ≤ n → 0 < f₁ → f₁ < 1 → m.e₀ = ((0, 0), 1) → KLine x w →
      Cored (kSteps x (⌈n⌉₊ + 11)) f₁ m → SeesEndK ℓ Q (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) (14 * (ℓ.eta : ℝ)) (wideL lam) x (w + 6) I (regP (⌈n⌉ + 2) x) (kSteps x (⌈n⌉₊ + 11)) m f₁ →
        CloseR (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) (14 * (ℓ.eta : ℝ)) (wideL lam) (lawL ℓ (cstL ℓ J J₀ δ c₂ lam ((1 - f₁) ^ (3 * lam)) (pcF f₁) n) lam x w I) m.ens (fitKC (regP (⌈n⌉ + 2) x) (kSteps x (⌈n⌉₊ + 11)) m) := by
  obtain ⟨A, B, H⟩ := closeR_core Fl Nu P hb hL hT
  have e1 : (1 : ℝ) ≤ ℓ.eta := by exact_mod_cast Fl.pos
  have a0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  have b0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  refine ⟨A + B, by linarith, fun J J₀ δ c₂ f₁ n lam x w I m hJ hn hc f0 f1 e0 k Mc S => ?_⟩
  have j0 : (0 : ℝ) ≤ J := by linarith
  have j1 : (0 : ℝ) ≤ J₀ := Nat.cast_nonneg _
  have l0 : (0 : ℝ) ≤ lam := Nat.cast_nonneg _
  have q0 : 0 < 1 - f₁ := by linarith
  have pc0 : 0 < pcF f₁ := by unfold pcF; exact lt_min (by positivity) (pow_pos q0 _)
  have pc1 : pcF f₁ ≤ 1 / 10 ^ 24 := by unfold pcF; exact min_le_left _ _
  have pc2 : pcF f₁ ≤ (1 - f₁) ^ 6 := by unfold pcF; exact min_le_right _ _
  have hn' : 1048576 * ((lam : ℝ) + 73) ≤ n := hn
  refine H _ _ _ x w (w + 6) (room_cst e1 j0 hn) rfl le_rfl ?_ ?_ le_rfl le_rfl ?_ ?_ pc0 pc1 k I m _ _ (⌈n⌉₊ + 11) f₁ f0 f1 pc2 e0 subset_rfl (show n ≤ ((⌈n⌉₊ + 11 : ℕ) : ℝ) by push_cast; linarith [Nat.le_ceil n]) (fun s t h M => (regP_unit M).le) (fun t h => regP_seven h) (whole_k _ _) Mc S
  · change (A : ℝ) ≤ J + (J + 16 * ℓ.eta) + J₀; linarith
  · change (B : ℝ) ≤ J; linarith
  · change (73 : ℝ) * 1048576 ≤ n; linarith
  · change (J + 14 * (ℓ.eta : ℝ)) / ℓ.eta + 40 ≤ n / 2097152; rw [le_div_iff₀ (by norm_num)]; linarith

end KagomeFront

#print axioms KagomeFront.crosses_ex
#print axioms KagomeFront.seesEndW_of_end
#print axioms KagomeFront.close_C
