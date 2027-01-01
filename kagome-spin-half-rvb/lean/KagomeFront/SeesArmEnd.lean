/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseLost
import KagomeFront.FitZ

/-! # The field `CloseR` for the final fitting states `fitEnd`

`SeesEnd`: the statement `SeesArm` with `fitK` in place of `fitLost`.  **`closeR_end`**: `CloseR` for `fitEnd`, every line, from `SeesEnd`.  The proofs of `nextI`, `touchI`, `closeR_arm` are copied by a script with the names of the new states; new is `six_runZ`. -/

set_option maxHeartbeats 3200000

namespace KagomeFront

open Finset Win Pic Cost

section run
variable {Ω₀ : Set (ℤ × ℤ)} {K₀ : Set Win.Step} {m : Model}

/-- `six_run` for the weak form at `K'` -/
theorem six_runZ (hW : WholeK K₀) {Z : Set Cell} {A : Past} {B B₆ : Board} {fs : List ℝ} {Rs : Fin 7 → Board} {n : ℝ} {L : Set (ℤ × ℤ)} (hZ : ∀ u ∈ Z, GoodZ Ω₀ K₀ m.e₀ n A B L u) (S : UnitSix Ω₀ K₀ m Z A B fs Rs)
    {Ω₆ : Set (ℤ × ℤ)} (win : ∀ u ∈ Z, FitsInZ Ω₆ K₀ B₆ (u.cuts (B.steps fs.length))) :
    ∀ u ∈ Z, ∃ ws ls, m.ens.Run u ws fs ls (u.cuts (B.steps fs.length)) ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), GoodZ Ω₀ K₀ m.e₀ n A (Rs i) (L ∪ {lostPt B i}) ls[(i : ℕ)]) ∧ GoodZ Ω₆ K₀ m.e₀ n A B₆ L (u.cuts (B.steps fs.length)) := by
  intro u hu
  obtain ⟨r1, r2, -⟩ := core_run hW S hu (hZ u hu)
  obtain ⟨F, ⟨he, hk⟩, co, ar, mo⟩ := hZ u hu
  have s6 := S.six
  have tk : ∀ i, i ≤ fs.length → (B.steps fs.length).take i = B.steps i := fun i hi => by
    unfold Board.steps; rw [← List.map_take, List.take_range, min_eq_left hi]
  have ln : (B.steps fs.length).length = fs.length := by simp [Board.steps]
  have gt : ∀ i (h : i < (B.steps fs.length).length), (B.steps fs.length)[i] = B.stepAt i := fun i h => by simp [Board.steps]
  have mo1 := (moored_unit co B s6 (fun h => S.two h) (fun i hi => ⟨(F.clear_unit hW hk (by omega) (fun i3 => S.two (by omega)) (S.room i hi).1 (S.room i hi).2 (S.opn u hu i hi)).tri, S.opn u hu i hi⟩) mo).1
  refine ⟨_, _, r1, fun i hi => ?_, win u hu, ⟨he.mono (Cell.cuts_U _ _) fun x hx => (Cell.mem_cuts _ _).2 (Or.inl hx), fun x hx => (Cell.mem_cuts _ _).2 (Or.inl (hk x hx))⟩, co.cuts B _, armIn_cuts ar _, mo1 _ le_rfl⟩
  have hi' : (i : ℕ) < fs.length := by rwa [Cell.losts_length, ln] at hi
  rw [Cell.losts_get, tk i hi'.le, gt]
  exact r2 i hi'
end run

section closed
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {W : ℤ} {I : Inv} {m : Model} {K₀ : Set Win.Step} {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)}

/-- **in phase 7**: the closed arm is cut, so the state is closed -/
theorem good_closedZ {Ω₀ : Set (ℤ × ℤ)} {t : State c K Kf (lawI c K Kf Λ x W I)} (p7 : t.ph = 7) (e0 : m.e₀ = ((0, 0), 1)) (o : Ω t ⊆ Ω₀) {N : ℕ} (kK : kSteps x N ⊆ K₀) (hN : c.n ≤ N) {A : Past} {u : Cell}
    (h : GoodZ Ω₀ K₀ m.e₀ c.n A t.B t.mark.lost u) (a : ArmIn u.M t.mark.past.p t.mark.past.e) : u ∈ fitK Ω K₀ m t := by
  obtain ⟨M, q, H⟩ := t.legal.2.2.2 p7
  exact ⟨h.1.mono o, h.2.1, fun _ => by rw [e0]; exact closed_arm H hN (fun q hq => h.2.1.2 q (kK hq)) a h.2.2.2.2, h.2.2.1, fun _ => a, h.2.2.2.2⟩
end closed

section next
variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}
variable {I : Inv} {m : Model} {K₀ : Set Win.Step} {Ω : State c K Kf (lawI c K Kf (lawF f c.n) x W I) → Set (ℤ × ℤ)}

/-- **the next state for a result of a unit** -/
theorem nextZ (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) (s : State c K Kf (lawI c K Kf (lawF f c.n) x W I)) (p6 : s.ph = 6) (ns : ¬ s.start) (R : Round s.toL)
    (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o)) (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152)
    (r : s.B.Result) (r1 : (r.fare f : ℝ) ≤ s.V + c.J) (L : Set (ℤ × ℤ)) (h : Hold6 s r.t L) (e0 : m.e₀ = ((0, 0), 1)) {N : ℕ} (kK : kSteps x N ⊆ K₀) (hN : c.n ≤ N) (small : ∀ t, UnitMove s t ∨ t.ph = 7 → Ω t ⊆ Ω s) :
    ∃ t : State c K Kf (lawI c K Kf (lawF f c.n) x W I), ((UnitMove s t ∧ t.V = (r.fare f : ℝ)) ∨ (t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V)) ∧ ∀ u, GoodZ (Ω s) K₀ m.e₀ c.n s.mark.past r.t L u → u ∈ fitK Ω K₀ m t := by
  rcases next6' Rm P hη hK k hn s.toL p6 ns R front deep lo hX hc r r1 L with ⟨t, M, e1, e2, e3, e4⟩ | ⟨B', b1, pa, b2, b3, M, q, G⟩
  · have p : t.ph = s.ph := M.ph
    let t' := t.toI (I := I) (fun h' => absurd h' M.start) (fun _ _ => h.keep t M e2 e3 e4) (by omega)
    have M' : UnitMove s t' := M.toI _ _ _
    refine ⟨t', Or.inl ⟨M', e1⟩, fun u hu => good_K (Ω₀ := Ω s) (by change t.ph ≠ 7; omega) (small _ (Or.inl M')) ?_⟩
    change GoodZ _ _ _ _ t.mark.past t.B t.mark.lost u
    rw [e2, e3, e4]; exact hu
  · have SL := G L (h.out B' b1 b2 b3 M q (G ∅ fun z hz => hz.elim))
    refine ⟨s.sevenB p6 r.t r.g ⟨s.mark.past.len B', s.mark.past.arm B' (B'.Γ.p (B'.o + 1)), fun _ => 0⟩ L ⟨M, q, SL⟩, Or.inr ⟨rfl, fun h => h, rfl⟩, fun u hu => good_closedZ (A := s.mark.past) (Ω₀ := Ω s) rfl e0 (small _ (Or.inr rfl)) kK hN hu ?_⟩
    have ab := B'.a_le
    have ed : ∀ i, r.t.a ≤ i → i < r.t.o → EdgeIn u.M (r.t.Γ.p i) (r.t.Γ.p (i + 1)) := fun i a b => edge_chain hu.1.chain a b
    have F := (s.toL.legal.2.2.1 ns (by change s.ph ≤ 6; omega)).1
    exact arm_cut (A := s.mark.past) (F.last.trans pa.symm) hu.2.2.2.1 (fun i i1 i2 => by rw [b3 i (by omega), b3 (i + 1) (by omega)]; exact ed i (by omega) (by omega)) (by rw [b3 (B'.o + 1) le_rfl, b3 B'.o (by omega)]; exact ed _ (by omega) (by omega))

/-- **the state after a completed unit that touches `K'`**: with its first edge (`i₀ = o`), or with its second edge or overshoot (`i₀ = o + 1`) -/
theorem touchZ (Rm : Room c K Kf) (k : KLine x w) (hn : 1048576 ≤ c.n) (s : State c K Kf (lawI c K Kf Λ x W I)) (p6 : s.ph = 6) (ns : ¬ s.start) (R : Round s.toL) (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73)
    {Ω : State c K Kf (lawI c K Kf Λ x W I) → Set (ℤ × ℤ)} (e0 : m.e₀ = ((0, 0), 1)) {N : ℕ} (kK : kSteps x N ⊆ K₀) (hN : c.n ≤ N) {Ω₆ : Set (ℤ × ℤ)} (small : ∀ t : State c K Kf (lawI c K Kf Λ x W I), t.ph = 7 → Ω t ⊆ Ω₆) {i₀ : ℕ} (i1 : s.B.o ≤ i₀) (i2 : i₀ ≤ s.B.o + 2) (i3 : i₀ < s.B.n)
    {v : ℤ × ℤ} (nv : Nb (s.B.Γ.p i₀) v) {b : ℕ} (vb : v = kn x b) (B₆ : Board) (g6 : B₆.g = s.B.g) {L : Set (ℤ × ℤ)} (out : OutC x c.n (s.mark.past.arm (s.B.upTo i₀ i1 i3) v) (s.mark.past.len (s.B.upTo i₀ i1 i3)) L) :
    ∃ t : State c K Kf (lawI c K Kf Λ x W I), (t.ph = 7 ∧ ¬ t.start ∧ t.V = s.V) ∧ ∀ u, GoodZ Ω₆ K₀ m.e₀ c.n s.mark.past B₆ L u → (∀ i, s.B.a ≤ i → i < i₀ → EdgeIn u.M (s.B.Γ.p i) (s.B.Γ.p (i + 1))) → EdgeIn u.M (s.B.Γ.p i₀) v → u ∈ fitK Ω K₀ m t := by
  obtain ⟨F, sz⟩ := s.toL.legal.2.2.1 ns (by change s.ph ≤ 6; omega)
  have le := (s.toL.legal.2.2.2.2.2.1 ns p6).1
  obtain ⟨M, q, G⟩ := closed_end_arm Rm k hn (s := s.toL) p6 R F (fun i h1 h2 => (le i h1 h2).2) sz front deep i1 i2 i3 nv vb
  have SL := G L (out M q (G ∅ fun z hz => hz.elim))
  exact ⟨s.sevenB p6 B₆ g6 ⟨s.mark.past.len (s.B.upTo i₀ i1 i3), s.mark.past.arm (s.B.upTo i₀ i1 i3) v, fun _ => 0⟩ L ⟨M, q, SL⟩, ⟨rfl, fun h => h, rfl⟩, fun u hu ch la =>
    good_closedZ (A := s.mark.past) (Ω₀ := Ω₆) rfl e0 (small _ rfl) kK hN hu (arm_cut (A := s.mark.past) (B := s.B.upTo i₀ i1 i3) F.last hu.2.2.2.1 ch la)⟩

end next

section final
open Finset Pic Cost

/-- `SeesArm` (CloseLost.lean) with the weak form at `K'` -/
def SeesEnd (ℓ : Gen.Line) (Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop) (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (W : ℤ) (I : Inv) (Ω : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) → Set (ℤ × ℤ)) (K₀ : Set Win.Step) (m : Model) (f₁ : ℝ) : Prop :=
  ∀ (s : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (l : List ℕ) (T N : ℕ) (Rs : Fin 7 → s.B.Result), s.ph = 6 → ¬ s.start → Round s → c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o) → s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152 → s.B.Sound l T N →
    (∃ (j : ℕ) (h : s.B.o + j < s.B.n), (Rs 6).t = s.B.go j h ∧ s.B.Done (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length j) → (∀ i : Fin 7, (i : ℕ) < (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length → Q s.B l N i (Rs i).t (Rs i).l) →
    ∃ fs : List ℝ, (∀ i : Fin 7, (i : ℕ) < fs.length → Hold6 s (Rs i).t (s.mark.lost ∪ {lostPt s.B i})) ∧
      ((fs = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).map (fun f : ℕ => (f : ℝ) / 10000) ∧ Hold6 s (Rs 6).t s.mark.lost ∧ UnitSix (Ω s) K₀ m (fitK Ω K₀ m s) s.mark.past s.B fs fun i => (Rs i).t) ∨
        UnitSix (Ω s) K₀ m (fitK Ω K₀ m s) s.mark.past s.B fs (fun i => (Rs i).t) ∧
          ((fs = List.replicate 3 f₁ ∧ ∃ b : ℕ, s.B.Γ.p (s.B.o + 1) = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo s.B.o le_rfl s.B.o_lt) (s.B.Γ.p (s.B.o + 1))) (s.mark.past.len (s.B.upTo s.B.o le_rfl s.B.o_lt)) s.mark.lost) ∨
            (fs = List.replicate 6 f₁ ∧ ∃ (h : s.B.o + 1 < s.B.n) (b : ℕ), s.B.Γ.fin s.B.o = kn x b ∧ OutC x c.n (s.mark.past.arm (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h) (s.B.Γ.fin s.B.o)) (s.mark.past.len (s.B.upTo (s.B.o + 1) (Nat.le_succ _) h)) s.mark.lost)))

/-- `closeR_arm` for `fitK` -/
theorem closeR_fitK {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q)
    (hT : ∀ k, (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)) :
    ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (w W : ℤ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 → 73 * 1048576 ≤ c.n →
      (c.J + K) / c.η + 40 ≤ c.n / 2097152 → 0 < c.pc → c.pc ≤ c.p₀ → KLine x w → ∀ (I : Inv) (m : Model) (K₀ : Set Win.Step) (Ω : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) → Set (ℤ × ℤ)) (N' : ℕ) (f₁ : ℝ), 0 < f₁ → f₁ < 1 → c.pc ≤ (1 - f₁) ^ 6 →
      m.e₀ = ((0, 0), 1) → kSteps x N' ⊆ K₀ → c.n ≤ N' → (∀ s t, s.ph = 6 → UnitMove s t → Ω t ⊆ Ω s) → (∀ t, t.ph = 7 → Ω t = ∅) → WholeK K₀ → SeesEnd ℓ Q c K Kf x W I Ω K₀ m f₁ → CloseR c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) m.ens (fitK Ω K₀ m) := by
  classical
  obtain ⟨J₀, J₁, U⟩ := fall6 Fl Nu P hb hL
  refine ⟨J₀, J₁, fun c K Kf x w W Rm hη hK hJ₀ hJ₁ hp hq hn hc c0 c1 k I m K₀ Ω N' f₁ f0 f1 hpc e0 kK hN small sev hW hS C s p6 ns sf R lo hX => ?_⟩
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
  have hZ : ∀ u ∈ fitK Ω K₀ m s, GoodZ (Ω s) K₀ m.e₀ c.n s.mark.past s.B s.mark.lost u := fun u hu => K_good ns hu
  have fin : ∀ (p' : Fin 7 → ℝ) (B₆ : Board) (Ω₆ : Set (ℤ × ℤ)) (_ : ∀ u ∈ fitK Ω K₀ m s, FitsInZ Ω₆ K₀ B₆ (u.cuts (s.B.steps fs.length))) (_ : ∀ i, 0 ≤ p' i) (_ : ∑ i, p' i = 1) (_ : c.pc ≤ p' 6) (_ : ∀ i : Fin 7, p' i ≠ 0 → (i : ℕ) < fs.length ∨ i = 6) (_ : UnitSix (Ω s) K₀ m (fitK Ω K₀ m s) s.mark.past s.B fs (fun i => (Rs i).t))
      (t₆ : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (_ : (UnitMove s t₆ ∧ t₆.V = ((Rs 6).fare (costG ℓ) : ℝ)) ∨ (t₆.ph = 7 ∧ ¬ t₆.start ∧ t₆.V = s.V))
      (_ : ∀ u ∈ fitK Ω K₀ m s, GoodZ Ω₆ K₀ m.e₀ c.n s.mark.past B₆ s.mark.lost (u.cuts (s.B.steps fs.length)) → u.cuts (s.B.steps fs.length) ∈ fitK Ω K₀ m t₆)
      (_ : ((∀ i, p' i = 0 ∨ c.p₀ ≤ p' i) ∧ c.pc ≤ c.p₀ ∧ ∑ i, p' i * (((Rs i).fare (costG ℓ) : ℝ) - s.V) ≤ -c.q) ∨ t₆.ph = 7),
      ∃ D : Coins (State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I)) (Fin 7), (∀ i, D.p s i = p' i) ∧
        (((ruleOf D).Fall c s ∧ ∀ i, UnitMove s (D.next s i)) ∨ ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s)) ∧
        (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ ∀ u ∈ fitK Ω K₀ m s, ∃ ws ls v, m.ens.Run u ws fs ls v ∧ ls.length = fs.length ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), p' i ≠ 0 → ls[(i : ℕ)] ∈ fitK Ω K₀ m (D.next s i)) ∧ v ∈ fitK Ω K₀ m (D.next s 6) := by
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
    exact ⟨ws, ls, _, r, len, fun i hi pi => by rw [d4 i pi]; exact s2 i (by omega) _ (r1 i hi), by rw [d4 6 n6, s3 6 rfl]; exact f6 u hu r2⟩
  obtain ⟨j, jn, R6, dn⟩ := go
  rcases h with ⟨hf, H6, US⟩ | ⟨US, tch⟩
  · obtain ⟨t₆, a6, f6⟩ := nextZ (m := m) (K₀ := K₀) (Ω := Ω) Rm P hη hK k hn s p6 ns R0 front deep lo hX hc (Rs 6) (b1 6) _ H6 e0 kK hN sm
    have fl : fs.length = (Gen.losses ℓ (unitK ⟨true, l, 0⟩ N)).length := by rw [hf, List.length_map]
    obtain ⟨D, d1, d2, d3, run⟩ := fin p (Rs 6).t (Ω s) (fun u hu => by rw [R6, fl]; exact hu.1.done dn) p0 p1 (c1.trans p6') (fun i h => by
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
        ∀ u ∈ fitK Ω K₀ m s, GoodZ ∅ K₀ m.e₀ c.n s.mark.past s.B s.mark.lost (u.cuts (s.B.steps fs.length)) → u.cuts (s.B.steps fs.length) ∈ fitK Ω K₀ m t₆ := by
      rcases tch with ⟨hf, b, vb, out⟩ | ⟨hf, hn1, b, vb, out⟩
      · obtain ⟨t, a, b'⟩ := touchZ (m := m) (K₀ := K₀) Rm k (by linarith) s p6 ns R0 front deep e0 kK hN (Ω₆ := ∅) (fun t h => (sev t h).subset) le_rfl (by omega) s.B.o_lt (s.B.Γ.nb s.B.o_lt) vb s.B rfl out
        exact ⟨3, by norm_num, hf, t, a, fun u hu g => b' _ g (fun i i1 i2 => mono _ _ _ _ (edge_chain hu.1.chain i1 i2)) ((edge_tried u s.B).1 (by rw [hf]; simp))⟩
      · obtain ⟨t, a, b'⟩ := touchZ (m := m) (K₀ := K₀) Rm k (by linarith) s p6 ns R0 front deep e0 kK hN (Ω₆ := ∅) (fun t h => (sev t h).subset) (Nat.le_succ _) (by omega) hn1 ⟨_, rfl⟩ vb s.B rfl out
        refine ⟨6, le_rfl, hf, t, a, fun u hu g => b' _ g (fun i i1 i2 => ?_) ((edge_tried u s.B).2 (by rw [hf]; simp))⟩
        rcases Nat.lt_or_ge i s.B.o with q | q
        · exact mono _ _ _ _ (edge_chain hu.1.chain i1 q)
        · obtain rfl : i = s.B.o := by omega
          exact (edge_tried u s.B).1 (by rw [hf]; simp)
    have fl : fs.length = n := by rw [hf, List.length_replicate]
    obtain ⟨D, d1, d2, d3, run⟩ := fin (fun i : Fin 7 => earCoin f₁ n i) s.B ∅ (fun u hu => ⟨fun q hq => (Cell.mem_cuts _ _).2 (Or.inl (hu.1.chain q hq)), fun _ _ _ h => h.elim, fun h => h.elim, fun _ _ _ h => h.elim, fun _ _ _ h => h.elim⟩) (fun i => earCoin_nonneg f0.le f1.le n i) (earCoin_sum f₁ n6) ((hpc.trans (pow_le_pow_of_le_one (by linarith) (by linarith) n6)).trans_eq (if_pos rfl).symm) (fun i h => by
      by_contra q
      rw [not_or] at q
      refine h ?_
      change earCoin f₁ n i = 0
      rw [earCoin, if_neg (show ¬ (i : ℕ) = 6 from fun e => q.2 (Fin.ext e)), if_neg (by omega)]) US t₆ (Or.inr a6) f6 (Or.inr a6.1)
    refine ⟨D, d2, d3, Ensemble.real_ear f0 f1 n6 d1 fun u hu => ?_⟩
    obtain ⟨ws, ls, v, r, len, r1, r2⟩ := run u hu
    rw [hf] at r
    exact ⟨ws, ls, v, r, fun i hi => r1 i hi (earCoin_pos f0 f1 (Or.inr (by omega))).ne', r2⟩


/-- **The field `CloseR` for `fitEnd`**, for every line, from `SeesEnd` -/
theorem closeR_end {ℓ : Gen.Line} {Q : Board → List ℕ → ℕ → ℕ → Board → List ℕ → Prop} (Fl : ℓ.Full) (Nu : ℓ.Num) (P : Fare (costG ℓ) ℓ.eta) (hb : Gen.BeginningsK ℓ) (hL : LegalisesG ℓ Q)
    (hT : ∀ k, (∀ f ∈ Gen.losses ℓ k, f ≤ 10000) ∧ (∀ p ∈ Pic.probs (Gen.losses ℓ k), 0 < p) ∧ 0 < Pic.full (Gen.losses ℓ k)) :
    ∃ J₀ J₁ : ℕ, ∀ (c : Params) (K Kf : ℝ) (x : ℕ → ℤ) (w W : ℤ), Room c K Kf → c.η = ℓ.eta → 14 * (ℓ.eta : ℝ) ≤ K → (J₀ : ℝ) ≤ c.J + c.K₁ + c.K₃ → (J₁ : ℝ) ≤ c.J → c.p₀ ≤ 1 / 10 ^ 24 → c.q ≤ 800 → 73 * 1048576 ≤ c.n →
      (c.J + K) / c.η + 40 ≤ c.n / 2097152 → 0 < c.pc → c.pc ≤ c.p₀ → KLine x w → ∀ (I : Inv) (m : Model) (K₀ : Set Win.Step) (Ω : State c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) → Set (ℤ × ℤ)) (N' : ℕ) (f₁ : ℝ), 0 < f₁ → f₁ < 1 → c.pc ≤ (1 - f₁) ^ 6 →
      m.e₀ = ((0, 0), 1) → kSteps x N' ⊆ K₀ → c.n ≤ N' → (∀ s t, s.ph = 6 → UnitMove s t → Ω t ⊆ Ω s) → (∀ t, t.ph = 7 → Ω t = ∅) → WholeK K₀ → SeesEnd ℓ Q c K Kf x W I Ω K₀ m f₁ → CloseR c K Kf (lawI c K Kf (lawF (costG ℓ) c.n) x W I) m.ens (fitEnd Ω K₀ m) := by
  obtain ⟨J₀, J₁, H⟩ := closeR_fitK Fl Nu P hb hL hT
  refine ⟨J₀, J₁, ?_⟩
  intros
  apply close_end
  apply H <;> assumption
end final

end KagomeFront

#print axioms KagomeFront.closeR_end
