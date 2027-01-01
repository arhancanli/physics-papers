/-
Copyright (c) 2027 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.CloseUnit
import KagomeFront.Real

/-! # The closing unit with the REAL coins at `K'` (Lemma 9.2, steps (d), (e))

Near `K'` the windows are not the seven of the table; what is known is one number `f₁ < 1` for all windows with something cut at `O` (`ears_uniform`, Ears.lean).
`earCoin f k`: `k` tries one after the other, each with the number `f`: the result `i < k` (the loss of step `i`) has the chance `(1 - f)^i f`, the completed unit `(1 - f)^k`.  `real_ear`: these coins are real.
`closed_end`: the circuit is closed by ANY cut edge from a node of the new piece of the plan to `K'`; also by an OVERSHOOT at a right corner whose end lies on `K'` (this case is not in `closeK_gen`: there the node on `K'` has to lie on the arm).
`close_ears`: the field `close` in this case, with the chance at least `(1 - f₁)^k`. -/

set_option maxHeartbeats 1600000

namespace KagomeFront

open Finset Pic Cost

/-! ## 1. Coins -/

/-- `k` tries with the same number `f` -/
noncomputable def earCoin (f : ℝ) (k i : ℕ) : ℝ := if i = 6 then (1 - f) ^ k else if i < k then (1 - f) ^ i * f else 0

theorem earCoin_nonneg {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1) (k i : ℕ) : 0 ≤ earCoin f k i := by
  have g : 0 ≤ 1 - f := by linarith
  unfold earCoin
  split_ifs
  exacts [pow_nonneg g _, mul_nonneg (pow_nonneg g _) h0, le_rfl]

theorem earCoin_pos {f : ℝ} (h0 : 0 < f) (h1 : f < 1) {k i : ℕ} (h : i = 6 ∨ i < k) : 0 < earCoin f k i := by
  have g : 0 < 1 - f := by linarith
  unfold earCoin
  split_ifs with a b
  · exact pow_pos g _
  · exact mul_pos (pow_pos g _) h0
  · exact absurd h (by omega)

theorem mean_rep (f : ℝ) : ∀ (k : ℕ) (d : ℕ → ℝ) (e : ℝ), mean (List.replicate k f) ((List.range k).map d) e = ∑ i ∈ Finset.range k, (1 - f) ^ i * f * d i + (1 - f) ^ k * e
  | 0, d, e => by simp [mean]
  | k + 1, d, e => by
    rw [List.replicate_succ, List.range_succ_eq_map, List.map_cons, List.map_map, mean_cons, mean_rep f k (d ∘ Nat.succ) e, Finset.sum_range_succ', mul_add, Finset.mul_sum]
    have q : ∀ i ∈ Finset.range k, (1 - f) * ((1 - f) ^ i * f * (d ∘ Nat.succ) i) = (1 - f) ^ (i + 1) * f * d (i + 1) := fun i _ => by
      rw [pow_succ]; change (1 - f) * ((1 - f) ^ i * f * d (i + 1)) = _; ring
    rw [Finset.sum_congr rfl q, pow_succ, pow_zero]; ring

theorem geo_one (f : ℝ) : ∀ k : ℕ, ∑ i ∈ Finset.range k, (1 - f) ^ i * f + (1 - f) ^ k = 1
  | 0 => by simp
  | k + 1 => by
    have q := geo_one f k
    rw [Finset.sum_range_succ, pow_succ]
    linear_combination q

theorem mean_ear (f : ℝ) {k : ℕ} (hk : k ≤ 6) (d : ℕ → ℝ) : mean (List.replicate k f) ((List.range k).map d) (d 6) = ∑ i : Fin 7, earCoin f k i * d i := by
  rw [mean_rep, Fin.sum_univ_eq_sum_range (fun i => earCoin f k i * d i) 7, Finset.sum_range_succ]
  have a := Finset.sum_subset (s₁ := Finset.range k) (s₂ := Finset.range 6) (f := fun i => earCoin f k i * d i) (fun i hi => Finset.mem_range.2 (by have := Finset.mem_range.1 hi; omega)) fun i h1 h2 => by
    have h1 := Finset.mem_range.1 h1
    have h2 : ¬ i < k := fun h => h2 (Finset.mem_range.2 h)
    change earCoin f k i * d i = 0
    rw [earCoin, if_neg (by omega), if_neg h2, zero_mul]
  rw [← a, show earCoin f k 6 = (1 - f) ^ k from if_pos rfl]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have q := Finset.mem_range.1 hi
  rw [earCoin, if_neg (by omega), if_pos q]

theorem earCoin_sum (f : ℝ) {k : ℕ} (hk : k ≤ 6) : ∑ i : Fin 7, earCoin f k i = 1 := by
  have a := mean_ear f hk fun _ => 1
  rw [mean_rep] at a
  simp only [mul_one] at a
  rw [← a]; exact geo_one f k

/-- **`k` tries with the number `f` are real coins** -/
theorem Ensemble.real_ear {m : Ensemble} {S : Type*} {C : Coins S (Fin 7)} {z : S → Set m.St} {s : S} {f : ℝ} {k : ℕ} (h0 : 0 < f) (h1 : f < 1) (hk : k ≤ 6) (hp : ∀ i : Fin 7, C.p s i = earCoin f k i)
    (run : ∀ u ∈ z s, ∃ ws ls v, m.Run u ws (List.replicate k f) ls v ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length), ls[(i : ℕ)] ∈ z (C.next s i)) ∧ v ∈ z (C.next s 6)) : m.RealAt C z s := by
  intro d hd u hu
  obtain ⟨ws, ls, v, r, a1, a2⟩ := run u hu
  have len : ls.length = k := by simpa using (Ensemble.Run.length _ _ _ _ _ r).1
  let d' : ℕ → ℝ := fun i => if hi : i < 7 then d ⟨i, hi⟩ else 0
  have dd : ∀ i : Fin 7, d' i = d i := fun i => by simp [d']
  have key := Ensemble.Run.osc _ _ _ _ _ r ((List.range k).map d') (d' 6) (by
    rw [List.forall₂_iff_get]
    refine ⟨by simp [len], fun i a b => ?_⟩
    have i6 : i < k := by omega
    have i7 : i < 7 := by omega
    have e : ((List.range k).map d').get ⟨i, b⟩ = d ⟨i, i7⟩ := by simp [d', i7]
    rw [e]
    refine hd ⟨i, i7⟩ ?_ _ (a1 ⟨i, i7⟩ a)
    rw [hp]; exact earCoin_pos h0 h1 (Or.inr i6)) (by
    rw [show d' 6 = d 6 from dd 6]
    refine hd 6 ?_ v a2
    rw [hp]; exact earCoin_pos h0 h1 (Or.inl rfl))
  rw [mean_ear f hk d'] at key
  rwa [Finset.sum_congr rfl (fun i _ => by rw [hp i, ← dd i] : ∀ i ∈ Finset.univ, C.p s i * d i = earCoin f k i * d' i)]

/-! ## 2. The circuit -/

variable {c : Params} {K Kf : ℝ} {Λ : Law} {x : ℕ → ℤ} {w W : ℤ} {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

theorem advance_nb {v v' : ℤ × ℤ} (h : Nb v v') (j : ℤ) : advance j v' ≤ advance j v + 1 := by
  have a := nb_cases h
  have b : j % 6 = 0 ∨ j % 6 = 1 ∨ j % 6 = 2 ∨ j % 6 = 3 ∨ j % 6 = 4 ∨ j % 6 = 5 := by omega
  rcases b with b | b | b | b | b | b <;> simp only [advance, adv, b] <;> norm_num <;> omega

/-- the board with the front moved along its plan to the node number `i₀` -/
@[reducible] def Board.upTo (B : Board) (i₀ : ℕ) (h1 : B.o ≤ i₀) (h2 : i₀ < B.n) : Board := { B with o := i₀, a_le := B.a_le.trans h1, o_lt := h2, right := fun k a b => B.right k (h1.trans a) b }

/-- **Step (d) for any cut edge to `K'`** from a node `i₀` of the plan, at most two edges behind the front; `v` need not be the next node of the plan.  The curve is made of the steps of `K'` and of ONE arm, given here: the memory, the chain, the plan up to `i₀`, the edge to `v`. -/
theorem closed_end_arm (Rm : Room c K Kf) (k : KLine x w) (hn : 1048576 ≤ c.n) {s : State c K Kf Λ} (p6 : s.ph = 6) (R : Round s) {A : Past} (F : A.Fits x c.n s.B s.tag) (low : ∀ i, s.B.a ≤ i → i ≤ s.B.o → s.tag i = 6 → (s.B.Γ.p i).2 ≤ -1)
    (sz : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, av j (s.B.Γ.p i) ≤ c.n) (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73) {i₀ : ℕ} (i1 : s.B.o ≤ i₀) (i2 : i₀ ≤ s.B.o + 2) (i3 : i₀ < s.B.n)
    {v : ℤ × ℤ} (nv : Nb (s.B.Γ.p i₀) v) {b : ℕ} (vb : v = kn x b) :
    ∃ (M : ℕ) (q : ℕ → ℤ × ℤ), ∀ lost : Set (ℤ × ℤ), (∀ y ∈ lost, wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y) →
      Surrounds (fineCut (cutBy x (A.arm (s.B.upTo i₀ i1 i3) v) (A.len (s.B.upTo i₀ i1 i3)))) lost (3 * c.n) M q := by
  have ao := s.B.a_le
  have dn : ∀ i, s.B.o ≤ i → i ≤ i₀ → (s.B.Γ.p i).2 ≤ -3 := fun i h1 h2 => by
    have q := (s.B.Γ.lip 5 s.B.o (i - s.B.o) (by omega)).1
    rw [show s.B.o + (i - s.B.o) = i by omega, adv_five, adv_five] at q
    omega
  have up : ∀ i, s.B.o ≤ i → i ≤ i₀ → ∀ j, av j (s.B.Γ.p i) ≤ c.n / 2 + 2 := fun i h1 h2 j => by
    have q := (s.B.Γ.lip j s.B.o (i - s.B.o) (by omega)).2
    rw [show s.B.o + (i - s.B.o) = i by omega] at q
    have q : advance j (s.B.Γ.p i) ≤ advance j (s.B.Γ.p s.B.o) + 2 := by omega
    have q : av j (s.B.Γ.p i) ≤ av j (s.B.Γ.p s.B.o) + 2 := by unfold av; exact_mod_cast q
    have := (abs_le.1 (front j)).2
    linarith
  have sv : ∀ j, av j v ≤ c.n := fun j => by
    have q : av j v ≤ av j (s.B.Γ.p i₀) + 1 := by unfold av; exact_mod_cast advance_nb nv j
    have := up i₀ i1 le_rfl j
    linarith
  have b1 : 1 ≤ b := by
    have q := nb_cases nv
    have := dn i₀ i1 le_rfl
    rw [vb] at q
    simp only [kn] at q
    omega
  let B' : Board := s.B.upTo i₀ i1 i3
  let tag' : ℕ → ℕ := fun i => if i ≤ s.B.o then s.tag i else 6
  have six : ∀ i, B'.a ≤ i → i ≤ B'.o → tag' i ≤ 6 := fun i h1 h2 => by
    simp only [tag']
    split_ifs with h
    · have := s.tag_le i h1 h; omega
    · exact le_rfl
  have mono : ∀ i j, B'.a ≤ i → i ≤ j → j ≤ B'.o → tag' i ≤ tag' j := fun i j h1 h2 h3 => by
    simp only [tag']
    split_ifs with h h' h'
    · exact s.tag_mono i j h1 h2 h'
    · have := s.tag_le i h1 h; omega
    · omega
    · exact le_rfl
  let s' : State c K Kf lawT :=
    { ph := 6, clock := 0, start := False, late := False, turn := False, V := c.η * ((B'.n : ℝ) - B'.o), B := B', tag := tag'
      dir_eq := by change s.B.g = _; rw [s.dir_eq, if_neg (by omega)]; rfl
      below := fun h => absurd h (by norm_num)
      above := fun _ _ => s.above (by omega) (by omega)
      cost_ge := fun _ _ => by have := Rm.K0; linarith
      cost_last := fun _ _ _ => by have := Rm.K0; linarith
      late_of := fun h => absurd h (by norm_num)
      turn_late := fun h => h
      tag_le := six
      tag_mono := mono
      mark := ()
      legal := trivial
      fresh := fun h => absurd h (by norm_num) }
  have Rs : Round s' := fun i h1 h2 h5 => by
    change c.n / 1048576 ≤ av ((tag' i : ℤ) - 1) (s.B.Γ.p i) ∧ c.n / 1048576 ≤ av (tag' i) (s.B.Γ.p i)
    have h5 : tag' i ≤ 5 := h5
    have h1 : s.B.a ≤ i := h1
    by_cases h : i ≤ s.B.o
    · have e : tag' i = s.tag i := if_pos h
      rw [e] at h5 ⊢; exact R i h1 h h5
    · have e : tag' i = 6 := if_neg h
      omega
  have ta : tag' s.B.a = s.tag s.B.a := if_pos ao
  have F' : A.Fits x c.n s'.B s'.tag := ⟨F.foot, F.zero, F.last, by change A.t A.e ≤ tag' s.B.a; rw [ta]; exact F.tag, F.step, F.sec, F.size⟩
  obtain ⟨M, q, -, -, -, c4⟩ := Past.closed Rm k (s := s') hn rfl Rs F' (fun i h1 h2 j => by
      have h1 : s.B.a ≤ i := h1
      have h2 : i ≤ i₀ := h2
      change av j (s.B.Γ.p i) ≤ c.n
      rcases Nat.lt_or_ge s.B.o i with h | h
      · have := up i h.le h2 j; linarith
      · exact sz i h1 h j)
    (fun i h1 h2 e => by
      have h1 : s.B.a ≤ i := h1
      have h2 : i ≤ i₀ := h2
      have e : tag' i = 6 := e
      change (s.B.Γ.p i).2 ≤ -1
      by_cases h : i ≤ s.B.o
      · rw [show tag' i = s.tag i from if_pos h] at e; exact low i h1 h e
      · have := dn i (by omega) h2; omega) (v := v) nv sv b1 vb
  have H := c4 ∅ fun z hz => hz.elim
  exact ⟨_, _, fun lost out => fine_surrounds H out⟩

theorem closed_end (Rm : Room c K Kf) (k : KLine x w) (hn : 1048576 ≤ c.n) {s : State c K Kf Λ} (p6 : s.ph = 6) (R : Round s) {A : Past} (F : A.Fits x c.n s.B s.tag) (low : ∀ i, s.B.a ≤ i → i ≤ s.B.o → s.tag i = 6 → (s.B.Γ.p i).2 ≤ -1)
    (sz : ∀ i, s.B.a ≤ i → i ≤ s.B.o → ∀ j, av j (s.B.Γ.p i) ≤ c.n) (front : ∀ j, |av j (s.B.Γ.p s.B.o)| ≤ c.n / 2) (deep : (s.B.Γ.p s.B.o).2 ≤ -73) {i₀ : ℕ} (i1 : s.B.o ≤ i₀) (i2 : i₀ ≤ s.B.o + 2) (i3 : i₀ < s.B.n)
    {v : ℤ × ℤ} (nv : Nb (s.B.Γ.p i₀) v) {b : ℕ} (vb : v = kn x b) :
    ∃ (P : ℕ → ℤ × ℤ) (m M : ℕ) (q : ℕ → ℤ × ℤ), ∀ lost : Set (ℤ × ℤ), (∀ y ∈ lost, wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y) → Surrounds (fineCut (cutBy x P m)) lost (3 * c.n) M q := by
  obtain ⟨M, q, G⟩ := closed_end_arm Rm k hn p6 R F low sz front deep i1 i2 i3 nv vb
  exact ⟨_, _, M, q, G⟩

/-- **A unit that closes the circuit if it is completed**, with any coins `p`: `nv`, `vb`: one of its edges, or the overshoot, goes from the plan to `K'` -/
theorem close_touch (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) {C : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7)}
    (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p6 : s.ph = 6) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (R : Round s) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o)) {p : Fin 7 → ℝ} (p0 : ∀ i, 0 ≤ p i) (p1 : ∑ i, p i = 1) {Rs : Fin 7 → s.B.Result}
    (r1 : ∀ i, ((Rs i).fare f : ℝ) ≤ s.V + c.J) (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152) (h6 : c.pc ≤ p 6) (fresh : Fin 7 → Set (ℤ × ℤ))
    {i₀ : ℕ} (i1 : s.B.o ≤ i₀) (i2 : i₀ ≤ s.B.o + 2) (i3 : i₀ < s.B.n) {v : ℤ × ℤ} (nv : Nb (s.B.Γ.p i₀) v) {b : ℕ} (vb : v = kn x b) :
    ∃ D : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7), (∀ i, D.p s i = p i) ∧
      ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s) ∧
      (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ ∀ i, p i ≠ 0 → Six s (D.next s i) (Rs i) (s.mark.lost ∪ fresh i) := by
  classical
  have deep : (s.B.Γ.p s.B.o).2 ≤ -73 := by
    have q : (73 : ℝ) ≤ av 5 (s.B.Γ.p s.B.o) := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) lo
    unfold av at q
    have q : (73 : ℤ) ≤ advance 5 (s.B.Γ.p s.B.o) := by exact_mod_cast q
    rw [adv_five] at q; omega
  obtain ⟨-, -, L3, -, -, L6, -⟩ := s.legal
  obtain ⟨F, sz⟩ := L3 ns (by omega)
  obtain ⟨le, -, -⟩ := L6 ns p6
  obtain ⟨P', m, M, q, G⟩ := closed_end Rm k (by linarith) p6 R F (fun i h1 h2 => (le i h1 h2).2) sz sf.2.1 deep i1 i2 i3 nv vb
  have Sd := G {y | y ∈ s.mark.lost ∪ fresh 6 ∧ wind y q M = 0 ∧ ∀ i, i ≤ M → q i ≠ y} fun y hy => hy.2
  obtain ⟨u, u1, u2, u3, u4, u5, u6⟩ := seven_state s p6 Sd
  have S6 : Six s u (Rs 6) (s.mark.lost ∪ fresh 6) := Or.inr ⟨u1, u2, u3, u4, u5, P', m, M, q, by rw [u6]; exact Sd, u6⟩
  have key : ∀ i, ∃ t, (p i = 0 ∨ i = 6 → t = u) ∧ (p i ≠ 0 → Six s t (Rs i) (s.mark.lost ∪ fresh i)) := fun i => by
    by_cases h : i = 6
    · subst h; exact ⟨u, fun _ => rfl, fun _ => S6⟩
    · by_cases h' : p i = 0
      · exact ⟨u, fun _ => rfl, fun e => absurd h' e⟩
      · rcases next6 Rm P hη hK k hn s p6 ns R sf.2.1 deep lo hX hc (Rs i) (r1 i) (s.mark.lost ∪ fresh i) with ⟨t, e⟩ | ⟨t, e⟩
        · exact ⟨t, fun a => absurd a (by tauto), fun _ => Or.inl e⟩
        · exact ⟨t, fun a => absurd a (by tauto), fun _ => Or.inr e⟩
  choose nx n1 n2 using key
  have fact : ∀ i, ((nx i).V - s.V ≤ c.J ∧ ((nx i).ph = 7 ∨ UnitMove s (nx i))) ∧ ((nx i).ph = 7 → ¬ (nx i).start) := fun i => by
    have J0 := Rm.J
    by_cases h : p i = 0
    · rw [n1 i (Or.inl h)]
      exact ⟨⟨by rw [u3]; linarith, Or.inl u1⟩, fun _ => u2⟩
    · rcases n2 i h with ⟨e, e', -⟩ | ⟨e1, e2, e3, -⟩
      · exact ⟨⟨by rw [e']; have := r1 i; linarith, Or.inr e⟩, fun _ => e.start⟩
      · exact ⟨⟨by rw [e3]; linarith, Or.inl e1⟩, fun _ => e2⟩
  let D : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7) := ⟨fun _ => p, fun _ => nx, fun _ => p0, fun _ => p1⟩
  exact ⟨D, fun i => rfl, ⟨fun i => (fact i).1, h6.trans (chance_ge (ruleOf D).toCoins (fun t => t.ph = 7) s 6 (show (nx 6).ph = 7 by rw [n1 6 (Or.inr rfl)]; exact u1))⟩, fun i => (fact i).2, n2⟩

/-- **What the geometry has to give for a unit in phase 6**: in every state of the model that fits `s`, the steps of the unit are tried one after the other with the numbers `fs`, and the results fit -/
def RunsAt (m : Ensemble) (z : State c K Kf (lawK c K Kf (lawF f c.n) x W) → Set m.St) (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Rs : Fin 7 → s.B.Result) (fresh : Fin 7 → Set (ℤ × ℤ)) (fs : List ℝ) : Prop :=
  ∀ u ∈ z s, ∃ ws ls v, m.Run u ws fs ls v ∧ (∀ (i : Fin 7) (hi : (i : ℕ) < ls.length) (t), Six s t (Rs i) (s.mark.lost ∪ fresh i) → ls[(i : ℕ)] ∈ z t) ∧ ∀ t, Six s t (Rs 6) (s.mark.lost ∪ fresh 6) → v ∈ z t

/-- **The field `close` at `K'` with real coins** (Lemma 9.2): `n ≤ 6` tries, each with the number `f₁ < 1`; the unit closes the circuit with the chance `(1 - f₁)^n ≥ pc` -/
theorem close_ears (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hn : 73 * 1048576 ≤ c.n) {C : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7)}
    (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p6 : s.ph = 6) (ns : ¬ s.start) (sf : (ruleOf C).safe c s) (R : Round s) (lo : c.n / 1048576 ≤ av 5 (s.B.Γ.p s.B.o)) {Rs : Fin 7 → s.B.Result}
    (r1 : ∀ i, ((Rs i).fare f : ℝ) ≤ s.V + c.J) (hX : s.V - c.η * ((s.B.rr : ℤ) : ℝ) ≤ c.η * c.n / 2097152) (hc : (c.J + K) / c.η + 40 ≤ c.n / 2097152) (fresh : Fin 7 → Set (ℤ × ℤ))
    {i₀ : ℕ} (i1 : s.B.o ≤ i₀) (i2 : i₀ ≤ s.B.o + 2) (i3 : i₀ < s.B.n) {v : ℤ × ℤ} (nv : Nb (s.B.Γ.p i₀) v) {b : ℕ} (vb : v = kn x b)
    {m : Ensemble} {z : State c K Kf (lawK c K Kf (lawF f c.n) x W) → Set m.St} {f₁ : ℝ} (h0 : 0 < f₁) (h1 : f₁ < 1) {n : ℕ} (n6 : n ≤ 6) (hpc : c.pc ≤ (1 - f₁) ^ n) (run : RunsAt m z s Rs fresh (List.replicate n f₁)) :
    ∃ D : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) (Fin 7),
      ((∀ i, (D.next s i).V - s.V ≤ c.J ∧ ((D.next s i).ph = 7 ∨ UnitMove s (D.next s i))) ∧ c.pc ≤ (ruleOf D).chance (fun t => t.ph = 7) s) ∧ (∀ i, (D.next s i).ph = 7 → ¬ (D.next s i).start) ∧ m.RealAt D z s := by
  obtain ⟨D, d1, d2, d3, d4⟩ := close_touch Rm P hη hK k hn s p6 ns sf R lo (p := fun i => earCoin f₁ n i) (fun i => earCoin_nonneg h0.le h1.le n i) (earCoin_sum f₁ n6) r1 hX hc (hpc.trans_eq (if_pos rfl).symm) fresh i1 i2 i3 nv vb
  refine ⟨D, d2, d3, Ensemble.real_ear h0 h1 n6 d1 fun u hu => ?_⟩
  obtain ⟨ws, ls, v', r, a1, a2⟩ := run u hu
  have len : ls.length = n := by simpa using (Ensemble.Run.length _ _ _ _ _ r).1
  exact ⟨ws, ls, v', r, fun i hi => a1 i hi _ (d4 i (earCoin_pos h0 h1 (Or.inr (by omega))).ne'), a2 _ (d4 6 (earCoin_pos h0 h1 (Or.inl rfl)).ne')⟩

end KagomeFront

#print axioms KagomeFront.Ensemble.real_ear
#print axioms KagomeFront.close_touch
#print axioms KagomeFront.close_ears
