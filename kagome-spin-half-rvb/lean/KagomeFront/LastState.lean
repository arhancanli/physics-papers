/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.LastHyps
import KagomeFront.LineB.Law

/-! # Step (f) as a statement about the law: `LastK` is proved for every line

`lastK_state`: in every state in which `LastK` asks for the new target line there is the new state; the marks (memory of the arm, lost cells) and the path do not change, the plan is cut off behind `K'`.
The excess `R` is counted from the state itself (`X = V - η r`), not from the bound of `Due`: otherwise the cost would be of the size `n` and not `K₂ (1 + X + K₁)`.  Used of the line: `Fare` (`fareA`, `Gen.fare`). -/

set_option maxHeartbeats 1600000

namespace KagomeFront

variable {c : Params} {K Kf : ℝ} {Λ Λ' : Law} {x : ℕ → ℤ} {w W : ℤ} {ι : Type} [Fintype ι] {f : List ℕ → ℕ → ℕ → ℕ} {η : ℕ}

/-- a state of phase 6 with the chain of `s` and the plan of `B'` -/
def lastState (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (s : State c K Kf Λ') (p5 : s.ph = 5) {B' : Board} (eg : B'.g = 5) (ea : B'.a = s.B.a) (eo : B'.o = s.B.o)
    (ep : ∀ i, B'.Γ.p i = s.B.Γ.p i) {l : List ℕ} {T N : ℕ} (S : B'.Sound l T N) (mk : Λ.Mark) (lg : Λ.legal 6 s.clock False False False ((f l T N : ℕ) : ℝ) B' s.tag mk) : State c K Kf Λ where
  ph := 6
  clock := s.clock
  start := False
  late := False
  turn := False
  V := ((f l T N : ℕ) : ℝ)
  B := B'
  tag := s.tag
  dir_eq := by rw [eg]; rfl
  below := fun h => absurd h (by norm_num)
  above := fun _ _ => by rw [ea, ep]; exact s.above (by omega) (by omega)
  cost_ge := fun _ _ => by have := P.real_ge S; rw [hη]; linarith
  cost_last := fun _ _ h => by have := P.real_last S h; rw [hη]; linarith
  late_of := fun h => absurd h (by norm_num)
  turn_late := fun h => h
  tag_le := fun i h1 h2 => by have := s.tag_le i (by omega) (by omega); omega
  tag_mono := fun i j h1 h2 h3 => s.tag_mono i j (by omega) h2 (by omega)
  mark := mk
  legal := lg
  fresh := fun h => absurd h (by norm_num)

/-- **Step (f), the new state.** -/
theorem lastK_state (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hW : w + 6 ≤ W) (w2 : 27 + (w : ℝ) ≤ c.K₂) (b1 : K / c.η + 1 ≤ c.n / 1048576) (b2 : 9 + c.K₂ + w ≤ c.n / 4)
    {C : Coins (State c K Kf (lawK c K Kf (lawF f c.n) x W)) ι} (s : State c K Kf (lawK c K Kf (lawF f c.n) x W)) (p5 : s.ph = 5) (ns : ¬ s.start) (tn : s.turn) (sf : (ruleOf C).safe c s) (S : (ruleOf C).Sector c s) (d : Due s) :
    ∃ t : State c K Kf (lawK c K Kf (lawF f c.n) x W), LastMove s t ∧ t.mark.past = s.mark.past ∧ t.mark.lost = s.mark.lost ∧ t.clock = s.clock ∧ t.tag = s.tag ∧ (∀ i, t.B.Γ.p i = s.B.Γ.p i) ∧ t.B.n ≤ s.B.n ∧
      ∃ T : ℕ, 9 ≤ T ∧ (t.B.Γ.p t.B.n).2 = -(T : ℤ) ∧ x (T - 9) + 9 ≤ (t.B.Γ.p t.B.n).1 := by
  have hη0 := Rm.η
  have on := s.B.o_lt
  have ao := s.B.a_le
  obtain ⟨L1, -, L3, L4, L5, -, -⟩ := s.legal
  obtain ⟨m1, -, m3, m4, m5, m6, -⟩ := L1 (by omega)
  obtain ⟨t1, -, t3, -⟩ := L5 ns p5
  have far := L4 ns (by omega)
  have g5 : s.B.g = 5 := by rw [s.dir_eq, if_pos (by omega), p5]; rfl
  have w0 : 0 ≤ w := by have := (k.mid 0).1; rw [k.zero] at this; push_cast at this; omega
  have w0' : (0 : ℝ) ≤ w := by exact_mod_cast w0
  obtain ⟨V, hV0, hV1, near⟩ : ∃ V : ℤ, 0 ≤ V ∧ (V : ℝ) ≤ c.K₂ ∧ -2 * (s.B.Γ.p s.B.o).1 - (s.B.Γ.p s.B.o).2 ≤ V :=
    ⟨⌊c.K₂⌋, Int.le_floor.2 (by push_cast; linarith), Int.floor_le _, Int.le_floor.2 (t3 (t1.1 tn))⟩
  have a5 : ∀ v : ℤ × ℤ, advance 5 v = -v.2 := fun v => by simp [advance, adv]
  -- the excess of the plan over its last ray
  have cost := s.cost_ge ns (by omega)
  have ln0 := (s.B.Γ.lip 5 s.B.o (s.B.n - s.B.o) (by omega)).2
  rw [show s.B.o + (s.B.n - s.B.o) = s.B.n by omega, Nat.cast_sub on.le] at ln0
  have tp := s.B.le_top ao le_rfl
  rw [g5] at tp
  have rd : s.B.rr = advance 5 (s.B.Γ.p s.B.n) - s.B.top := by rw [← g5]; rfl
  have rn : ((s.B.rr : ℤ) : ℝ) ≤ (s.B.n : ℝ) - s.B.o := by
    have : s.B.rr ≤ (s.B.n : ℤ) - s.B.o := by omega
    exact_mod_cast this
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = s.V - c.η * ((s.B.rr : ℤ) : ℝ) := ⟨_, rfl⟩
  have XK : 0 ≤ X + K := by have := mul_le_mul_of_nonneg_left rn hη0.le; linarith
  obtain ⟨R, hR1, hR2⟩ : ∃ R : ℕ, (X + K) / c.η ≤ R ∧ (R : ℝ) ≤ (X + K) / c.η + 1 := ⟨⌈(X + K) / c.η⌉₊, Nat.le_ceil _, (Nat.ceil_lt_add_one (div_nonneg XK hη0.le)).le⟩
  have few : (s.B.n : ℤ) - s.B.o - s.B.rr ≤ R := by
    have : (s.B.n : ℝ) - s.B.o - ((s.B.rr : ℤ) : ℝ) ≤ (X + K) / c.η := by rw [le_div_iff₀ hη0]; linarith
    exact_mod_cast this.trans hR1
  have K0 := div_nonneg Rm.K0 hη0.le
  have Rn : (R : ℝ) ≤ c.n / 524288 := by
    have q : X / c.η ≤ c.n / 2097152 := by rw [div_le_iff₀ hη0]; have := d.1; rw [← hX] at this; linarith
    rw [add_div] at hR2
    linarith
  have deep : (s.B.Γ.p s.B.o).2 ≤ -(R : ℤ) := by
    have q := (S (by change s.ph ≤ 5; omega)).2
    rw [dir_g, g5] at q
    have q := Rn.trans q
    change (R : ℝ) ≤ ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) at q
    rw [a5] at q
    have q : (R : ℤ) ≤ -(s.B.Γ.p s.B.o).2 := by exact_mod_cast q
    omega
  have room : 9 + V + w + 3 * R ≤ s.B.rr := by
    have fr := (abs_le.1 (sf.2.1 5)).2
    change ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) ≤ c.n / 2 at fr
    rw [g5] at far
    change c.n ≤ ((advance 5 (s.B.Γ.p s.B.n) : ℤ) : ℝ) at far
    have ln : ((advance 5 (s.B.Γ.p s.B.n) : ℤ) : ℝ) ≤ ((advance 5 (s.B.Γ.p s.B.o) : ℤ) : ℝ) + ((s.B.n : ℝ) - s.B.o) := by exact_mod_cast ln0
    have few' : (s.B.n : ℝ) - s.B.o - ((s.B.rr : ℤ) : ℝ) ≤ R := by exact_mod_cast few
    have fin : ((9 + V + w + 3 * R : ℤ) : ℝ) ≤ ((s.B.rr : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast fin
  obtain ⟨B', z, T₀, ⟨e1, e2, e3, e4, e5, e6, e7⟩, ⟨r1, -, r3⟩, ⟨z1, z2, z3, z4⟩, T9, gT, xT⟩ := Board.line_behind k g5 (by omega) near few deep room
  -- the plan as the law of the line sees it
  have ml := s.mark.low.legal.2 (fun h => ns (m3.1 h)) (by omega)
  rw [m5, m6] at ml
  obtain ⟨q1, q2, q3, -, l, T, N, So, -⟩ := ml
  obtain ⟨l', S', len, -⟩ := Board.cut_sound So (by rw [e1, g5]) e2 e3 e4 e5 e6 e7 r1 z1 (by omega) z4
  have q2' := q2.same e2 (fun i _ => e5 i)
  have lgF : (lawF f c.n).legal 6 s.clock False False False ((f l' T N : ℕ) : ℝ) B' s.tag () := by
    refine ⟨fun h => h.elim False.elim (fun h => absurd h (by norm_num)), fun _ _ => ⟨fun i h1 h2 => ?_, ⟨fun h => absurd h (by norm_num), fun _ h => absurd h (by norm_num), fun _ => q2'.2.2 (by omega)⟩, ⟨fun i h1 h2 j => ?_, fun j => ?_⟩, ⟨False.elim, fun h => h.1⟩, l', T, N, S', rfl⟩⟩
    · rw [e5]; exact q1 i (by omega) (by omega)
    · rw [e4]; exact q3.chain i (by omega) (by omega) j
    · rw [e3, e4]; exact q3.front j
  have F := (L3 ns (by omega)).1
  have lgK : (lawK c K Kf (lawF f c.n) x W).legal 6 s.clock False False False ((f l' T N : ℕ) : ℝ) B' s.tag ⟨lastState (Λ := lawF f c.n) P hη hK s p5 e1 e2 e3 e4 S' () lgF, s.mark.past, s.mark.lost⟩ := by
    refine ⟨fun _ => ⟨rfl, rfl, Iff.rfl, rfl, rfl, rfl, fun _ => ⟨Iff.rfl, Iff.rfl⟩⟩, fun h => h.elim, fun _ _ => ⟨⟨F.foot, F.zero, by rw [e2, e4]; exact F.last, by rw [e2]; exact F.tag, F.step, F.sec, F.size⟩, fun i h1 h2 j => ?_⟩, fun _ h => absurd h (by norm_num), fun _ h => absurd h (by norm_num),
      fun _ _ => ⟨fun i h1 h2 => ⟨?_, fun h => ?_⟩, r1, T₀, T9, gT, xT⟩, fun h => absurd h (by norm_num)⟩
    · rw [e4]; exact (L3 ns (by omega)).2 i (by omega) (by omega) j
    · rw [e4]; exact lawK_left k hW s ns p5 (by omega) (by omega)
    · have := s.tag_le i (by omega) (by omega); omega
  refine ⟨lastState (Λ := lawK c K Kf (lawF f c.n) x W) P hη hK s p5 e1 e2 e3 e4 S' _ lgK, ⟨tn, p5, rfl, fun h => h, e2, e3, fun i _ _ => ⟨e4 i, rfl⟩, ?_, ?_⟩, rfl, rfl, rfl, rfl, e4, e6, T₀, T9, gT, xT⟩
  · change s.B.top ≤ advance 5 (B'.Γ.p B'.n)
    have : B'.rr = advance B'.g (B'.Γ.p B'.n) - B'.top := rfl
    rw [e1, e7] at this
    omega
  · change ((f l' T N : ℕ) : ℝ) ≤ c.K₂ * (1 + (s.V - c.η * ((s.B.rr : ℤ) : ℝ)) + c.K₁)
    rw [← hX]
    have a := P.real_le S'
    rw [← hη] at a
    have u1 : ((l'.length : ℕ) : ℝ) ≤ R + 1 := by
      have : l'.length ≤ R + 1 := by omega
      exact_mod_cast this
    have u2 : (B'.n : ℝ) - B'.o ≤ 9 + V + w + 6 * R := by
      have : (B'.n : ℤ) - B'.o ≤ 9 + V + w + 6 * R := by omega
      exact_mod_cast this
    have u3 := mul_le_mul_of_nonneg_left u1 (by linarith : 0 ≤ 6 * c.η)
    have u4 := mul_le_mul_of_nonneg_left (u2.trans (by linarith : (9 : ℝ) + V + w + 6 * R ≤ 9 + c.K₂ + w + 6 * R)) hη0.le
    have u5 : c.η * R ≤ X + K + c.η := by
      have := mul_le_mul_of_nonneg_left hR2 hη0.le
      rwa [mul_add, mul_div_cancel₀ _ hη0.ne', mul_one] at this
    have u6 := mul_le_mul_of_nonneg_left w2 hη0.le
    have K2 : 0 ≤ c.K₂ := by linarith
    have u7 : 12 * (X + K) ≤ c.K₂ * (X + K) := mul_le_mul_of_nonneg_right (by linarith) XK
    have u8 := mul_le_mul_of_nonneg_left Rm.K₁ K2
    have u9 := mul_nonneg K2 Rm.J
    linarith

/-- **`LastK` holds for every line** (`Fare`), for `K ≥ 14 η`, `K₂ ≥ 27 + w`, `W ≥ w + 6` and large `n`. -/
theorem lastK_f (Rm : Room c K Kf) (P : Fare f η) (hη : c.η = η) (hK : 14 * (η : ℝ) ≤ K) (k : KLine x w) (hW : w + 6 ≤ W) (w2 : 27 + (w : ℝ) ≤ c.K₂) (b1 : K / c.η + 1 ≤ c.n / 1048576) (b2 : 9 + c.K₂ + w ≤ c.n / 4) :
    LastK c K Kf (lawF f c.n) x W ι := by
  intro C s p5 ns tn sf _ S d
  obtain ⟨t, M, -⟩ := lastK_state Rm P hη hK k hW w2 b1 b2 s p5 ns tn sf S d
  exact ⟨{ C with next := fun _ _ => t }, fun _ => M⟩

end KagomeFront
