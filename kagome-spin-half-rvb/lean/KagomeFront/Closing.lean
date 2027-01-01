/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Tries

/-! # All steps of Section 9 together, for given numbers

`typical_closes`: on a typical path a circuit closes.  `circuit_bound`: the probability that none closes, for given integers `M, H, H₂, m, m', m₀`. -/

namespace KagomeFront

open Finset

namespace Rule

variable {S ι : Type*} [Fintype ι] {w : Rule S ι} {c : Params} {θ B : ℝ}

/-- the first try that lasts for `m₀` units, or whose phase `g = 0` ends before -/
theorem first_try (hw : w.Lawful c) (tc : TryConst c θ B) (pos : c.Pos) {N m₀ : ℕ} {s : S} {f : ℕ → S} (hs : w.Path N s f) (st : w.start s) {j : ℕ} (hj : j ≤ N)
    (dead : ¬ w.Live c m₀ (f j)) (before : ∀ i, i < j → w.Live c m₀ (f i)) :
    ∃ τ L, τ + L = j ∧ (∃ s', w.Fresh c s' (f τ)) ∧ (av 0 (w.base s) - 2 * c.K₂ * τ ≤ av 0 (w.base (f τ)) ∧ av 0 (w.base (f τ)) ≤ av 0 (w.base s)) ∧
      (∀ l, l ≤ L → w.ph (f (τ + l)) = 0 ∧ ¬ w.start (f (τ + l)) ∧ ¬ w.failed c (f (τ + l))) ∧ (w.turn (f (τ + L)) ∨ m₀ ≤ L ∨ ¬ w.Near c (f (τ + L))) := by
  have hK := pos.K₂
  have inv : ∀ i, i ≤ j → (w.start (f i) ∧ av 0 (w.base s) - 2 * c.K₂ * i ≤ av 0 (w.base (f i)) ∧ av 0 (w.base (f i)) ≤ av 0 (w.base s)) ∨
      ∃ τ L, τ + L = i ∧ (∃ s', w.Fresh c s' (f τ)) ∧ (av 0 (w.base s) - 2 * c.K₂ * τ ≤ av 0 (w.base (f τ)) ∧ av 0 (w.base (f τ)) ≤ av 0 (w.base s)) ∧
        (∀ l, l ≤ L → w.ph (f (τ + l)) = 0 ∧ ¬ w.start (f (τ + l)) ∧ w.base (f (τ + l)) = w.base (f τ) ∧ w.clock (f (τ + l)) = l) ∧ (∀ l, l < L → ¬ w.failed c (f (τ + l))) := by
    intro i
    induction i with
    | zero => intro _; rw [hs.1]; exact Or.inl ⟨st, by simp, le_rfl⟩
    | succ i ih =>
      intro hi
      obtain ⟨r, hr⟩ := hs.2 i (by omega)
      have lv := before i (by omega)
      rcases ih (by omega) with ⟨a1, a2, a3⟩ | ⟨τ, L, rfl, b1, b2, b3, b4⟩
      · rcases (hw.begins _ a1).2.2 r with h | h
        · rw [← hr] at h
          refine Or.inr ⟨i + 1, 0, rfl, ⟨_, h⟩, ⟨?_, ?_⟩, ?_, fun l hl => absurd hl (by omega)⟩
          · rw [h.base]; push_cast; linarith
          · rw [h.base]; exact a3
          · intro l hl
            obtain rfl : l = 0 := by omega
            exact ⟨h.ph, h.start, rfl, h.clock⟩
        · rw [← hr] at h
          refine Or.inl ⟨h.1, ?_, h.2.2.trans a3⟩
          push_cast; linarith [h.2.1]
      · obtain ⟨p1, p2, p3, p4⟩ := b3 L le_rfl
        rcases lv with h | ⟨-, -, h⟩
        · exact absurd h p2
        by_cases hf : w.failed c (f (τ + L))
        · have h := hw.fails _ hf r
          rw [← hr, p3, p4] at h
          refine Or.inl ⟨h.1, ?_, h.2.2.trans b2.2⟩
          have : 0 ≤ c.K₂ * (L : ℝ) := by positivity
          push_cast; linarith [h.2.1, b2.1]
        · obtain ⟨g1, -, g3⟩ := h.resolve_left hf
          have u := (hw.unit _ p1 p2 hf g1 ⟨margin tc pos p1 p2 hf, g3.1, fun _ => g3.2⟩).2 r
          rw [← hr] at u
          refine Or.inr ⟨τ, L + 1, by omega, b1, b2, fun l hl => ?_, fun l hl => ?_⟩
          · rcases Nat.lt_or_ge l (L + 1) with h | h
            · exact b3 l (by omega)
            · obtain rfl : l = L + 1 := by omega
              rw [show τ + (L + 1) = τ + L + 1 by omega]
              exact ⟨u.ph.trans p1, u.start, u.base.trans p3, by rw [u.clock, p4]⟩
          · rcases Nat.lt_or_ge l L with h | h
            · exact b4 l h
            · obtain rfl : l = L := by omega
              exact hf
  rcases inv j le_rfl with ⟨h, -⟩ | ⟨τ, L, e, b1, b2, b3, b4⟩
  · exact absurd (Or.inl h) dead
  · obtain ⟨p1, p2, p3, p4⟩ := b3 L le_rfl
    rw [← e] at dead
    unfold Live at dead
    push_neg at dead
    obtain ⟨d1, d2⟩ := dead.2 p1 p2
    refine ⟨τ, L, e, b1, b2, fun l hl => ⟨(b3 l hl).1, (b3 l hl).2.1, ?_⟩, ?_⟩
    · rcases Nat.lt_or_ge l L with h | h
      · exact b4 l h
      · obtain rfl : l = L := by omega
        exact d1
    · by_cases t : w.turn (f (τ + L))
      · exact Or.inl t
      · by_cases t2 : m₀ ≤ L
        · exact Or.inr (Or.inl t2)
        · exact Or.inr (Or.inr (d2 t (by rw [p4]; omega)))

/-- the first phase of this try -/
theorem first_entry (hw : w.Lawful c) (pos : c.Pos) {f : ℕ → S} {τ : ℕ} {a x : ℝ} {m : ℕ} (sc : c.Scale a m x) (hx : 4 * (c.η * c.K₂) ≤ x) {s' : S} (F : w.Fresh c s' (f τ))
    (nf : ¬ w.failed c (f τ)) (h1 : c.n / 2048 ≤ av 0 (w.base (f τ))) (h2 : av 0 (w.base (f τ)) ≤ c.n / 440) : w.Entry c f τ τ 0 x := by
  obtain ⟨i, i', e, d⟩ := hw.below (f τ) (by rw [F.ph]; omega)
  obtain ⟨t1, t2, -⟩ := below_table i i'
  rw [← e] at t1 t2
  rw [t1] at h1 h2
  have d' := abs_le.mp (d F.ph)
  have f0 := abs_le.mp (F.front 0)
  have f1 := abs_le.mp (F.front (-1))
  rw [t1] at f0
  rw [t2] at f1
  have hη := pos.η
  have hA : w.fA c f ((0 : ℕ) : ℤ) τ = c.η * av (-1) (w.front (f τ)) := by unfold fA; simp
  have hB : w.fB c f ((0 : ℕ) : ℤ) τ = c.η * av 0 (w.front (f τ)) := by unfold fB; simp
  have m1 := mul_le_mul_of_nonneg_left h1 hη.le
  have m2 := mul_le_mul_of_nonneg_left h2 hη.le
  have m3 := mul_le_mul_of_nonneg_left d'.1 hη.le
  have m4 := mul_le_mul_of_nonneg_left d'.2 hη.le
  have m5 := mul_le_mul_of_nonneg_left f0.1 hη.le
  have m6 := mul_le_mul_of_nonneg_left f0.2 hη.le
  have m7 := mul_le_mul_of_nonneg_left f1.1 hη.le
  have m8 := mul_le_mul_of_nonneg_left f1.2 hη.le
  have hn := sc.n
  have hK := sc.K
  have := pos.J; have := pos.K₁; have := pos.K₂; have := pos.K₃; have := sc.one
  refine ⟨⟨le_rfl, F.ph, F.clock, fun j a1 a2 => ?_⟩, F.ph, fun j a1 a2 => absurd a2 (by omega), F.X.trans (by linarith), fun h => ?_, ?_, ?_, ?_, ?_, ?_, fun j a1 a2 => absurd a2 (by omega),
    fun j a1 a2 => absurd a2 (by omega), fun j a1 a2 => absurd a2 (by omega), fun j a1 a2 => ?_, fun j a1 a2 => absurd a2 (by omega)⟩
  · obtain rfl : j = τ := by omega
    exact ⟨F.start, nf⟩
  · have := mul_le_mul_of_nonneg_left (F.late h) hη.le
    rw [hA, hB]; linarith
  · rw [hA]; norm_num; linarith
  · rw [hA]; norm_num; linarith
  · rw [hA, hB]; linarith
  · rw [hA, hB]; linarith
  · simpa using F.far
  · obtain rfl : j = τ := by omega
    refine inside_of (g := ((0 : ℕ) : ℤ)) pos ?_ ?_ ?_
    · rw [hA, abs_le]; constructor <;> linarith
    · rw [hB, abs_le]; constructor <;> linarith
    · rw [hA, hB, abs_le]; constructor <;> linarith

/-- **The base path is not met for `g = 0`**: until the try has lasted for `m₀` units because it has not failed; later because the path is typical. -/
theorem depth_first (hw : w.Lawful c) (tc : TryConst c θ B) (pos : c.Pos) {f : ℕ → S} {a : ℝ} {m m' N : ℕ} (ht : w.Typical c a m m' N f) {τ L m₀ : ℕ} {x : ℝ}
    (E : w.Entry c f τ τ 0 x) (sc : c.Scale a m x) {s' : S} (F : w.Fresh c s' (f τ))
    (nf : ∀ l, l ≤ L → w.ph (f (τ + l)) = 0 ∧ ¬ w.start (f (τ + l)) ∧ ¬ w.failed c (f (τ + l))) (out : w.turn (f (τ + L)) ∨ m₀ ≤ L ∨ ¬ w.Near c (f (τ + L)))
    (hm : 2 * x ≤ c.δ * m₀) : ∀ L', τ + L' ≤ N → w.Runs c f τ L' → w.X c (f (τ + L')) ≤ 2 * x → w.V (f (τ + L')) ≤ w.V (f τ) + a - c.q / 2 * L' →
      w.fB c f ((0 : ℕ) : ℤ) τ - 13 * x ≤ c.η * (av ((0 : ℕ) : ℤ) (w.goal (f (τ + L'))) - w.r (f (τ + L'))) →
      ¬ w.failed c (f (τ + L')) ∧ w.X c (f (τ + L')) + c.J + c.K₁ + c.K₃ < c.η * w.depth (f (τ + L')) := by
  intro L' hL R hX hV _
  obtain ⟨p1, p2⟩ := runs_phase hw ht (by omega) E hL R L' le_rfl
  have key : ¬ w.failed c (f (τ + L')) := by
    rcases Nat.lt_or_ge L L' with h | h
    · have hm0 : m₀ ≤ L := by
        obtain ⟨-, r2, r3, -⟩ := R L h
        rcases out with o | o | o
        · exact absurd o r3
        · exact o
        · exact absurd ⟨r2.2.1, r2.2.2 (by have := (nf L le_rfl).1; omega)⟩ o
      obtain ⟨b1, b2, b3⟩ := runs_base hw ht (by omega) E hL R L' le_rfl
      rw [F.clock, zero_add] at b3
      have hδ : 0 < c.δ := by have := tc.δ; have := mul_pos pos.η tc.c2; linarith
      have hq := pos.q
      have l0 : (0 : ℝ) ≤ c.lam := Nat.cast_nonneg _
      have mL : (m₀ : ℝ) ≤ L' := by exact_mod_cast (by omega : m₀ ≤ L')
      have m1 := mul_le_mul_of_nonneg_left mL hδ.le
      have δq : c.δ ≤ c.q / 8 := by have := tc.δ; have := tc.c2q; linarith
      have L0 : (0 : ℝ) ≤ L' := Nat.cast_nonneg _
      have m2 := mul_le_mul_of_nonneg_right δq L0
      have hη := pos.η
      rintro ⟨-, -, bad | bad⟩
      · rw [b3] at bad
        have : 0 ≤ c.δ * (c.lam : ℝ) := by positivity
        linarith
      · rw [b3] at bad
        have d0 : w.dir (f τ) = 0 := dir_of (g := 0) F.ph (by omega)
        have d1 : w.dir (f (τ + L')) = 0 := dir_of (g := 0) p1 (by omega)
        have p := (abs_nonneg _).trans (hw.plan _ (by omega) p2).2.1
        have fd := mul_le_mul_of_nonneg_left F.depth hη.le
        have e : w.depth (f (τ + L')) = w.depth (f τ) + w.r (f τ) - w.r (f (τ + L')) := by
          unfold depth; rw [d0, d1, b2]; unfold av
          have : advance 0 (w.goal (f (τ + L'))) = advance 0 (w.goal (f τ)) := by simpa using b1
          rw [this]; ring
        have bad' := mul_lt_mul_of_pos_left bad hη
        rw [e] at bad'
        have a2 := mul_le_mul_of_nonneg_right tc.c2q L0
        have a3 := mul_le_mul_of_nonneg_right tc.c2' (mul_nonneg hη.le l0)
        have hK := sc.K
        have := pos.J; have := pos.K₁; have := pos.K₂; have := pos.K₃
        have := sc.a
        have fX := F.X
        unfold X at p fX
        have : 0 ≤ c.η * (c.lam : ℝ) := by positivity
        nlinarith
    · exact (nf L' h).2.2
  exact ⟨key, margin tc pos p1 p2 key⟩

/-- **On a typical path the circuit closes.** -/
theorem typical_closes (hw : w.Lawful c) (tc : TryConst c θ B) (pos : c.Pos) {f : ℕ → S} {a : ℝ} {m m' M N m₀ H H₂ : ℕ} (ht : w.Typical c a m m' N f) (st : w.start (f 0))
    (dead : ∃ j, j ≤ M ∧ ¬ w.Live c m₀ (f j)) {x : ℝ} (hx : 4 * (c.η * c.K₂) ≤ x) (sc : ∀ g, g ≤ 5 → c.Scale a m ((30 + 4 * c.K₂) ^ g * x)) (hm : 2 * x ≤ c.δ * m₀)
    (h1 : c.n / 1024 ≤ av 0 (w.base (f 0))) (h2 : av 0 (w.base (f 0)) ≤ c.n / 440) (hM : 2 * c.K₂ * M ≤ c.n / 2048) (hH : c.η * c.n ≤ c.q / 2 * H)
    (hN : M + 6 * (H + m + 1) + H₂ ≤ N) (c1 : 4 * c.K₂ * ((30 + 4 * c.K₂) ^ 5 * x) + 2 * ((30 + 4 * c.K₂) ^ 5 * x) + c.J * H₂ < c.η * c.n / 2097152) (c2 : c.K₂ * H₂ ≤ c.n / 6)
    (c3 : 4 * c.K₂ * ((30 + 4 * c.K₂) ^ 5 * x) + 2 * ((30 + 4 * c.K₂) ^ 5 * x) + (c.J + c.q / 2) * m' < c.q / 2 * H₂) : ∃ j, j ≤ N ∧ w.ph (f j) = 7 := by
  classical
  obtain ⟨s, hs⟩ := ht.path
  have sc0 : c.Scale a m x := by simpa using sc 0 (by omega)
  have jM := (Nat.find_spec dead).1
  obtain ⟨τ, L, e, ⟨s', fr⟩, ⟨b1, b2⟩, nf, out⟩ := first_try hw tc pos hs (hs.1 ▸ st) (by omega : Nat.find dead ≤ N) (Nat.find_spec dead).2 (fun i hi => by
    have := Nat.find_min dead hi
    push_neg at this
    exact this (by omega))
  rw [← hs.1] at b1 b2
  have hτ : (τ : ℝ) ≤ M := by exact_mod_cast (by omega : τ ≤ M)
  have q1 := mul_le_mul_of_nonneg_left hτ (show 0 ≤ 2 * c.K₂ by have := pos.K₂; positivity)
  have E0 := first_entry hw pos sc0 hx fr (nf 0 (by omega)).2.2 (by linarith) (by linarith)
  have E1 : ∃ k, k ≤ M + 1 * (H + m + 1) ∧ w.Entry c f τ k 1 ((30 + 4 * c.K₂) ^ 1 * x) := by
    obtain ⟨L₁, l1, l2⟩ := phase hw pos ht (by omega) E0 sc0 hH (by omega) (depth_first hw tc pos ht E0 sc0 fr nf out hm)
    refine ⟨τ + L₁ + 1, by omega, ?_⟩
    rw [pow_one]
    exact next_entry hw pos ht (by omega) E0 sc0 (by omega) (by omega) l2
  have E : ∀ g, 1 ≤ g → g ≤ 5 → ∃ k, k ≤ M + g * (H + m + 1) ∧ w.Entry c f τ k g ((30 + 4 * c.K₂) ^ g * x) := by
    intro g g1
    induction g, g1 using Nat.le_induction with
    | base => intro _; exact E1
    | succ g g1 ih =>
      intro g5
      obtain ⟨k, k1, Ek⟩ := ih (by omega)
      have room : (g + 1) * (H + m + 1) ≤ 5 * (H + m + 1) := Nat.mul_le_mul_right _ g5
      have split : (g + 1) * (H + m + 1) = g * (H + m + 1) + (H + m + 1) := by ring
      obtain ⟨L₁, l1, l2⟩ := phase hw pos ht (by omega) Ek (sc g (by omega)) hH (by omega) (depth_large hw pos ht (by omega) Ek (sc g (by omega)) g1)
      refine ⟨k + L₁ + 1, by omega, ?_⟩
      have := next_entry hw pos ht (by omega) Ek (sc g (by omega)) (by omega) (by omega) l2
      rwa [← mul_assoc, ← pow_succ'] at this
  obtain ⟨k, k1, E5⟩ := E 5 (by omega) le_rfl
  obtain ⟨L₁, l1, l2⟩ := phase hw pos ht le_rfl E5 (sc 5 le_rfl) hH (by omega) (depth_large hw pos ht le_rfl E5 (sc 5 le_rfl) (by omega))
  exact closes hw pos ht E5 (sc 5 le_rfl) l2 (H := H₂) (by omega) c1 c2 c3

/-- **The probability that no circuit closes within `N` units**, for given numbers. -/
theorem circuit_bound (hw : w.Lawful c) (tc : TryConst c θ B) (pos : c.Pos) (ps0 : 0 ≤ c.ps) (pc0 : 0 ≤ c.pc) (pc1 : c.pc ≤ 1)
    (mgf : ∀ (p z : ι → ℝ), (∀ i, p i = 0 ∨ c.p₀ ≤ p i) → ∑ i, p i = 1 → (∀ i, z i ≤ c.J) → ∑ i, p i * z i ≤ -c.q → ∑ i, p i * Real.exp (θ * z i) ≤ Real.exp (-(θ * (c.q / 2))))
    {ρ b : ℝ} (r1 : 1 / 2 ≤ ρ) (r2 : 1 - 3 / 4 * c.ps ≤ ρ) (r3 : Real.exp (-(θ * (c.δ / 2))) ≤ ρ) {m₀ : ℕ} (hb : 0 < b) (b1 : b ≤ 1 / 2)
    (b2 : b ≤ B * Real.exp (-(θ * (c.δ * (c.lam + m₀))))) {a : ℝ} {m m' M N H H₂ : ℕ} {s : S} (st : w.start s)
    {x : ℝ} (hx : 4 * (c.η * c.K₂) ≤ x) (sc : ∀ g, g ≤ 5 → c.Scale a m ((30 + 4 * c.K₂) ^ g * x)) (hm : 2 * x ≤ c.δ * m₀)
    (h1 : c.n / 1024 ≤ av 0 (w.base s)) (h2 : av 0 (w.base s) ≤ c.n / 440) (hM : 2 * c.K₂ * M ≤ c.n / 2048) (hH : c.η * c.n ≤ c.q / 2 * H)
    (hN : M + 6 * (H + m + 1) + H₂ ≤ N) (c1 : 4 * c.K₂ * ((30 + 4 * c.K₂) ^ 5 * x) + 2 * ((30 + 4 * c.K₂) ^ 5 * x) + c.J * H₂ < c.η * c.n / 2097152) (c2 : c.K₂ * H₂ ≤ c.n / 6)
    (c3 : 4 * c.K₂ * ((30 + 4 * c.K₂) ^ 5 * x) + 2 * ((30 + 4 * c.K₂) ^ 5 * x) + (c.J + c.q / 2) * m' < c.q / 2 * H₂) :
    w.pr N s (fun f => ∀ j, j ≤ N → w.ph (f j) ≠ 7) ≤ ρ ^ M / b + ((N + 1) * ((N + 1) * Real.exp (-(θ * a))) + ((N + 1) * ((N + 1) * (2 * (1 - c.p₀ ^ 2 / 2) ^ m)) + (N + 1) * ((N + 1) * (1 - c.pc) ^ m'))) := by
  classical
  have hθ := tc.θpos
  have T1 := tries_end hw tc pos ps0 mgf r1 r2 r3 hb b1 b2 (by omega : M ≤ N) st
  have T2 := w.regular hθ.le w.V (w.drop c) (w.Good c) (by
    intro s h
    unfold drop
    by_cases hF : w.Fall c s
    · rw [if_pos hF]; exact mgf (w.p s) (fun i => w.V (w.next s i) - w.V s) hF.1 (w.p_sum s) hF.2.1 hF.2.2
    · rw [if_neg hF]
      have h' := h.resolve_left hF
      calc ∑ i, w.p s i * Real.exp (θ * (w.V (w.next s i) - w.V s)) ≤ ∑ i, w.p s i * Real.exp (-(θ * -c.J)) := by
            refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (w.p_nonneg s i))
            have := mul_le_mul_of_nonneg_left (h' i) hθ.le
            linarith
        _ = Real.exp (-(θ * -c.J)) := by rw [← sum_mul, w.p_sum, one_mul]) a N s
  have p2 : 0 ≤ 1 - c.p₀ ^ 2 / 2 := by nlinarith [pos.p₀, pos.p₁]
  have T3 : w.pr N s (fun f => ∃ l k, l + k ≤ N ∧ (k = m ∧ ∀ j, j < m → w.Two c.p₀ w.turn w.half (f (l + j)) ∧ ¬ w.turn (f (l + (j + 1))))) ≤ (N + 1) * ((N + 1) * (2 * (1 - c.p₀ ^ 2 / 2) ^ m)) :=
    w.pr_windows N s (fun k f => k = m ∧ ∀ j, j < m → w.Two c.p₀ w.turn w.half (f j) ∧ ¬ w.turn (f (j + 1))) (mul_nonneg (by norm_num) (pow_nonneg p2 m)) (fun k N' hk s => by
      by_cases e : k = m
      · refine (w.pr_mono N' s _ _ (fun f _ h => h.2)).trans ((w.tries_two pos.p₀.le pos.p₁ w.turn w.half m N' (by omega) s).trans ?_)
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p2 m)
        split_ifs <;> linarith [pos.p₀]
      · rw [w.pr_false N' s _ (fun f _ h => e h.1)]; exact mul_nonneg (by norm_num) (pow_nonneg p2 m))
  have T4 := w.pr_windows N s (fun k f => m' ≤ ∑ j ∈ range k, w.isTry c.pc (fun t => w.ph t = 7) (f j) ∧ ∀ j, j < k → ¬ w.ph (f (j + 1)) = 7) (pow_nonneg (by linarith) m')
    (fun k N' hk s => w.tries pc0 pc1 (fun t => w.ph t = 7) k N' hk m' s)
  have T1' : w.pr N s (fun f => ∀ j, j ≤ M → w.Live c m₀ (f j)) ≤ ρ ^ M / b := by rw [le_div_iff₀ hb]; exact T1
  refine (w.pr_mono N s _ (fun f => (∀ j, j ≤ M → w.Live c m₀ (f j)) ∨ (¬ Coins.Regular w.V (w.drop c) (w.Good c) a N f ∨
    ((∃ l k, l + k ≤ N ∧ (k = m ∧ ∀ j, j < m → w.Two c.p₀ w.turn w.half (f (l + j)) ∧ ¬ w.turn (f (l + (j + 1))))) ∨
      (∃ l k, l + k ≤ N ∧ (m' ≤ ∑ j ∈ range k, w.isTry c.pc (fun t => w.ph t = 7) (f (l + j)) ∧ ∀ j, j < k → ¬ w.ph (f (l + (j + 1))) = 7))))) ?_).trans ?_
  · intro f hf none
    by_contra bad
    push_neg at bad
    obtain ⟨d1, d2, d3, d4⟩ := bad
    have ty : w.Typical c a m m' N f := by
      refine ⟨⟨s, hf⟩, d2, fun l hl h => ?_, fun l k hk h => ?_⟩
      · obtain ⟨j, j1, j2⟩ := d3 l m hl rfl
        exact (h j j1).2 (j2 (h j j1).1)
      · by_contra hh
        obtain ⟨j, j1, j2⟩ := d4 l k hk (not_lt.mp hh)
        exact h j j1 j2
    obtain ⟨j, j1, j2⟩ := typical_closes hw tc pos ty (hf.1 ▸ st) d1 hx sc hm (hf.1 ▸ h1) (hf.1 ▸ h2) hM hH hN c1 c2 c3
    exact none j j1 j2
  · refine (w.pr_or N s _ _).trans (add_le_add T1' ?_)
    refine (w.pr_or N s _ _).trans (add_le_add T2 ?_)
    exact (w.pr_or N s _ _).trans (add_le_add T3 T4)

end Rule

end KagomeFront
