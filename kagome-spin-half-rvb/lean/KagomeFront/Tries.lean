/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Next

/-! # Step (a): the tries, and the base path for `g = 0`

In a try the level of `X = V - η r` grows with the number `k` of units: `δ (lam + k)`, and the nearest node of the chain has to be at least `c₂ (lam + k)` steps in front of `𝖠`.  A try that breaks one of
the two bounds has failed.  As long as it has not failed, the base path is not met (`margin`).  One potential `Φ` shows that a try that never fails begins early (`tries_end`). -/

namespace KagomeFront

open Finset

namespace Rule

variable {S ι : Type*} [Fintype ι]

/-- the constants of a try: `c₂` and `δ` are small against `q` and `η`, then `lam` is large -/
structure TryConst (c : Params) (θ B : ℝ) : Prop where
  θpos : 0 < θ
  c2 : 0 < c.c₂
  c2' : c.c₂ ≤ 1 / 4
  c2q : c.η * c.c₂ ≤ c.q / 4
  δ : 2 * c.δ = c.η * c.c₂
  Bpos : 0 < B
  Bstep : Real.exp (-(θ * (c.δ / 2))) * (Real.exp (θ * c.K₁) + B) ≤ B
  margin : c.J + c.K₁ + c.K₃ < c.δ * c.lam
  lam : 4 * c.K₁ ≤ c.η * c.lam
  fresh : 8 * (2 * Real.exp (θ * c.K₀) + B) ≤ θ * (c.δ * c.lam)

/-- near `e_0` and far from the target line -/
def Near (w : Rule S ι) (c : Params) (s : S) : Prop := (∀ j, |av j (w.front s)| ≤ c.n / 2) ∧ 9 ≤ w.r s

/-- no try has lasted for `m₀` units yet -/
def Live (w : Rule S ι) (c : Params) (m₀ : ℕ) (s : S) : Prop :=
  w.start s ∨ (w.ph s = 0 ∧ ¬ w.start s ∧ (w.failed c s ∨ (¬ w.turn s ∧ w.clock s < m₀ ∧ w.Near c s)))

/-- the three parts of the potential: the level, later changes of `r`, the drift -/
noncomputable def pot (w : Rule S ι) (c : Params) (θ B : ℝ) (s : S) : ℝ :=
  Real.exp (-(θ * (c.δ * (c.lam + w.clock s) - w.X c s))) + B * Real.exp (-(θ * (c.δ * (c.lam + w.clock s)))) +
    Real.exp (θ * (w.X c s - c.η * w.depth s + c.q / 4 * w.clock s + c.η * c.lam / 2))

open Classical in
noncomputable def Pot (w : Rule S ι) (c : Params) (θ B : ℝ) (s : S) : ℝ := if w.start s then 1 / 2 else w.pot c θ B s

variable {w : Rule S ι} {c : Params} {θ B : ℝ}

/-- a try that has not failed does not meet the base path -/
theorem margin (tc : TryConst c θ B) (pos : c.Pos) {s : S} (h1 : w.ph s = 0) (h2 : ¬ w.start s) (h3 : ¬ w.failed c s) :
    w.X c s + c.J + c.K₁ + c.K₃ < c.η * w.depth s := by
  unfold failed at h3
  push_neg at h3
  obtain ⟨a1, a2⟩ := h3 h1 h2
  have hδ : 0 < c.δ := by have := tc.δ; have := mul_pos pos.η tc.c2; linarith
  have a3 := mul_le_mul_of_nonneg_left a2 pos.η.le
  have a4 : c.η * (c.c₂ * (c.lam + w.clock s)) = 2 * c.δ * (c.lam + w.clock s) := by rw [tc.δ]; ring
  have a5 : 0 ≤ c.δ * (w.clock s : ℝ) := by positivity
  have := tc.margin
  linarith

theorem pot_pos (tc : TryConst c θ B) (s : S) : 0 < w.pot c θ B s := by
  have := tc.Bpos
  unfold pot
  positivity

theorem pot_failed (hw : w.Lawful c) (tc : TryConst c θ B) (pos : c.Pos) {s : S} (h : w.failed c s) : 1 ≤ w.pot c θ B s := by
  obtain ⟨h1, h2, h3⟩ := h
  have hθ := tc.θpos
  have e1 : 0 < Real.exp (-(θ * (c.δ * (c.lam + w.clock s) - w.X c s))) := Real.exp_pos _
  have e2 : 0 < B * Real.exp (-(θ * (c.δ * (c.lam + w.clock s)))) := mul_pos tc.Bpos (Real.exp_pos _)
  have e3 : 0 < Real.exp (θ * (w.X c s - c.η * w.depth s + c.q / 4 * w.clock s + c.η * c.lam / 2)) := Real.exp_pos _
  unfold pot
  rcases h3 with h3 | h3
  · have : 1 ≤ Real.exp (-(θ * (c.δ * (c.lam + w.clock s) - w.X c s))) := Real.one_le_exp (by nlinarith)
    linarith
  · have p := (hw.plan s (by omega) h2).2.1
    have p' := (abs_nonneg _).trans p
    have k0 : (0 : ℝ) ≤ w.clock s := Nat.cast_nonneg _
    have l0 : (0 : ℝ) ≤ c.lam := Nat.cast_nonneg _
    have a1 := mul_le_mul_of_nonneg_left h3.le pos.η.le
    have a2 := mul_le_mul_of_nonneg_right tc.c2q k0
    have a3 := mul_le_mul_of_nonneg_right tc.c2' (mul_nonneg pos.η.le l0)
    have a4 := tc.lam
    have : 0 ≤ w.X c s - c.η * w.depth s + c.q / 4 * w.clock s + c.η * c.lam / 2 := by nlinarith
    have : 1 ≤ Real.exp (θ * (w.X c s - c.η * w.depth s + c.q / 4 * w.clock s + c.η * c.lam / 2)) := Real.one_le_exp (by positivity)
    linarith

theorem pot_fresh (tc : TryConst c θ B) (pos : c.Pos) {s t : S} (h : w.Fresh c s t) : w.pot c θ B t ≤ 1 / 8 := by
  have hθ := tc.θpos
  have hδ : 0 < c.δ := by have := tc.δ; have := mul_pos pos.η tc.c2; linarith
  have l0 : (0 : ℝ) ≤ c.lam := Nat.cast_nonneg _
  have hB := tc.Bpos
  have b1 : w.pot c θ B t ≤ (2 * Real.exp (θ * c.K₀) + B) * Real.exp (-(θ * (c.δ * c.lam))) := by
    unfold pot
    rw [h.clock]
    push_cast
    rw [add_zero, mul_zero, add_zero]
    have a1 : Real.exp (-(θ * (c.δ * c.lam - w.X c t))) ≤ Real.exp (θ * c.K₀) * Real.exp (-(θ * (c.δ * c.lam))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have := mul_le_mul_of_nonneg_left h.X hθ.le
      linarith
    have a2 : Real.exp (θ * (w.X c t - c.η * w.depth t + c.η * c.lam / 2)) ≤ Real.exp (θ * c.K₀) * Real.exp (-(θ * (c.δ * c.lam))) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      have b1 := mul_le_mul_of_nonneg_left h.depth pos.η.le
      have b2 := mul_le_mul_of_nonneg_right tc.c2' (mul_nonneg pos.η.le l0)
      have b3 : 2 * c.δ * c.lam = c.η * c.c₂ * c.lam := by rw [tc.δ]
      have b4 : 0 ≤ c.η * c.lam := mul_nonneg pos.η.le l0
      have b5 : w.X c t - c.η * w.depth t + c.η * c.lam / 2 ≤ c.K₀ - c.δ * c.lam := by
        have := h.X
        nlinarith
      have := mul_le_mul_of_nonneg_left b5 hθ.le
      linarith
    linarith
  have y0 : 0 ≤ θ * (c.δ * c.lam) := by positivity
  have e : Real.exp (-(θ * (c.δ * c.lam))) * (θ * (c.δ * c.lam)) ≤ 1 := by
    have h1 := Real.add_one_le_exp (θ * (c.δ * c.lam))
    have h2 : Real.exp (-(θ * (c.δ * c.lam))) * Real.exp (θ * (c.δ * c.lam)) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 := Real.exp_pos (-(θ * (c.δ * c.lam)))
    nlinarith
  have h3 := Real.exp_pos (-(θ * (c.δ * c.lam)))
  have h4 := mul_le_mul_of_nonneg_left tc.fresh h3.le
  linarith

/-- one unit of a try that goes on -/
theorem pot_step (tc : TryConst c θ B) (pos : c.Pos)
    (mgf : ∀ (p z : ι → ℝ), (∀ i, p i = 0 ∨ c.p₀ ≤ p i) → ∑ i, p i = 1 → (∀ i, z i ≤ c.J) → ∑ i, p i * z i ≤ -c.q → ∑ i, p i * Real.exp (θ * z i) ≤ Real.exp (-(θ * (c.q / 2))))
    {s : S} (h1 : w.ph s = 0) (F : w.Fall c s) (St : ∀ i, w.Stay c s (w.next s i)) :
    ∑ i, w.p s i * w.pot c θ B (w.next s i) ≤ Real.exp (-(θ * (c.δ / 2))) * w.pot c θ B s := by
  have hθ := tc.θpos
  have hδ : 0 < c.δ := by have := tc.δ; have := mul_pos pos.η tc.c2; linarith
  have hq := pos.q
  have δq : c.δ ≤ c.q / 8 := by have := tc.δ; have := tc.c2q; linarith
  set u := Real.exp (-(θ * (c.δ / 2))) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hE := mgf (w.p s) (fun i => w.V (w.next s i) - w.V s) F.1 (w.p_sum s) F.2.1 F.2.2
  set E := ∑ i, w.p s i * Real.exp (θ * (w.V (w.next s i) - w.V s)) with hEdef
  set P1 := Real.exp (-(θ * (c.δ * (c.lam + w.clock s) - w.X c s))) with hP1
  set P0 := Real.exp (-(θ * (c.δ * (c.lam + w.clock s)))) with hP0
  set P3 := Real.exp (θ * (w.X c s - c.η * w.depth s + c.q / 4 * w.clock s + c.η * c.lam / 2)) with hP3
  have p1 : 0 < P1 := Real.exp_pos _
  have p0 : 0 < P0 := Real.exp_pos _
  have p3 : 0 < P3 := Real.exp_pos _
  have uu : Real.exp (-(θ * c.δ)) = u * u := by rw [hu, ← Real.exp_add]; congr 1; ring
  have d0 : w.dir s = 0 := by unfold dir; rw [if_pos (by omega), h1]; rfl
  have one : ∀ i, w.pot c θ B (w.next s i) ≤ P1 * Real.exp (θ * (w.V (w.next s i) - w.V s)) + u * u * P0 * (Real.exp (θ * c.K₁) + B) +
      P3 * Real.exp (θ * (c.q / 4)) * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by
    intro i
    have st := St i
    have d1 : w.dir (w.next s i) = 0 := by unfold dir; rw [if_pos (by rw [st.ph]; omega), st.ph, h1]; rfl
    have line := st.line
    rw [d0] at line
    have ck : ((w.clock (w.next s i) : ℕ) : ℝ) = w.clock s + 1 := by rw [st.clock]; push_cast; ring
    have t2 : Real.exp (-(θ * (c.δ * (c.lam + w.clock (w.next s i))))) = u * u * P0 := by
      rw [← uu, hP0, ← Real.exp_add, ck]; congr 1; ring
    have t3 : Real.exp (θ * (w.X c (w.next s i) - c.η * w.depth (w.next s i) + c.q / 4 * w.clock (w.next s i) + c.η * c.lam / 2)) =
        P3 * Real.exp (θ * (c.q / 4)) * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by
      rw [hP3, ← Real.exp_add, ← Real.exp_add, ck]
      congr 1
      unfold X depth
      rw [d0, d1, st.base]
      unfold av
      rw [line]
      ring
    have t1 : Real.exp (-(θ * (c.δ * (c.lam + w.clock (w.next s i)) - w.X c (w.next s i)))) ≤
        P1 * Real.exp (θ * (w.V (w.next s i) - w.V s)) + u * u * P0 * Real.exp (θ * c.K₁) := by
      by_cases hr : w.r (w.next s i) < w.r s
      · have : Real.exp (-(θ * (c.δ * (c.lam + w.clock (w.next s i)) - w.X c (w.next s i)))) ≤ u * u * P0 * Real.exp (θ * c.K₁) := by
          rw [← t2, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have := mul_le_mul_of_nonneg_left (st.down hr) hθ.le
          linarith
        have : 0 < P1 * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by positivity
        linarith
      · have : Real.exp (-(θ * (c.δ * (c.lam + w.clock (w.next s i)) - w.X c (w.next s i)))) ≤ P1 * Real.exp (θ * (w.V (w.next s i) - w.V s)) := by
          rw [hP1, ← Real.exp_add]; apply Real.exp_le_exp.mpr
          have a1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (not_lt.mp hr) pos.η.le) hθ.le
          have a2 := mul_pos hθ hδ
          unfold X
          rw [ck]
          linarith
        have : 0 < u * u * P0 * Real.exp (θ * c.K₁) := by positivity
        linarith
    unfold pot
    rw [t2, t3]
    linarith
  have q1 : Real.exp (-(θ * (c.q / 2))) ≤ u := Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left δq hθ.le; have := mul_pos hθ hq; linarith)
  have q2 : Real.exp (θ * (c.q / 4)) * Real.exp (-(θ * (c.q / 2))) ≤ u := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by have := mul_le_mul_of_nonneg_left δq hθ.le; have := mul_pos hθ hq; linarith)
  calc ∑ i, w.p s i * w.pot c θ B (w.next s i)
      ≤ ∑ i, w.p s i * (P1 * Real.exp (θ * (w.V (w.next s i) - w.V s)) + u * u * P0 * (Real.exp (θ * c.K₁) + B) +
          P3 * Real.exp (θ * (c.q / 4)) * Real.exp (θ * (w.V (w.next s i) - w.V s))) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (one i) (w.p_nonneg s i))
    _ = P1 * E + P3 * Real.exp (θ * (c.q / 4)) * E + u * u * P0 * (Real.exp (θ * c.K₁) + B) * ∑ i, w.p s i := by
        rw [hEdef, mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)
    _ ≤ u * (P1 + B * P0 + P3) := by
        rw [w.p_sum, mul_one]
        have a1 := mul_le_mul_of_nonneg_left (hE.trans q1) p1.le
        have a2 : P3 * Real.exp (θ * (c.q / 4)) * E ≤ P3 * u := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hE (Real.exp_pos _).le).trans q2) p3.le
        have a3 := mul_le_mul_of_nonneg_left tc.Bstep (mul_pos hu0 p0).le
        linarith

/-- **Step (a).**  No try lasts for `m₀` units within the first `M` units: probability at most `ρ ^ M / b`. -/
theorem tries_end (hw : w.Lawful c) (tc : TryConst c θ B) (pos : c.Pos) (ps0 : 0 ≤ c.ps)
    (mgf : ∀ (p z : ι → ℝ), (∀ i, p i = 0 ∨ c.p₀ ≤ p i) → ∑ i, p i = 1 → (∀ i, z i ≤ c.J) → ∑ i, p i * z i ≤ -c.q → ∑ i, p i * Real.exp (θ * z i) ≤ Real.exp (-(θ * (c.q / 2))))
    {ρ b : ℝ} (r1 : 1 / 2 ≤ ρ) (r2 : 1 - 3 / 4 * c.ps ≤ ρ) (r3 : Real.exp (-(θ * (c.δ / 2))) ≤ ρ) {m₀ : ℕ} (hb : 0 < b) (b1 : b ≤ 1 / 2)
    (b2 : b ≤ B * Real.exp (-(θ * (c.δ * (c.lam + m₀))))) {M N : ℕ} (hM : M ≤ N) {s : S} (hs : w.start s) :
    w.pr N s (fun f => ∀ j, j ≤ M → w.Live c m₀ (f j)) * b ≤ ρ ^ M := by
  classical
  have hδ : 0 < c.δ := by have := tc.δ; have := mul_pos pos.η tc.c2; linarith
  have hB := tc.Bpos
  have hθ := tc.θpos
  have ρ0 : 0 ≤ ρ := by linarith
  have d := w.decay hb ρ0 (w.Live c m₀) (w.Pot c θ B) (by
    intro s h
    unfold Pot
    rcases h with h | ⟨h1, h2, h3⟩
    · rw [if_pos h]; exact b1
    · rw [if_neg h2]
      rcases h3 with h3 | ⟨-, h3, -⟩
      · linarith [pot_failed hw tc pos h3]
      · refine b2.trans ?_
        have e1 : B * Real.exp (-(θ * (c.δ * (c.lam + m₀)))) ≤ B * Real.exp (-(θ * (c.δ * (c.lam + w.clock s)))) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hB.le
          have : ((w.clock s : ℕ) : ℝ) ≤ m₀ := by exact_mod_cast h3.le
          have := mul_le_mul_of_nonneg_left this (mul_pos hθ hδ).le
          linarith
        unfold pot
        have e2 := Real.exp_pos (-(θ * (c.δ * (c.lam + w.clock s) - w.X c s)))
        have e3 := Real.exp_pos (θ * (w.X c s - c.η * w.depth s + c.q / 4 * w.clock s + c.η * c.lam / 2))
        linarith) (by
    intro s h
    have half : ∀ t, w.start t → (if w.Live c m₀ t then w.Pot c θ B t else 0) = 1 / 2 := by
      intro t ht
      have hl : w.Live c m₀ t := Or.inl ht
      rw [if_pos hl]; unfold Pot; rw [if_pos ht]
    rcases h with h | ⟨h1, h2, h3⟩
    · obtain ⟨-, a2, a3⟩ := hw.begins s h
      have e : w.Pot c θ B s = 1 / 2 := by unfold Pot; rw [if_pos h]
      rw [e]
      have key : ∀ i, w.p s i * (if w.Live c m₀ (w.next s i) then w.Pot c θ B (w.next s i) else 0) ≤ w.p s i * (1 / 2) - 3 / 8 * (if ¬ w.start (w.next s i) then w.p s i else 0) := by
        intro i
        have p0 := w.p_nonneg s i
        by_cases hst : w.start (w.next s i)
        · rw [half _ hst, if_neg (not_not.mpr hst)]; linarith
        · have fr := (a3 i).resolve_right (fun h => hst h.1)
          have pf := pot_fresh tc pos fr
          rw [if_pos hst]
          have : (if w.Live c m₀ (w.next s i) then w.Pot c θ B (w.next s i) else 0) ≤ 1 / 8 := by
            split_ifs
            · unfold Pot; rw [if_neg hst]; exact pf
            · norm_num
          have := mul_le_mul_of_nonneg_left this p0
          linarith
      refine (sum_le_sum (fun i _ => key i)).trans ?_
      rw [sum_sub_distrib, ← sum_mul, w.p_sum, ← mul_sum]
      have a2' : c.ps ≤ ∑ i, (if ¬ w.start (w.next s i) then w.p s i else 0) := by
        unfold Coins.chance at a2
        convert a2
      linarith
    · have e : w.Pot c θ B s = w.pot c θ B s := by unfold Pot; rw [if_neg h2]
      rw [e]
      by_cases hf : w.failed c s
      · have : ∑ i, w.p s i * (if w.Live c m₀ (w.next s i) then w.Pot c θ B (w.next s i) else 0) = 1 / 2 := by
          rw [sum_congr rfl (fun i _ => by rw [half _ (hw.fails s hf i).1]), ← sum_mul, w.p_sum, one_mul]
        rw [this]
        have := pot_failed hw tc pos hf
        nlinarith
      · obtain ⟨g1, g2, g3⟩ := h3.resolve_left hf
        obtain ⟨F, St⟩ := hw.unit s h1 h2 hf g1 ⟨margin tc pos h1 h2 hf, g3.1, fun _ => g3.2⟩
        have st := pot_step tc pos mgf h1 F St
        have : ∑ i, w.p s i * (if w.Live c m₀ (w.next s i) then w.Pot c θ B (w.next s i) else 0) ≤ ∑ i, w.p s i * w.pot c θ B (w.next s i) := by
          refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (w.p_nonneg s i))
          split_ifs
          · unfold Pot; rw [if_neg (St i).start]
          · exact (pot_pos tc _).le
        have := mul_le_mul_of_nonneg_right r3 (pot_pos (w := w) tc s).le
        linarith) M N hM s
  refine d.trans ?_
  have hl : w.Live c m₀ s := Or.inl hs
  rw [if_pos hl]
  unfold Pot
  rw [if_pos hs]
  have := pow_nonneg ρ0 M
  linarith

end Rule

end KagomeFront
