/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Drift

/-! # Probabilities for whole paths of the walk

`pr N s Q` is the probability of the event `Q` for the sequence of the states at the times `0, ..., N`, if the walk starts in `s`.  It is a finite sum.  Four estimates are all that Section 9 needs:
* `chernoff`, `regular`: except with probability `(N+1)² exp (-θ a)` the cost never rises by more than `a` above its drift, between any two times;
* `tries`: many tries without a success are improbable;
* `decay`: a potential that falls on average by a factor. -/

namespace KagomeFront

open Finset

/-- one unit has finitely many results `i` with probabilities `p s i` -/
structure Coins (S ι : Type*) [Fintype ι] where
  p : S → ι → ℝ
  next : S → ι → S
  p_nonneg : ∀ s i, 0 ≤ p s i
  p_sum : ∀ s, ∑ i, p s i = 1

variable {S ι : Type*} [Fintype ι]

/-- first `s`, then `f` -/
def cons (s : S) (f : ℕ → S) : ℕ → S
  | 0 => s
  | k + 1 => f k

@[simp] theorem cons_zero (s : S) (f : ℕ → S) : cons s f 0 = s := rfl
@[simp] theorem cons_succ (s : S) (f : ℕ → S) (k : ℕ) : cons s f (k + 1) = f k := rfl

namespace Coins

open Classical in
/-- probability of the event `Q` for the states at the times `0, ..., N` (the state stays the same after `N`) -/
noncomputable def pr (w : Coins S ι) : ℕ → S → ((ℕ → S) → Prop) → ℝ
  | 0, s, Q => if Q (fun _ => s) then 1 else 0
  | N + 1, s, Q => ∑ i, w.p s i * pr w N (w.next s i) (fun f => Q (cons s f))

/-- `f` is a possible sequence of states of `N` units from `s` -/
def Path (w : Coins S ι) (N : ℕ) (s : S) (f : ℕ → S) : Prop := f 0 = s ∧ ∀ k, k < N → ∃ i, f (k + 1) = w.next (f k) i

variable (w : Coins S ι)

theorem path_cons {N : ℕ} {s : S} {i : ι} {f : ℕ → S} (h : w.Path N (w.next s i) f) : w.Path (N + 1) s (cons s f) := by
  refine ⟨rfl, fun k hk => ?_⟩
  cases k with
  | zero => exact ⟨i, h.1⟩
  | succ k => exact h.2 k (by omega)

theorem pr_nonneg : ∀ (N : ℕ) (s : S) (Q : (ℕ → S) → Prop), 0 ≤ w.pr N s Q := by
  intro N
  induction N with
  | zero => intro s Q; simp only [pr]; split_ifs <;> norm_num
  | succ N ih => intro s Q; exact sum_nonneg (fun i _ => mul_nonneg (w.p_nonneg s i) (ih _ _))

theorem pr_le_one : ∀ (N : ℕ) (s : S) (Q : (ℕ → S) → Prop), w.pr N s Q ≤ 1 := by
  intro N
  induction N with
  | zero => intro s Q; simp only [pr]; split_ifs <;> norm_num
  | succ N ih =>
    intro s Q
    calc w.pr (N + 1) s Q ≤ ∑ i, w.p s i := sum_le_sum (fun i _ => mul_le_of_le_one_right (w.p_nonneg s i) (ih _ _))
      _ = 1 := w.p_sum s

theorem pr_mono : ∀ (N : ℕ) (s : S) (Q R : (ℕ → S) → Prop), (∀ f, w.Path N s f → Q f → R f) → w.pr N s Q ≤ w.pr N s R := by
  intro N
  induction N with
  | zero =>
    intro s Q R h
    have := h (fun _ => s) ⟨rfl, fun k hk => absurd hk (by omega)⟩
    simp only [pr]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (this h1) h2
    · norm_num
    · exact le_rfl
  | succ N ih =>
    intro s Q R h
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (ih _ _ _ (fun f hf => h _ (w.path_cons hf))) (w.p_nonneg s i))

theorem pr_or : ∀ (N : ℕ) (s : S) (Q R : (ℕ → S) → Prop), w.pr N s (fun f => Q f ∨ R f) ≤ w.pr N s Q + w.pr N s R := by
  intro N
  induction N with
  | zero =>
    intro s Q R
    simp only [pr]
    by_cases h1 : Q (fun _ => s) <;> by_cases h2 : R (fun _ => s) <;> simp [h1, h2]
  | succ N ih =>
    intro s Q R
    simp only [pr]
    rw [← sum_add_distrib]
    refine sum_le_sum (fun i _ => ?_)
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (ih _ _ _) (w.p_nonneg s i)

theorem pr_false (N : ℕ) (s : S) (Q : (ℕ → S) → Prop) (h : ∀ f, w.Path N s f → ¬ Q f) : w.pr N s Q = 0 := by
  refine le_antisymm ?_ (w.pr_nonneg N s Q)
  refine (w.pr_mono N s Q (fun _ => False) (fun f hf hq => h f hf hq)).trans (le_of_eq ?_)
  clear h
  induction N generalizing s Q with
  | zero => simp [pr]
  | succ N ih => simp only [pr]; exact sum_eq_zero (fun i _ => by rw [ih _ Q, mul_zero])

/-- union of finitely many events -/
theorem pr_exists (N : ℕ) (s : S) (Q : ℕ → (ℕ → S) → Prop) (B : ℝ) : ∀ m, (∀ k, k < m → w.pr N s (Q k) ≤ B) →
    w.pr N s (fun f => ∃ k, k < m ∧ Q k f) ≤ m * B := by
  intro m
  induction m with
  | zero => intro _; rw [w.pr_false N s _ (fun f _ ⟨k, hk, _⟩ => absurd hk (by omega))]; simp
  | succ m ih =>
    intro h
    have h1 := w.pr_mono N s (fun f => ∃ k, k < m + 1 ∧ Q k f) (fun f => (∃ k, k < m ∧ Q k f) ∨ Q m f) (by
      rintro f - ⟨k, hk, hq⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h' | rfl
      · exact Or.inl ⟨k, h', hq⟩
      · exact Or.inr hq)
    have h2 := w.pr_or N s (fun f => ∃ k, k < m ∧ Q k f) (Q m)
    have h3 := ih (fun k hk => h k (by omega))
    have h4 := h m (by omega)
    push_cast
    linarith

/-- an event after the time `l` -/
theorem pr_shift (Q : (ℕ → S) → Prop) {B : ℝ} (hB : 0 ≤ B) : ∀ (l N : ℕ), (∀ s, w.pr N s Q ≤ B) →
    ∀ s, w.pr (l + N) s (fun f => Q (fun k => f (l + k))) ≤ B := by
  intro l
  induction l with
  | zero => intro N h s; simpa using h s
  | succ l ih =>
    intro N h s
    rw [show l + 1 + N = (l + N) + 1 by omega]
    simp only [pr]
    calc ∑ i, w.p s i * w.pr (l + N) (w.next s i) (fun f => Q (fun k => cons s f (l + 1 + k)))
        ≤ ∑ i, w.p s i * B := by
          refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (w.p_nonneg s i))
          refine (w.pr_mono _ _ _ _ (fun f _ hq => ?_)).trans (ih N h (w.next s i))
          have e : (fun k => cons s f (l + 1 + k)) = fun k => f (l + k) := by
            funext k; rw [show l + 1 + k = (l + k) + 1 by omega]; rfl
          rw [e] at hq; exact hq
      _ = B := by rw [← sum_mul, w.p_sum, one_mul]

/-- **One interval.**  `V` moves with `E exp (θ (V' - V)) ≤ exp (-θ c)` in the states of the set `Good`. -/
theorem chernoff {θ : ℝ} (hθ : 0 ≤ θ) (V c : S → ℝ) (Good : S → Prop)
    (step : ∀ s, Good s → ∑ i, w.p s i * Real.exp (θ * (V (w.next s i) - V s)) ≤ Real.exp (-(θ * c s))) :
    ∀ (k N : ℕ), k ≤ N → ∀ (s : S) (a : ℝ),
      w.pr N s (fun f => (∀ j, j < k → Good (f j)) ∧ a < V (f k) - V (f 0) + ∑ j ∈ range k, c (f j)) ≤ Real.exp (-(θ * a)) := by
  intro k
  induction k with
  | zero =>
    intro N _ s a
    by_cases ha : a < 0
    · exact (w.pr_le_one _ _ _).trans (Real.one_le_exp (by nlinarith))
    · rw [w.pr_false N s _ (by rintro f - ⟨-, h⟩; simp at h; exact ha h)]; exact (Real.exp_pos _).le
  | succ k ih =>
    intro N hN s a
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    by_cases hs : Good s
    · simp only [pr]
      calc ∑ i, w.p s i * w.pr N (w.next s i) (fun f => (∀ j, j < k + 1 → Good (cons s f j)) ∧
              a < V (cons s f (k + 1)) - V (cons s f 0) + ∑ j ∈ range (k + 1), c (cons s f j))
          ≤ ∑ i, w.p s i * Real.exp (-(θ * (a - (V (w.next s i) - V s) - c s))) := by
            refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ?_ (w.p_nonneg s i))
            refine (w.pr_mono _ _ _ _ (fun f hf hq => ?_)).trans (ih N (by omega) (w.next s i) (a - (V (w.next s i) - V s) - c s))
            obtain ⟨h1, h2⟩ := hq
            refine ⟨fun j hj => h1 (j + 1) (by omega), ?_⟩
            rw [sum_range_succ'] at h2
            simp only [cons_succ, cons_zero] at h2
            rw [hf.1]
            linarith
        _ = Real.exp (-(θ * a)) * Real.exp (θ * c s) * ∑ i, w.p s i * Real.exp (θ * (V (w.next s i) - V s)) := by
            rw [mul_sum]
            refine sum_congr rfl (fun i _ => ?_)
            rw [← Real.exp_add, mul_left_comm, ← Real.exp_add]
            congr 2
            ring
        _ ≤ Real.exp (-(θ * a)) * Real.exp (θ * c s) * Real.exp (-(θ * c s)) := mul_le_mul_of_nonneg_left (step s hs) (by positivity)
        _ = Real.exp (-(θ * a)) := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    · rw [w.pr_false (N + 1) s _ (by rintro f hf ⟨h, -⟩; exact hs (hf.1 ▸ h 0 (by omega)))]
      exact (Real.exp_pos _).le

/-- between any two times `l` and `l + k` with good units only, `V` stays below its drift plus `a` -/
def Regular (V c : S → ℝ) (Good : S → Prop) (a : ℝ) (N : ℕ) (f : ℕ → S) : Prop :=
  ∀ l k, l + k ≤ N → (∀ j, j < k → Good (f (l + j))) → V (f (l + k)) - V (f l) + ∑ j ∈ range k, c (f (l + j)) ≤ a

/-- an event for every window `[l, l + k]` -/
theorem pr_windows (N : ℕ) (s : S) (Q : ℕ → (ℕ → S) → Prop) {B : ℝ} (hB : 0 ≤ B) (h : ∀ k N', k ≤ N' → ∀ s, w.pr N' s (Q k) ≤ B) :
    w.pr N s (fun f => ∃ l k, l + k ≤ N ∧ Q k (fun j => f (l + j))) ≤ (N + 1) * ((N + 1) * B) := by
  have h1 := w.pr_mono N s (fun f => ∃ l k, l + k ≤ N ∧ Q k (fun j => f (l + j)))
    (fun f => ∃ l, l < N + 1 ∧ ∃ k, k < N + 1 ∧ (l + k ≤ N ∧ Q k (fun j => f (l + j))))
    (by rintro f - ⟨l, k, h, h'⟩; exact ⟨l, by omega, k, by omega, h, h'⟩)
  refine h1.trans ?_
  have := w.pr_exists N s (fun l f => ∃ k, k < N + 1 ∧ (l + k ≤ N ∧ Q k (fun j => f (l + j)))) ((N + 1) * B) (N + 1) (by
    intro l hl
    have := w.pr_exists N s (fun k f => l + k ≤ N ∧ Q k (fun j => f (l + j))) B (N + 1) (by
      intro k hk
      by_cases hlk : l + k ≤ N
      · obtain ⟨N', rfl⟩ : ∃ N', N = l + N' := ⟨N - l, by omega⟩
        exact (w.pr_mono _ _ _ _ (fun f _ hq => hq.2)).trans (w.pr_shift (Q k) hB l N' (h k N' (by omega)) s)
      · rw [w.pr_false N s _ (fun f _ hq => hlk hq.1)]; exact hB)
    exact_mod_cast this)
  exact_mod_cast this

theorem regular {θ : ℝ} (hθ : 0 ≤ θ) (V c : S → ℝ) (Good : S → Prop)
    (step : ∀ s, Good s → ∑ i, w.p s i * Real.exp (θ * (V (w.next s i) - V s)) ≤ Real.exp (-(θ * c s))) (a : ℝ) (N : ℕ) (s : S) :
    w.pr N s (fun f => ¬ Regular V c Good a N f) ≤ (N + 1) * ((N + 1) * Real.exp (-(θ * a))) := by
  refine (w.pr_mono N s _ _ ?_).trans (w.pr_windows N s (fun k f => (∀ j, j < k → Good (f j)) ∧ a < V (f k) - V (f 0) + ∑ j ∈ range k, c (f j))
    (Real.exp_pos _).le (fun k N' hk s => w.chernoff hθ V c Good step k N' hk s a))
  intro f _ h
  unfold Regular at h
  push_neg at h
  obtain ⟨l, k, h1, h2, h3⟩ := h
  exact ⟨l, k, h1, h2, h3⟩

open Classical in
/-- probability that the next state lies in `Win` -/
noncomputable def chance (Win : S → Prop) (s : S) : ℝ := ∑ i, if Win (w.next s i) then w.p s i else 0

open Classical in
/-- `1` in a state in which the chance of a success is at least `p`: a try -/
noncomputable def isTry (p : ℝ) (Win : S → Prop) (s : S) : ℕ := if p ≤ w.chance Win s then 1 else 0

theorem isTry_le (p : ℝ) (Win : S → Prop) (s : S) : w.isTry p Win s ≤ 1 := by unfold isTry; split_ifs <;> omega

theorem isTry_of {p : ℝ} {Win : S → Prop} {s : S} (h : p ≤ w.chance Win s) : w.isTry p Win s = 1 := if_pos h

open Classical in
/-- **Tries.**  `m` tries, each with a chance of at least `p`, and no success. -/
theorem tries {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (Win : S → Prop) : ∀ (k N : ℕ), k ≤ N → ∀ (m : ℕ) (s : S),
    w.pr N s (fun f => m ≤ ∑ j ∈ range k, w.isTry p Win (f j) ∧ ∀ j, j < k → ¬ Win (f (j + 1))) ≤ (1 - p) ^ m := by
  intro k
  induction k with
  | zero =>
    intro N _ m s
    cases m with
    | zero => simpa using w.pr_le_one N s _
    | succ m => rw [w.pr_false N s _ (by rintro f - ⟨h, -⟩; simp at h)]; exact pow_nonneg (by linarith) _
  | succ k ih =>
    intro N hN m s
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    have h1p : 0 ≤ 1 - p := by linarith
    -- the rest of the path after the first unit
    have rest : ∀ (m' : ℕ) i, (m' + w.isTry p Win s ≤ m) →
        w.pr N (w.next s i) (fun f => m ≤ ∑ j ∈ range (k + 1), w.isTry p Win (cons s f j) ∧
          ∀ j, j < k + 1 → ¬ Win (cons s f (j + 1))) ≤ if Win (w.next s i) then 0 else (1 - p) ^ m' := by
      intro m' i hm
      split_ifs with hw
      · exact le_of_eq (w.pr_false _ _ _ (by rintro f hf ⟨-, h⟩; exact h 0 (by omega) (by rw [cons_succ, hf.1]; exact hw)))
      · refine (w.pr_mono _ _ _ _ (fun f _ hq => ?_)).trans (ih N (by omega) m' (w.next s i))
        obtain ⟨h1, h2⟩ := hq
        rw [sum_range_succ'] at h1
        simp only [cons_succ, cons_zero] at h1
        exact ⟨by omega, fun j hj => h2 (j + 1) (by omega)⟩
    simp only [pr]
    by_cases hs : p ≤ w.chance Win s
    · cases m with
      | zero =>
        calc _ ≤ ∑ i, w.p s i := sum_le_sum (fun i _ => mul_le_of_le_one_right (w.p_nonneg s i) (w.pr_le_one _ _ _))
          _ = (1 - p) ^ 0 := by rw [w.p_sum, pow_zero]
      | succ m =>
        calc _ ≤ ∑ i, w.p s i * (if Win (w.next s i) then 0 else (1 - p) ^ m) :=
              sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (rest m i (by rw [w.isTry_of hs])) (w.p_nonneg s i))
          _ = (∑ i, w.p s i - w.chance Win s) * (1 - p) ^ m := by
              rw [chance, ← sum_sub_distrib, sum_mul]
              exact sum_congr rfl (fun i _ => by split_ifs <;> ring)
          _ ≤ (1 - p) * (1 - p) ^ m := by rw [w.p_sum]; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h1p _)
          _ = (1 - p) ^ (m + 1) := by ring
    · calc _ ≤ ∑ i, w.p s i * (1 - p) ^ m := by
              refine sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left ((rest m i (by simp [isTry, hs])).trans ?_) (w.p_nonneg s i))
              split_ifs
              · exact pow_nonneg h1p _
              · exact le_rfl
        _ = (1 - p) ^ m := by rw [← sum_mul, w.p_sum, one_mul]

open Classical in
/-- **A potential that falls.**  `Φ ≥ b > 0` in the live states and `E Φ' ≤ ρ Φ` (over the live results): the walk stays alive for `N` units with a probability of at most `ρ ^ N Φ / b`. -/
theorem decay {b ρ : ℝ} (hb : 0 < b) (hρ : 0 ≤ ρ) (Live : S → Prop) (Φ : S → ℝ) (low : ∀ s, Live s → b ≤ Φ s)
    (step : ∀ s, Live s → ∑ i, w.p s i * (if Live (w.next s i) then Φ (w.next s i) else 0) ≤ ρ * Φ s) :
    ∀ (M N : ℕ), M ≤ N → ∀ (s : S), w.pr N s (fun f => ∀ j, j ≤ M → Live (f j)) * b ≤ ρ ^ M * (if Live s then Φ s else 0) := by
  intro M
  induction M with
  | zero =>
    intro N _ s
    by_cases h : Live s
    · simp only [if_pos h, pow_zero, one_mul]
      exact (mul_le_of_le_one_left hb.le (w.pr_le_one _ _ _)).trans (low s h)
    · rw [w.pr_false N s _ (fun f hf hq => h (hf.1 ▸ hq 0 le_rfl))]; simp [h]
  | succ M ih =>
    intro N hN s
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    by_cases h : Live s
    · simp only [pr]
      rw [sum_mul, if_pos h]
      calc ∑ i, w.p s i * w.pr N (w.next s i) (fun f => ∀ j, j ≤ M + 1 → Live (cons s f j)) * b
          ≤ ∑ i, ρ ^ M * (w.p s i * (if Live (w.next s i) then Φ (w.next s i) else 0)) := by
            refine sum_le_sum (fun i _ => ?_)
            have h1 := w.pr_mono N (w.next s i) (fun f => ∀ j, j ≤ M + 1 → Live (cons s f j)) (fun f => ∀ j, j ≤ M → Live (f j))
              (fun f _ hq j hj => hq (j + 1) (by omega))
            have h2 := (mul_le_mul_of_nonneg_right h1 hb.le).trans (ih N (by omega) (w.next s i))
            have h3 := mul_le_mul_of_nonneg_left h2 (w.p_nonneg s i)
            linarith
        _ = ρ ^ M * ∑ i, w.p s i * (if Live (w.next s i) then Φ (w.next s i) else 0) := by rw [mul_sum]
        _ ≤ ρ ^ M * (ρ * Φ s) := mul_le_mul_of_nonneg_left (step s h) (pow_nonneg hρ _)
        _ = ρ ^ (M + 1) * Φ s := by ring
    · rw [w.pr_false (N + 1) s _ (fun f hf hq => h (hf.1 ▸ hq 0 (by omega)))]; simp [h]

end Coins

/-- `exp_moment` for units with results of probability zero -/
theorem exp_moment' {ι : Type*} [Fintype ι] {q J p₀ : ℝ} (hq : 0 < q) (hJ : 0 ≤ J) (hp : 0 < p₀) (hp1 : p₀ ≤ 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ * (2 * ((J + q) / p₀) ^ 2) = q ∧ ∀ (p z : ι → ℝ), (∀ i, p i = 0 ∨ p₀ ≤ p i) → ∑ i, p i = 1 → (∀ i, z i ≤ J) → ∑ i, p i * z i ≤ -q →
      ∑ i, p i * Real.exp (θ * z i) ≤ Real.exp (-(θ * (q / 2))) := by
  classical
  set M : ℝ := (J + q) / p₀ with hM
  have hMp : M * p₀ = J + q := by rw [hM]; field_simp
  have hM0 : 0 < M := by positivity
  have hMJ : J + q ≤ M := by nlinarith
  refine ⟨q / (2 * M ^ 2), by positivity, by field_simp, ?_⟩
  set θ : ℝ := q / (2 * M ^ 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθM : θ * M ^ 2 = q / 2 := by rw [hθ]; field_simp
  have hθM1 : θ * M ≤ 1 := by
    have : θ * M * M ≤ 1 * M := by nlinarith
    exact le_of_mul_le_mul_right this hM0
  intro p z hpi hsum hz hmean
  have hp0 : ∀ i, 0 ≤ p i := fun i => (hpi i).elim (fun h => h.ge) (fun h => hp.le.trans h)
  let Y : ι → ℝ := fun i => max (z i) (-M)
  have hYM : ∀ i, |Y i| ≤ M := fun i => abs_le.mpr ⟨le_max_right _ _, max_le (by linarith [hz i]) (by linarith)⟩
  have hY : ∑ i, p i * Y i ≤ -q := by
    by_cases h : ∀ i, p i = 0 ∨ -M ≤ z i
    · have : ∑ i, p i * Y i = ∑ i, p i * z i := sum_congr rfl (fun i _ => by
        rcases h i with h | h
        · rw [h, zero_mul, zero_mul]
        · simp only [Y]; rw [max_eq_left h])
      rw [this]; exact hmean
    · push_neg at h
      obtain ⟨i₀, hi0, hi⟩ := h
      have e : Y i₀ = -M := max_eq_right hi.le
      have b : ∀ i, p i * Y i ≤ p i * J - (if i = i₀ then p i * (J + M) else 0) := by
        intro i
        split_ifs with h'
        · subst h'; rw [e]; linarith
        · have : Y i ≤ J := max_le (hz i) (by linarith)
          nlinarith [hp0 i]
      calc ∑ i, p i * Y i ≤ ∑ i, (p i * J - (if i = i₀ then p i * (J + M) else 0)) := sum_le_sum (fun i _ => b i)
        _ = J - p i₀ * (J + M) := by rw [sum_sub_distrib, ← sum_mul, hsum]; simp
        _ ≤ -q := by nlinarith [(hpi i₀).resolve_left hi0]
  have h1 : ∀ i, Real.exp (θ * z i) ≤ 1 + θ * Y i + θ ^ 2 * M ^ 2 := by
    intro i
    have a1 : |θ * Y i| ≤ 1 := by
      rw [abs_mul, abs_of_pos hθ0]
      exact (mul_le_mul_of_nonneg_left (hYM i) hθ0.le).trans hθM1
    have a2 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le a1)).2
    have a3 : Real.exp (θ * z i) ≤ Real.exp (θ * Y i) := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_max_left _ _) hθ0.le)
    have a4 : (Y i) ^ 2 ≤ M ^ 2 := sq_le_sq' (abs_le.mp (hYM i)).1 (abs_le.mp (hYM i)).2
    have a5 : (θ * Y i) ^ 2 ≤ θ ^ 2 * M ^ 2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left a4 (sq_nonneg _)
    linarith
  calc ∑ i, p i * Real.exp (θ * z i) ≤ ∑ i, p i * (1 + θ * Y i + θ ^ 2 * M ^ 2) :=
        sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h1 i) (hp0 i))
    _ = (1 + θ ^ 2 * M ^ 2) * ∑ i, p i + θ * ∑ i, p i * Y i := by
        rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl (fun i _ => by ring)
    _ ≤ -(θ * (q / 2)) + 1 := by
        rw [hsum]
        have : θ ^ 2 * M ^ 2 = θ * (q / 2) := by rw [← hθM]; ring
        nlinarith [mul_le_mul_of_nonneg_left hY hθ0.le]
    _ ≤ Real.exp (-(θ * (q / 2))) := Real.add_one_le_exp _

end KagomeFront
