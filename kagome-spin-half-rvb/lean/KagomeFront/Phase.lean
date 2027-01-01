/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Rule

/-! # One final direction, on a typical path

No probabilities here: `Typical` lists what is asked of the path, the rest is a deterministic argument up to the first failure.
`A = η (advance g - 1)` and `B = η (advance g)` of the front.  At the beginning of the phase `B ≈ A / 2`; `A` does not rise, `B` rises at the rate `q / 2`; at `B = 2 A` the tangent has
turned by 60 degrees.  So `A` (the distance from `e_0`, up to a constant) changes by a factor between `1/2` and `2`: this is the integral of the tangent function in step (b). -/

namespace KagomeFront

open Finset

namespace Rule

variable {S ι : Type*} [Fintype ι]

open Classical in
/-- drift per unit -/
noncomputable def drop (w : Rule S ι) (c : Params) (s : S) : ℝ := if w.Fall c s then c.q / 2 else -c.J

open Classical in
/-- `1` in a state in which the final direction is due to be raised -/
noncomputable def due (w : Rule S ι) (s : S) : ℕ := if w.late s then 1 else 0

def Good (w : Rule S ι) (c : Params) (s : S) : Prop := w.Fall c s ∨ ∀ i, w.V (w.next s i) - w.V s ≤ c.J

/-- the good event: the cost never rises by more than `a` above its drift; of `m` states in a row in which the final direction is due to be raised (after one unit or two) one raises it; of `m'` tries to close the circuit one succeeds -/
structure Typical (w : Rule S ι) (c : Params) (a : ℝ) (m m' N : ℕ) (f : ℕ → S) : Prop where
  path : ∃ s, w.Path N s f
  regular : Coins.Regular w.V (w.drop c) (w.Good c) a N f
  turns : ∀ l, l + m ≤ N → ¬ ∀ j, j < m → w.Two c.p₀ w.turn w.half (f (l + j)) ∧ ¬ w.turn (f (l + (j + 1)))
  closes : ∀ l k, l + k ≤ N → (∀ j, j < k → ¬ w.ph (f (l + (j + 1))) = 7) → ∑ j ∈ range k, w.isTry c.pc (fun t => w.ph t = 7) (f (l + j)) < m'

/-- signs of the constants -/
structure _root_.KagomeFront.Params.Pos (c : Params) : Prop where
  q : 0 < c.q
  J : 0 ≤ c.J
  p₀ : 0 < c.p₀
  p₁ : c.p₀ ≤ 1
  η : 0 < c.η
  K₁ : 0 ≤ c.K₁
  K₃ : 0 ≤ c.K₃
  K₀ : 0 ≤ c.K₀
  K₂ : 0 ≤ c.K₂

/-- `x` is larger than all constants and than the fluctuations `a`, `m`, and much smaller than `n` -/
structure _root_.KagomeFront.Params.Scale (c : Params) (a : ℝ) (m : ℕ) (x : ℝ) : Prop where
  one : 1 ≤ x
  a0 : 0 ≤ a
  a : a ≤ x
  K : c.J + c.K₁ + c.K₃ + c.K₀ + c.K₂ ≤ x
  m1 : c.η * c.K₂ * (m + 1) ≤ x
  m2 : 2 * c.η * (m + 1) ≤ x
  e : 8 * c.η ≤ x
  n : 4194304 * x ≤ c.η * c.n

/-- `η` times the advances `g - 1` and `g` of the front at the time `j` -/
noncomputable def fA (w : Rule S ι) (c : Params) (f : ℕ → S) (g : ℤ) (j : ℕ) : ℝ := c.η * av (g - 1) (w.front (f j))
noncomputable def fB (w : Rule S ι) (c : Params) (f : ℕ → S) (g : ℤ) (j : ℕ) : ℝ := c.η * av g (w.front (f j))

/-- the state of the walk when the final direction `g` is fixed, at the time `k`; the try began at the time `τ` -/
structure Entry (w : Rule S ι) (c : Params) (f : ℕ → S) (τ k g : ℕ) (x : ℝ) : Prop where
  began : w.Began c f τ k
  ph : w.ph (f k) = g
  phs : ∀ j, τ ≤ j → j < k → w.ph (f j) < g
  X : w.X c (f k) ≤ x
  late : w.late (f k) → 2 * w.fA c f g k ≤ w.fB c f g k + x
  lo : c.η * c.n / (1024 * 2 ^ g) - x ≤ w.fA c f g k
  up : w.fA c f g k ≤ c.η * c.n / 220 * 2 ^ g + x
  half : w.fA c f g k ≤ 2 * w.fB c f g k + x
  top : w.fB c f g k ≤ w.fA c f g k + x
  far : c.n ≤ av g (w.goal (f k))
  old1 : ∀ j, τ ≤ j → j < k → w.ph (f j) + 1 = g → c.η * c.n / 131072 ≤ w.fA c f g j ∧ w.fB c f g j ≤ w.fB c f g k + x ∧ w.fB c f (g + 1) j ≤ w.fB c f (g + 1) k + x
  old2 : ∀ j, τ ≤ j → j < k → w.ph (f j) + 2 = g ∨ w.ph (f j) + 3 = g → w.fB c f g j ≤ x
  old3 : ∀ j, τ ≤ j → j < k → w.ph (f j) + 2 = g → w.fB c f (g + 1) j ≤ x
  inside : ∀ j, τ ≤ j → j ≤ k → ∀ i, |av i (w.front (f j))| ≤ c.n / 3
  sect : ∀ j, τ ≤ j → j < k → w.Sector c (f j)

/-- units with a safe state and a front in its sector -/
def Runs (w : Rule S ι) (c : Params) (f : ℕ → S) (k L : ℕ) : Prop := ∀ l, l < L → ¬ w.failed c (f (k + l)) ∧ w.safe c (f (k + l)) ∧ ¬ w.turn (f (k + l)) ∧ w.Sector c (f (k + l))

/-- the phase at its end, `L` units after its beginning -/
structure Ended (w : Rule S ι) (c : Params) (f : ℕ → S) (k g L : ℕ) (x : ℝ) : Prop where
  ph : ∀ l, l ≤ L → w.ph (f (k + l)) = g ∧ ¬ w.start (f (k + l)) ∧ ¬ w.failed c (f (k + l))
  turn : w.turn (f (k + L))
  safe : w.safe c (f (k + L))
  X : w.X c (f (k + L)) ≤ 2 * x
  A1 : ∀ l, l ≤ L → c.η * c.n / 131072 - 8 * x ≤ w.fA c f g (k + l)
  A2 : ∀ l, l ≤ L → w.fA c f g (k + l) ≤ w.fA c f g k + 6 * x
  A3 : ∀ l, l ≤ L → w.fA c f g (k + L) ≤ w.fA c f g (k + l) + 6 * x
  B1 : ∀ l, l ≤ L → w.fB c f g k - 10 * x ≤ w.fB c f g (k + l)
  B2 : ∀ l, l ≤ L → w.fB c f g (k + l) ≤ 2 * w.fA c f g k + 19 * x
  B3 : ∀ l, l ≤ L → w.fB c f g (k + l) ≤ w.fB c f g (k + L) + 10 * x
  fin : 2 * w.fA c f g (k + L) ≤ w.fB c f g (k + L) + 23 * x
  low : w.fB c f g k - 13 * x ≤ c.η * (av g (w.goal (f (k + L))) - w.r (f (k + L)))
  inside : ∀ l, l ≤ L → ∀ i, |av i (w.front (f (k + l)))| ≤ c.n / 3 - c.K₂
  sect : ∀ l, l ≤ L → w.Sector c (f (k + l))

variable {w : Rule S ι} {c : Params}

theorem dir_of {s : S} {g : ℕ} (h : w.ph s = g) (hg : g ≤ 5) : w.dir s = g := by unfold dir; rw [if_pos (by omega), h]

/-- from the two advances and their difference to all six -/
theorem inside_of (pos : c.Pos) {f : ℕ → S} {g : ℤ} {j : ℕ} {M : ℝ} (h1 : |w.fA c f g j| ≤ c.η * M) (h2 : |w.fB c f g j| ≤ c.η * M)
    (h3 : |w.fB c f g j - w.fA c f g j| ≤ c.η * M) (i : ℤ) : |av i (w.front (f j))| ≤ M := by
  have e : ∀ y : ℝ, |c.η * y| ≤ c.η * M → |y| ≤ M := by
    intro y hy
    rw [abs_mul, abs_of_pos pos.η] at hy
    exact le_of_mul_le_mul_left hy pos.η
  refine av_all (g := g) (e _ h1) (e _ h2) (e _ ?_) i
  rw [mul_sub]; exact h3

section

variable (hw : w.Lawful c) (pos : c.Pos) {f : ℕ → S} {a : ℝ} {m m' N : ℕ} (ht : w.Typical c a m m' N f) {τ k g : ℕ} {x : ℝ} (hg : g ≤ 5)
  (E : w.Entry c f τ k g x) (sc : c.Scale a m x)

include hw ht hg E

omit hw ht hg in
theorem runs_tame {L : ℕ} (R : w.Runs c f k L) : ∀ l, l < L → w.Tame c f τ (k + l) := by
  intro l hl
  refine ⟨fun j h1 h2 => ?_, fun _ h => absurd h (R l hl).2.2.1⟩
  rcases Nat.lt_or_ge j k with h | h
  · exact E.sect j h1 h
  · obtain ⟨l', rfl⟩ : ∃ l', j = k + l' := ⟨j - k, by omega⟩
    exact (R l' (by omega)).2.2.2

theorem runs_all {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l ≤ L → ∀ l', l' ≤ l → w.ph (f (k + l')) = g ∧ ¬ w.start (f (k + l')) := by
  intro l
  induction l with
  | zero =>
    intro _ l' h
    obtain rfl : l' = 0 := by omega
    exact ⟨E.ph, (E.began.2.2.2 k E.began.1 le_rfl).1⟩
  | succ l ih =>
    intro hl l' hl'
    rcases Nat.lt_or_ge l' (l + 1) with h | h
    · exact ih (by omega) l' (by omega)
    · obtain rfl : l' = l + 1 := by omega
      obtain ⟨h1, h2⟩ := ih (by omega) l le_rfl
      obtain ⟨r1, r2, r3, r4⟩ := R l (by omega)
      obtain ⟨s, hs⟩ := ht.path
      obtain ⟨i, hi⟩ := hs.2 (k + l) (by omega)
      obtain ⟨b1, b2, b3, b4⟩ := E.began
      have bg : w.Began c f τ (k + l) := by
        refine ⟨by omega, b2, b3, fun j a1 a2 => ?_⟩
        rcases Nat.lt_or_ge j k with h' | h'
        · exact b4 j a1 h'.le
        · obtain ⟨l'', rfl⟩ : ∃ l'', j = k + l'' := ⟨j - k, by omega⟩
          exact ⟨(ih (by omega) l'' (by omega)).2, (R l'' (by omega)).1⟩
      have st := (hw.unitAt hs (by omega) bg (runs_tame E R l (by omega)) (by omega) r3 r2).2 i
      rw [show k + (l + 1) = k + l + 1 by omega, hi]
      exact ⟨st.ph.trans h1, st.start⟩

theorem runs_phase {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l ≤ L → w.ph (f (k + l)) = g ∧ ¬ w.start (f (k + l)) :=
  fun l hl => runs_all hw ht hg E hL R l hl l le_rfl

theorem runs_began {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l < L → w.Began c f τ (k + l) := by
  intro l hl
  obtain ⟨b1, b2, b3, b4⟩ := E.began
  refine ⟨by omega, b2, b3, fun j h1 h2 => ?_⟩
  rcases Nat.lt_or_ge k j with h | h
  · obtain ⟨l', rfl⟩ : ∃ l', j = k + l' := ⟨j - k, by omega⟩
    exact ⟨(runs_phase hw ht hg E hL R l' (by omega)).2, (R l' (by omega)).1⟩
  · exact b4 j h1 h

theorem runs_unit {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l < L → w.Fall c (f (k + l)) ∧ w.Stay c (f (k + l)) (f (k + (l + 1))) := by
  intro l hl
  have h1 := (runs_phase hw ht hg E hL R l hl.le).1
  obtain ⟨r1, r2, r3, -⟩ := R l hl
  obtain ⟨s, hs⟩ := ht.path
  obtain ⟨i, hi⟩ := hs.2 (k + l) (by omega)
  have st := hw.unitAt hs (by omega) (runs_began hw ht hg E hL R l hl) (runs_tame E R l hl) (by omega) r3 r2
  rw [show k + (l + 1) = k + l + 1 by omega, hi]
  exact ⟨st.1, st.2 i⟩

theorem runs_base {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l ≤ L → advance g (w.goal (f (k + l))) = advance g (w.goal (f k)) ∧ w.base (f (k + l)) = w.base (f k) ∧
    w.clock (f (k + l)) = w.clock (f k) + l := by
  intro l
  induction l with
  | zero => intro _; exact ⟨rfl, rfl, rfl⟩
  | succ l ih =>
    intro hl
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have st := (runs_unit hw ht hg E hL R l (by omega)).2
    have d := dir_of (runs_phase hw ht hg E hL R l (by omega)).1 hg
    have l1 := st.line
    rw [d] at l1
    exact ⟨l1.trans h1, st.base.trans h2, by rw [st.clock, h3]; omega⟩

include pos sc

/-- the real numbers of the phase -/
theorem runs_segment {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) :
    (∀ l, l ≤ L → w.X c (f (k + l)) ≤ 2 * x) ∧ (∀ l j, l + j ≤ L → w.fA c f g (k + (l + j)) ≤ w.fA c f g (k + l) + 6 * x) ∧
    (∀ l j, l + j ≤ L → w.fB c f g (k + l) - 10 * x + c.q / 2 * j ≤ w.fB c f g (k + (l + j))) ∧
    (∀ l, l ≤ L → |c.η * av g (w.goal (f k)) - w.fB c f g (k + l) - c.η * w.r (f (k + l))| ≤ 3 * x) ∧
    (∀ l, l < L → c.η * w.r (f (k + l)) - 2 * c.η ≤ c.η * w.r (f (k + (l + 1)))) ∧
    (∀ l, l ≤ L → w.V (f (k + l)) ≤ w.V (f k) + a - c.q / 2 * l) := by
  have hK := sc.K
  have hJ := pos.J; have hK1 := pos.K₁; have hK2 := pos.K₂; have hK3 := pos.K₃; have hK0 := pos.K₀
  have ph := runs_phase hw ht hg E hL R
  have un := runs_unit hw ht hg E hL R
  have ba := runs_base hw ht hg E hL R
  have d : ∀ l, l ≤ L → w.dir (f (k + l)) = g := fun l hl => dir_of (ph l hl).1 hg
  have reg : ∀ l j, l + j ≤ L → w.V (f (k + (l + j))) ≤ w.V (f (k + l)) + a - c.q / 2 * j := by
    intro l j hlj
    have h := ht.regular (k + l) j (by omega) (fun i hi => Or.inl (by have := (un (l + i) (by omega)).1; rwa [← add_assoc] at this))
    have e : ∑ i ∈ range j, w.drop c (f (k + l + i)) = j * (c.q / 2) := by
      rw [sum_congr rfl (fun i hi => ?_), sum_const, card_range, nsmul_eq_mul]
      have := (un (l + i) (by have := mem_range.mp hi; omega)).1
      rw [← add_assoc] at this
      exact if_pos this
    rw [e, add_assoc] at h
    linarith
  have plan : ∀ l, l ≤ L → |c.η * av g (w.goal (f k)) - w.fB c f g (k + l) - c.η * w.r (f (k + l))| ≤ w.V (f (k + l)) - c.η * w.r (f (k + l)) + c.K₁ ∧
      |c.η * av ((g : ℤ) - 1) (w.goal (f (k + l))) - w.fA c f g (k + l)| ≤ w.V (f (k + l)) - c.η * w.r (f (k + l)) + c.K₁ := by
    intro l hl
    obtain ⟨-, h1, h2⟩ := hw.plan (f (k + l)) (by have := (ph l hl).1; omega) (ph l hl).2
    rw [d l hl] at h1 h2
    have e : av g (w.goal (f (k + l))) = av g (w.goal (f k)) := by unfold av; rw [(ba l hl).1]
    rw [e] at h1
    unfold fA fB
    unfold X at h1 h2
    constructor
    · convert h1 using 2; ring
    · convert h2 using 2; ring
  have seg := segment (v := fun l => w.V (f (k + l))) (R := fun l => c.η * w.r (f (k + l))) (A := fun l => w.fA c f g (k + l)) (B := fun l => w.fB c f g (k + l))
    (EA := fun l => c.η * av ((g : ℤ) - 1) (w.goal (f (k + l)))) (T := c.η * av g (w.goal (f k))) (K₁ := c.K₁) (a := a) (q := c.q) (d := 2 * c.η) (x₀ := x) (L := L)
    hK1 (by linarith) sc.a (by linarith [pos.η]) E.X
    (by
      intro l hl h
      have st := (un l hl).2
      exact st.down (lt_of_mul_lt_mul_left h pos.η.le))
    (by
      intro l hl
      have st := (un l hl).2.left
      rw [d l hl.le, advance_opp, advance_opp] at st
      exact mul_le_mul_of_nonneg_left (Int.cast_le.mpr (by omega)) pos.η.le)
    (by
      intro l hl
      have := mul_le_mul_of_nonneg_left (un l hl).2.two pos.η.le
      change c.η * w.r (f (k + l)) - 2 * c.η ≤ _
      linarith)
    reg pos.q.le plan
  obtain ⟨s1, s2, s3, -⟩ := seg
  refine ⟨s1, s2, s3, fun l hl => ?_, fun l hl => ?_, fun l hl => ?_⟩
  · have := (plan l hl).1
    have h2 : w.V (f (k + l)) - c.η * w.r (f (k + l)) ≤ 2 * x := s1 l hl
    linarith
  · have := mul_le_mul_of_nonneg_left (un l hl).2.two pos.η.le
    linarith
  · have := reg 0 l (by omega)
    simpa using this

/-- the number of units after the moment in which the final direction is due to be raised: at most `m`, since `late` stays and each of these states is one of `Two` -/
theorem runs_tries {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l ≤ L → ∑ j ∈ range l, w.due (f (k + j)) ≤ m := by
  intro l hl
  have un := runs_unit hw ht hg E hL R
  have ph := runs_phase hw ht hg E hL R
  obtain ⟨s, hs⟩ := ht.path
  have two : ∀ i, i < L → w.late (f (k + i)) → w.Two c.p₀ w.turn w.half (f (k + i)) := fun i hi lt =>
    hw.raise N s f hs τ _ (by omega) (runs_began hw ht hg E hL R i hi) (runs_tame E R i hi) (by have := (ph i hi.le).1; omega) (R i hi).2.2.1 (R i hi).2.1 lt
  have key : ∀ l, l ≤ L → ∑ j ∈ range l, w.due (f (k + j)) = 0 ∨ ∃ l₀, l₀ + ∑ j ∈ range l, w.due (f (k + j)) = l ∧ l₀ < l ∧ ∀ i, l₀ ≤ i → i < l → w.late (f (k + i)) := by
    intro l
    induction l with
    | zero => intro _; left; simp
    | succ l ih =>
      intro h
      rw [sum_range_succ]
      by_cases lt : w.late (f (k + l))
      · right
        rw [show w.due (f (k + l)) = 1 from if_pos lt]
        rcases ih (by omega) with e | ⟨l₀, e1, e2, e3⟩
        · exact ⟨l, by rw [e], by omega, fun i i1 i2 => by rwa [show i = l by omega]⟩
        · refine ⟨l₀, by omega, by omega, fun i i1 i2 => ?_⟩
          rcases Nat.lt_or_ge i l with q | q
          · exact e3 i i1 q
          · rwa [show i = l by omega]
      · rw [show w.due (f (k + l)) = 0 from if_neg lt, add_zero]
        rcases ih (by omega) with e | ⟨l₀, e1, e2, e3⟩
        · exact Or.inl e
        · refine absurd ?_ lt
          have := (un (l - 1) (by omega)).2.late' (e3 (l - 1) (by omega) (by omega))
          rwa [show l - 1 + 1 = l by omega] at this
  rcases key l hl with e | ⟨l₀, e1, e2, e3⟩
  · omega
  · by_contra hh
    refine ht.turns (k + l₀) (by omega) (fun j hj => ⟨?_, ?_⟩)
    · rw [show k + l₀ + j = k + (l₀ + j) by omega]; exact two _ (by omega) (e3 _ (by omega) (by omega))
    · rw [show k + l₀ + (j + 1) = k + (l₀ + (j + 1)) by omega]; exact (R _ (by omega)).2.2.1

theorem size_facts : 126 * x ≤ w.fA c f g k ∧ 60 * x ≤ w.fB c f g k ∧ 2 * w.fA c f g k ≤ c.η * c.n * (64 / 220) + 2 * x ∧ c.η * c.n / 32768 ≤ w.fA c f g k + x := by
  have h1 := E.lo
  have h2 := E.up
  have h3 := E.half
  have hn := sc.n
  have hx : 0 ≤ x := by linarith [sc.one]
  have hy : 0 ≤ c.η * c.n := by linarith
  have p1 : (2 : ℝ) ^ g ≤ 32 := by
    calc (2 : ℝ) ^ g ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) hg
      _ = 32 := by norm_num
  have p2 : c.η * c.n / 32768 ≤ c.η * c.n / (1024 * 2 ^ g) := by
    apply div_le_div_of_nonneg_left hy (by positivity)
    linarith
  have p3 : c.η * c.n / 220 * 2 ^ g ≤ c.η * c.n / 220 * 32 := mul_le_mul_of_nonneg_left p1 (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

omit hw pos ht hg E sc in
/-- the sector in terms of `A` and `B` -/
theorem sector_of (hη : 0 < c.η) (hg : g ≤ 5) {j : ℕ} (p : w.ph (f j) = g) (h1 : c.η * c.n / 524288 ≤ w.fA c f g j) (h2 : c.η * c.n / 524288 ≤ w.fB c f g j) : w.Sector c (f j) := by
  intro _
  rw [dir_of p hg]
  unfold fA at h1
  unfold fB at h2
  constructor <;> refine le_of_mul_le_mul_left ?_ hη <;> linarith

/-- lower bound of `A` and upper bound of `B`: the front does not jump far -/
theorem runs_low {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l ≤ L →
    (c.η * c.n / 131072 - 7 * x - c.η * c.K₂ * ((∑ j ∈ range l, w.due (f (k + j)) : ℕ) + 1) ≤ w.fA c f g (k + l) ∧
    c.η * av g (w.goal (f k)) - c.η * w.r (f (k + l)) ≤ 2 * w.fA c f g k + 15 * x + 2 * c.η * ((∑ j ∈ range l, w.due (f (k + j)) : ℕ) + 1)) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := runs_segment hw pos ht hg E sc hL R
  obtain ⟨z1, z2, z3, z4⟩ := size_facts hw pos ht hg E sc
  have hx : 0 ≤ x := by linarith [sc.one]
  have hn := sc.n
  have z5 := E.half
  have hη := pos.η
  have hK2 := pos.K₂
  have hq := pos.q
  have ph := runs_phase hw ht hg E hL R
  have K2x : c.η * c.K₂ ≤ x := by
    have := sc.m1
    have : 0 ≤ c.η * c.K₂ * (m : ℝ) := by positivity
    linarith
  -- a state that is not late
  have notlate : ∀ l, l ≤ L → ¬ w.late (f (k + l)) → c.η * c.n / 131072 - 6 * x ≤ w.fA c f g (k + l) ∧ c.η * av g (w.goal (f k)) - c.η * w.r (f (k + l)) ≤ 2 * w.fA c f g k + 15 * x := by
    intro l hl h
    have h1 : ¬ 2 * av ((g : ℤ) - 1) (w.front (f (k + l))) ≤ av g (w.front (f (k + l))) := by
      intro h2
      refine h (hw.late _ (by have := (ph l hl).1; omega) (ph l hl).2 ?_)
      rw [dir_of (ph l hl).1 hg]; exact h2
    have h2 : w.fB c f g (k + l) ≤ 2 * w.fA c f g (k + l) := by
      unfold fA fB
      have := mul_le_mul_of_nonneg_left (not_le.mp h1).le hη.le
      linarith
    have h3 := s3 0 l (by omega)
    have h4 := s2 0 l (by omega)
    have h5 := abs_le.mp (s4 l hl)
    simp only [add_zero, zero_add] at h3 h4
    have : 0 ≤ c.q / 2 * (l : ℝ) := by positivity
    constructor <;> linarith [h5.1, h5.2]
  have tries : ∀ l, l < L → w.late (f (k + l)) → w.due (f (k + l)) = 1 := fun l _ hl => if_pos hl
  intro l
  induction l using Nat.strong_induction_on with
  | _ l ih =>
  intro hl
  have cnt : (0 : ℝ) ≤ (∑ j ∈ range l, w.due (f (k + j)) : ℕ) := Nat.cast_nonneg _
  by_cases h : w.late (f (k + l))
  · cases l with
    | zero =>
      have h1 := E.top
      have h5 := abs_le.mp (s4 0 (by omega))
      simp only [add_zero] at h5 ⊢
      simp only [range_zero, sum_empty, Nat.cast_zero, zero_add, mul_one]
      have : 0 ≤ c.η * c.K₂ := by positivity
      constructor <;> linarith [h5.1, h5.2]
    | succ l =>
      obtain ⟨i1, i2⟩ := ih l (by omega) (by omega)
      set T := ∑ j ∈ range l, w.due (f (k + j)) with hT
      have eT : ∑ j ∈ range (l + 1), w.due (f (k + j)) = T + w.due (f (k + l)) := by rw [sum_range_succ]
      constructor
      · -- the front comes from an older front
        obtain ⟨s, hs⟩ := ht.path
        have hl' : l < L := by omega
        obtain ⟨j, ⟨o1, o2, o3⟩, o4⟩ := hw.jump N s f hs τ (k + l) (by omega) (runs_began hw ht hg E hL R l hl') (runs_tame E R l hl') (by have := (ph l hl'.le).1; omega)
          (fun h => (R l hl').2.2.1 h.2) (R l hl').2.1 (by have := (ph (l + 1) hl).1; rw [← add_assoc] at this; omega)
        rw [dir_of (ph l hl'.le).1 hg] at o3
        have dA := abs_le.mp (o4 ((g : ℤ) - 1))
        have dB := abs_le.mp (o4 g)
        have dA' : w.fA c f g j - c.η * c.K₂ ≤ w.fA c f g (k + (l + 1)) := by
          unfold fA; have := mul_le_mul_of_nonneg_left dA.1 hη.le; rw [show k + (l + 1) = k + l + 1 by omega]; linarith
        have dB' : w.fB c f g (k + (l + 1)) ≤ w.fB c f g j + c.η * c.K₂ := by
          unfold fB; have := mul_le_mul_of_nonneg_left dB.2 hη.le; rw [show k + (l + 1) = k + l + 1 by omega]; linarith
        have b := s3 0 (l + 1) (by omega)
        simp only [add_zero, zero_add] at b
        have b' : 0 ≤ c.q / 2 * ((l + 1 : ℕ) : ℝ) := by positivity
        have cn : (0 : ℝ) ≤ c.η * c.K₂ * (∑ j ∈ range (l + 1), w.due (f (k + j)) : ℕ) := by positivity
        rcases Nat.lt_or_ge j k with hj | hj
        · have p1 := E.phs j o1 hj
          have o3' : g ≤ w.ph (f j) + 3 := by exact_mod_cast o3
          rcases (show w.ph (f j) + 1 = g ∨ (w.ph (f j) + 2 = g ∨ w.ph (f j) + 3 = g) by omega) with p | p
          · have := (E.old1 j o1 hj p).1
            linarith
          · have := E.old2 j o1 hj p
            have := sc.one
            linarith
        · obtain ⟨j', rfl⟩ : ∃ j', j = k + j' := ⟨j - k, by omega⟩
          by_cases hj' : w.late (f (k + j'))
          · have i3 := (ih j' (by omega) (by omega)).1
            have t1 := tries j' (by omega) hj'
            have t2 : ∑ i ∈ range (j' + 1), w.due (f (k + i)) ≤ ∑ i ∈ range (l + 1), w.due (f (k + i)) :=
              sum_le_sum_of_subset (range_mono (by omega))
            rw [sum_range_succ, t1] at t2
            have t3 : ((∑ i ∈ range j', w.due (f (k + i)) : ℕ) : ℝ) + 1 ≤ (∑ i ∈ range (l + 1), w.due (f (k + i)) : ℕ) := by exact_mod_cast t2
            have := mul_le_mul_of_nonneg_left t3 (show 0 ≤ c.η * c.K₂ by positivity)
            linarith
          · have := (notlate j' (by omega) hj').1
            linarith
      · have st := s5 l (by omega)
        by_cases h' : w.late (f (k + l))
        · rw [eT, tries l (by omega) h']; push_cast; linarith
        · have := (notlate l (by omega) h').2
          have : 0 ≤ 2 * c.η * (∑ j ∈ range (l + 1), w.due (f (k + j)) : ℕ) := by positivity
          linarith
  · obtain ⟨n1, n2⟩ := notlate l hl h
    have : 0 ≤ c.η * c.K₂ * ((∑ j ∈ range l, w.due (f (k + j)) : ℕ) + 1 : ℝ) := by positivity
    have : 0 ≤ 2 * c.η * ((∑ j ∈ range l, w.due (f (k + j)) : ℕ) + 1 : ℝ) := by positivity
    constructor <;> linarith

/-- the bounds of a phase -/
theorem runs_bounds {L : ℕ} (hL : k + L ≤ N) (R : w.Runs c f k L) : ∀ l, l ≤ L →
    c.η * c.n / 131072 - 8 * x ≤ w.fA c f g (k + l) ∧ w.fB c f g (k + l) ≤ 2 * w.fA c f g k + 19 * x ∧ (∀ i, |av i (w.front (f (k + l)))| ≤ c.n / 3 - c.K₂) ∧ 9 ≤ w.r (f (k + l)) := by
  intro l hl
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := runs_segment hw pos ht hg E sc hL R
  obtain ⟨z1, z2, z3, z4⟩ := size_facts hw pos ht hg E sc
  obtain ⟨a1, a2⟩ := runs_low hw pos ht hg E sc hL R l hl
  have t := runs_tries hw pos ht hg E sc hL R l hl
  have t' : ((∑ j ∈ range l, w.due (f (k + j)) : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by
    have : ((∑ j ∈ range l, w.due (f (k + j)) : ℕ) : ℝ) ≤ m := by exact_mod_cast t
    linarith
  have hx : 0 ≤ x := by linarith [sc.one]
  have hη := pos.η
  have u1 := mul_le_mul_of_nonneg_left t' (show 0 ≤ c.η * c.K₂ by have := pos.K₂; positivity)
  have u2 := mul_le_mul_of_nonneg_left t' (show 0 ≤ 2 * c.η by positivity)
  have m1 := sc.m1
  have m2 := sc.m2
  have h4 := abs_le.mp (s4 l hl)
  have A1 : c.η * c.n / 131072 - 8 * x ≤ w.fA c f g (k + l) := by linarith
  have B2 : w.fB c f g (k + l) ≤ 2 * w.fA c f g k + 19 * x := by linarith [h4.1]
  have b3 := s3 0 l (by omega)
  have a3 := s2 0 l (by omega)
  simp only [add_zero, zero_add] at b3 a3
  have hq : 0 ≤ c.q / 2 * (l : ℝ) := by have := pos.q; positivity
  have hn := sc.n
  have K2x : c.η * c.K₂ ≤ x := by
    have : 0 ≤ c.η * c.K₂ * (m : ℝ) := by have := pos.K₂; positivity
    linarith
  refine ⟨A1, B2, fun i => inside_of (g := g) pos ?_ ?_ ?_ i, ?_⟩
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith
  · have far := mul_le_mul_of_nonneg_left E.far hη.le
    have e := sc.e
    have : c.η * 9 ≤ c.η * w.r (f (k + l)) := by linarith [h4.2]
    exact le_of_mul_le_mul_left this hη

/-- **One final direction.**  `hD` says that the base path is not met; for `g ≥ 1` see `depth_large`, for `g = 0` see `Tries`. -/
theorem phase {H : ℕ} (hH : c.η * c.n ≤ c.q / 2 * H) (hN : k + (H + m + 1) ≤ N)
    (hD : ∀ L, k + L ≤ N → w.Runs c f k L → w.X c (f (k + L)) ≤ 2 * x → w.V (f (k + L)) ≤ w.V (f k) + a - c.q / 2 * L →
      w.fB c f g k - 13 * x ≤ c.η * (av g (w.goal (f (k + L))) - w.r (f (k + L))) →
      ¬ w.failed c (f (k + L)) ∧ w.X c (f (k + L)) + c.J + c.K₁ + c.K₃ < c.η * w.depth (f (k + L))) :
    ∃ L, L ≤ H + m ∧ w.Ended c f k g L x := by
  obtain ⟨z1, z2, z3, z4⟩ := size_facts hw pos ht hg E sc
  have hx : 0 ≤ x := by linarith [sc.one]
  have hη := pos.η
  have hqq := pos.q
  have hn := sc.n
  have low : ∀ L, k + L ≤ N → w.Runs c f k L → w.fB c f g k - 13 * x ≤ c.η * (av g (w.goal (f (k + L))) - w.r (f (k + L))) := by
    intro L hL R
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := runs_segment hw pos ht hg E sc hL R
    have b3 := s3 0 L (by omega)
    simp only [add_zero, zero_add] at b3
    have h4 := abs_le.mp (s4 L le_rfl)
    have e : av g (w.goal (f (k + L))) = av g (w.goal (f k)) := by unfold av; rw [(runs_base hw ht hg E hL R L le_rfl).1]
    have hq : 0 ≤ c.q / 2 * (L : ℝ) := by positivity
    rw [e]
    linarith [h4.2]
  -- the state after `L` good units is good
  have next : ∀ L, k + L ≤ N → w.Runs c f k L → ¬ w.failed c (f (k + L)) ∧ w.safe c (f (k + L)) ∧ w.Sector c (f (k + L)) := by
    intro L hL R
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := runs_segment hw pos ht hg E sc hL R
    obtain ⟨b1, b2, b3, b4⟩ := runs_bounds hw pos ht hg E sc hL R L le_rfl
    obtain ⟨d1, d2⟩ := hD L hL R (s1 L le_rfl) (s6 L le_rfl) (low L hL R)
    have sect : w.Sector c (f (k + L)) := by
      have h2 := s3 0 L (by omega)
      simp only [add_zero, zero_add] at h2
      have hq : 0 ≤ c.q / 2 * (L : ℝ) := by positivity
      have := E.half
      exact sector_of hη hg (runs_phase hw ht hg E hL R L le_rfl).1 (by linarith) (by linarith)
    refine ⟨d1, ⟨d2, fun j => (b3 j).trans ?_, fun _ => b4⟩, sect⟩
    have : 0 ≤ c.n := by
      by_contra h
      have := mul_neg_of_pos_of_neg hη (not_le.mp h)
      linarith
    linarith [pos.K₂]
  have search : ∀ L, k + L ≤ N → (∃ L', L' ≤ L ∧ w.Runs c f k L' ∧ w.turn (f (k + L'))) ∨ w.Runs c f k (L + 1) := by
    intro L
    induction L with
    | zero =>
      intro hL
      have R0 : w.Runs c f k 0 := fun l hl => absurd hl (by omega)
      by_cases h : w.turn (f (k + 0))
      · exact Or.inl ⟨0, le_rfl, R0, h⟩
      · refine Or.inr (fun l hl => ?_)
        obtain rfl : l = 0 := by omega
        exact ⟨(next 0 hL R0).1, (next 0 hL R0).2.1, h, (next 0 hL R0).2.2⟩
    | succ L ih =>
      intro hL
      rcases ih (by omega) with ⟨L', h1, h2⟩ | R
      · exact Or.inl ⟨L', by omega, h2⟩
      · by_cases h : w.turn (f (k + (L + 1)))
        · exact Or.inl ⟨L + 1, le_rfl, R, h⟩
        · refine Or.inr (fun l hl => ?_)
          rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h' | rfl
          · exact R l h'
          · exact ⟨(next _ hL R).1, (next _ hL R).2.1, h, (next _ hL R).2.2⟩
  have found : ∃ L', L' ≤ H + m ∧ w.Runs c f k L' ∧ w.turn (f (k + L')) := by
    rcases search (H + m) (by omega) with h | R
    · exact h
    · exfalso
      have hL : k + (H + m + 1) ≤ N := hN
      obtain ⟨s1, s2, s3, s4, s5, s6⟩ := runs_segment hw pos ht hg E sc hL R
      have ph := runs_phase hw ht hg E hL R
      obtain ⟨s, hs⟩ := ht.path
      refine ht.turns (k + H) (by omega) (fun j hj => ?_)
      have hl : H + j ≤ H + m + 1 := by omega
      obtain ⟨r1, r2, r3, -⟩ := R (H + j) (by omega)
      have b3 := s3 0 (H + j) (by omega)
      have a3 := s2 0 (H + j) (by omega)
      simp only [add_zero, zero_add] at b3 a3
      have hq : c.q / 2 * (H : ℝ) ≤ c.q / 2 * ((H + j : ℕ) : ℝ) := by
        push_cast; have : 0 ≤ c.q / 2 * (j : ℝ) := by positivity
        linarith
      have lt : w.late (f (k + (H + j))) := by
        refine hw.late _ (by have := (ph _ hl).1; omega) (ph _ hl).2 ?_
        rw [dir_of (ph _ hl).1 hg]
        have : 2 * w.fA c f g (k + (H + j)) ≤ w.fB c f g (k + (H + j)) := by linarith
        unfold fA fB at this
        refine le_of_mul_le_mul_left ?_ hη
        linarith
      refine ⟨?_, ?_⟩
      · rw [show k + H + j = k + (H + j) by omega]
        exact hw.raise N s f hs τ _ (by omega) (runs_began hw ht hg E hL R _ (by omega)) (runs_tame E R _ (by omega)) (by have := (ph _ hl).1; omega) r3 r2 lt
      · rw [show k + H + (j + 1) = k + (H + (j + 1)) by omega]; exact (R (H + (j + 1)) (by omega)).2.2.1
  obtain ⟨L, hLH, R, tu⟩ := found
  have hL : k + L ≤ N := by omega
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := runs_segment hw pos ht hg E sc hL R
  have ph := runs_phase hw ht hg E hL R
  have un := runs_unit hw ht hg E hL R
  have bd := runs_bounds hw pos ht hg E sc hL R
  obtain ⟨nf, sf, -⟩ := next L hL R
  have B3 : ∀ l, l ≤ L → w.fB c f g (k + l) ≤ w.fB c f g (k + L) + 10 * x := by
    intro l hl
    have := s3 l (L - l) (by omega)
    rw [show l + (L - l) = L by omega] at this
    have hq : 0 ≤ c.q / 2 * ((L - l : ℕ) : ℝ) := by positivity
    linarith
  have A3 : ∀ l, l ≤ L → w.fA c f g (k + L) ≤ w.fA c f g (k + l) + 6 * x := by
    intro l hl
    have := s2 l (L - l) (by omega)
    rwa [show l + (L - l) = L by omega] at this
  have late : ∀ l, l ≤ L → w.late (f (k + l)) → ∃ j, j ≤ l ∧ 2 * w.fA c f g (k + j) ≤ w.fB c f g (k + j) + x := by
    intro l
    induction l with
    | zero => intro _ h; exact ⟨0, le_rfl, E.late h⟩
    | succ l ih =>
      intro hl h
      have st := (un l (by omega)).2.late h
      rw [dir_of (ph l (by omega)).1 hg] at st
      rcases st with h' | h'
      · obtain ⟨j, h1, h2⟩ := ih (by omega) h'
        exact ⟨j, by omega, h2⟩
      · refine ⟨l + 1, le_rfl, ?_⟩
        have := mul_le_mul_of_nonneg_left h' hη.le
        have K2x : c.η * c.K₂ ≤ x := by
          have := sc.m1
          have : 0 ≤ c.η * c.K₂ * (m : ℝ) := by have := pos.K₂; positivity
          linarith
        unfold fA fB
        linarith
  refine ⟨L, hLH, ⟨fun l hl => ⟨(ph l hl).1, (ph l hl).2, ?_⟩, tu, sf, s1 L le_rfl, fun l hl => (bd l hl).1, fun l hl => ?_, A3, fun l hl => ?_, fun l hl => (bd l hl).2.1, B3, ?_, low L hL R, fun l hl => (bd l hl).2.2.1, fun l hl => ?_⟩⟩
  · rcases Nat.lt_or_ge l L with h | h
    · exact (R l h).1
    · obtain rfl : l = L := by omega
      exact nf
  · have := s2 0 l (by omega); simpa using this
  · have := s3 0 l (by omega)
    simp only [add_zero, zero_add] at this
    have hq : 0 ≤ c.q / 2 * (l : ℝ) := by positivity
    linarith
  · obtain ⟨j, h1, h2⟩ := late L le_rfl (hw.turn_late _ tu)
    have := A3 j h1
    have := B3 j h1
    linarith
  · have h1 := (bd l hl).1
    have h2 := s3 0 l (by omega)
    simp only [add_zero, zero_add] at h2
    have hq : 0 ≤ c.q / 2 * (l : ℝ) := by positivity
    have := E.half
    exact sector_of hη hg (ph l hl).1 (by linarith) (by linarith)

end

end Rule

end KagomeFront
