/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Waiting
import KagomeFront.Cone

/-! # The walk of Section 9: what is used of the rule

`Rule` is the data of the walk, `Lawful` the list of its properties.  Every property is a statement about ONE unit, one plan or one change of the final direction, or about the place of older nodes;
nothing is said about probabilities of long events.  `Circuit` proves from them that a circuit closes, except with a probability `C exp (-c n)`.

Phases: `ph = 0, ..., 5` is the final direction `g`; `ph = 6` is step (f), where the target line has been put anew; `ph = 7` means that the circuit is closed.
Points are coarse nodes, seen from `e_0 = (0, 0)`.  `n` is the depth of `e_0` in coarse steps. -/

namespace KagomeFront

open Finset

/-- advance towards the target line of the final direction `j`, as a real number -/
noncomputable def av (j : ℤ) (v : ℤ × ℤ) : ℝ := ((advance j v : ℤ) : ℝ)

/-- data of the walk -/
structure Rule (S ι : Type*) [Fintype ι] extends Coins S ι where
  /-- phase, see above -/
  ph : S → ℕ
  /-- a new try begins: the first `lam` coarse edges of a ray from a node of `K'` are cut (one step of the walk, a success with a chance of at least `ps`) -/
  start : S → Prop
  /-- number of units since the beginning of the try -/
  clock : S → ℕ
  /-- the tangent has turned far enough for the next final direction -/
  late : S → Prop
  /-- the final direction is raised now -/
  turn : S → Prop
  /-- the front lies on the last ray, and the last edge of the chain too: the next unit of this ray cuts two edges -/
  half : S → Prop
  /-- cost of the present plan -/
  V : S → ℝ
  /-- number of steps from the nearest node of the chain (`Ĉ` for `g ≥ 4`) to the target line -/
  r : S → ℝ
  /-- the front -/
  front : S → ℤ × ℤ
  /-- the end of the present plan on the target line -/
  goal : S → ℤ × ℤ
  /-- the first node `a` of the chain, where the base path ends -/
  base : S → ℤ × ℤ

/-- all constants; see `Circuit` for the order in which they are chosen -/
structure Params where
  (q J p₀ η K₁ K₃ K₀ δ c₂ : ℝ)
  lam : ℕ
  (ps K₂ pc n : ℝ)

namespace Rule

variable {S ι : Type*} [Fintype ι] (w : Rule S ι) (c : Params)

/-- the final direction -/
def dir (s : S) : ℤ := if w.ph s ≤ 5 then (w.ph s : ℤ) else 5

/-- `X = V - η r` -/
noncomputable def X (s : S) : ℝ := w.V s - c.η * w.r s

/-- steps by which the nearest node of the chain is in front of the first one -/
noncomputable def depth (s : S) : ℝ := av (w.dir s) (w.goal s) - w.r s - av (w.dir s) (w.base s)

/-- the try has failed -/
def failed (s : S) : Prop := w.ph s = 0 ∧ ¬ w.start s ∧ (c.δ * (c.lam + w.clock s) < w.X c s ∨ w.depth s < c.c₂ * (c.lam + w.clock s))

/-- the base path is not met (`base_path_not_met`, with a margin `K₃`), the front is far inside the region, the target line is far ahead (nine steps: after a cut the front is one edge farther, and the pictures ask for eight) -/
def safe (s : S) : Prop :=
  w.X c s + c.J + c.K₁ + c.K₃ < c.η * w.depth s ∧ (∀ j, |av j (w.front s)| ≤ c.n / 2) ∧ (w.ph s ≤ 5 → 9 ≤ w.r s)

/-- (8.1) with Lemma 7.4: the cost falls on average by at least `q` and rises by at most `J` -/
def Fall (s : S) : Prop :=
  (∀ i, w.p s i = 0 ∨ c.p₀ ≤ w.p s i) ∧ (∀ i, w.V (w.next s i) - w.V s ≤ c.J) ∧ ∑ i, w.p s i * (w.V (w.next s i) - w.V s) ≤ -c.q

/-- one unit with the same final direction: Lemma 7.2 (the end of the plan moves to the left on its line), Lemma 8.1 (only the last ray leads nearer to the target line; then the plan is hardly
more than its last ray) -/
structure Stay (s t : S) : Prop where
  ph : w.ph t = w.ph s
  start : ¬ w.start t
  clock : w.clock t = w.clock s + 1
  base : w.base t = w.base s
  line : advance (w.dir s) (w.goal t) = advance (w.dir s) (w.goal s)
  left : advance (w.dir s + 2) (w.goal s) ≤ advance (w.dir s + 2) (w.goal t)
  two : w.r s - 2 ≤ w.r t
  down : w.r t < w.r s → w.X c t ≤ c.K₁
  late : w.late t → w.late s ∨ 2 * av (w.dir s - 1) (w.front t) ≤ av (w.dir s) (w.front t) + c.K₂
  late' : w.late s → w.late t

/-- the first `lam` coarse edges of a try from the node `base s` have been cut -/
structure Fresh (s t : S) : Prop where
  ph : w.ph t = 0
  start : ¬ w.start t
  clock : w.clock t = 0
  base : w.base t = w.base s
  X : w.X c t ≤ c.K₀
  depth : (c.lam : ℝ) ≤ w.depth t
  far : c.n ≤ av 0 (w.goal t)
  front : ∀ j, |av j (w.front t) - av j (w.base t)| ≤ c.K₂
  late : w.late t → 2 * av (-1) (w.front t) ≤ av 0 (w.front t) + c.K₂

/-- step (b): the final direction is raised.  The first edges of the old plan, prolonged to the new target line, are a new plan. -/
structure Turned (s t : S) : Prop where
  ph : w.ph t = w.ph s + 1
  start : ¬ w.start t
  front : ∀ j, |av j (w.front t) - av j (w.front s)| ≤ c.K₂
  far : c.n ≤ av (w.dir s + 1) (w.goal t)
  cost : w.V t ≤ c.η * (av (w.dir s + 1) (w.goal t) - av (w.dir s + 1) (w.front t)) + c.K₂ * (1 + w.X c s + c.K₁)
  late : w.late t → 2 * av (w.dir s) (w.front t) ≤ av (w.dir s + 1) (w.front t) + c.K₂

/-- step (f): the front is near `K'`; the target line is put anew, below all nodes of the chain and below the place where the plan meets `K'` -/
structure Last (s t : S) : Prop where
  ph : w.ph t = 6
  start : ¬ w.start t
  front : ∀ j, |av j (w.front t) - av j (w.front s)| ≤ c.K₂
  below : av 5 (w.goal s) - w.r s ≤ av 5 (w.goal t)
  cost : w.V t ≤ c.K₂ * (1 + w.X c s + c.K₁)

/-- one unit in step (f) that does not close the circuit -/
def StayLast (s t : S) : Prop := w.ph t = 6 ∧ ¬ w.start t ∧ advance 5 (w.goal t) = advance 5 (w.goal s)

/-- `f j` is an earlier state of the same try, not older than the times that belong to the chain `Ĉ` of the final direction `g` -/
def Older (f : ℕ → S) (τ k : ℕ) (g : ℤ) (j : ℕ) : Prop := τ ≤ j ∧ j ≤ k ∧ g ≤ w.ph (f j) + 3

/-- the try that is running at the time `k` began (with its first `lam` edges cut) at the time `τ` -/
def Began (f : ℕ → S) (τ k : ℕ) : Prop :=
  τ ≤ k ∧ w.ph (f τ) = 0 ∧ w.clock (f τ) = 0 ∧ ∀ j, τ ≤ j → j ≤ k → ¬ w.start (f j) ∧ ¬ w.failed c (f j)

/-- the front lies in the sector of its final direction `g`: the advances `g - 1` and `g` (as seen from `e_0`) are at least `n / 2^19` -/
def Sector (s : S) : Prop := w.ph s ≤ 5 → c.n / 524288 ≤ av (w.dir s - 1) (w.front s) ∧ c.n / 524288 ≤ av (w.dir s) (w.front s)

/-- the try has gone round `e_0` as it should: at all earlier times the front was in the sector of its final direction; when the final direction is raised, the plan is hardly more than its last
ray, the front is not far from the place where it is due, and its advance `g + 1` is at least `n / 2^22` (no old sector and no base path is near it).  (On other paths, which are improbable, the rule may give up; the chain of such a path need not cross the half-line `h`.) -/
def Tame (f : ℕ → S) (τ k : ℕ) : Prop :=
  (∀ j, τ ≤ j → j ≤ k → w.Sector c (f j)) ∧ (w.ph (f k) ≤ 5 → w.turn (f k) →
    w.X c (f k) ≤ c.η * c.n / 2097152 ∧ 2 * av (w.dir (f k) - 1) (w.front (f k)) ≤ av (w.dir (f k)) (w.front (f k)) + c.n / 131072 ∧
    av (w.dir (f k) - 1) (w.front (f k)) + c.n / 4194304 ≤ av (w.dir (f k)) (w.front (f k)))

/-- **What is used of the rule.** -/
structure Lawful : Prop where
  /-- (a) a try begins; if it fails at once, the next start is not much nearer to `e_0` -/
  begins : ∀ s, w.start s → w.ph s = 0 ∧ c.ps ≤ w.chance (fun t => ¬ w.start t) s ∧
    ∀ i, w.Fresh c s (w.next s i) ∨ (w.start (w.next s i) ∧ av 0 (w.base s) - c.K₂ ≤ av 0 (w.base (w.next s i)) ∧ av 0 (w.base (w.next s i)) ≤ av 0 (w.base s))
  /-- (a) a failed try: the next start is nearer to `e_0` by at most a constant times the length of the try -/
  fails : ∀ s, w.failed c s → ∀ i, w.start (w.next s i) ∧ av 0 (w.base s) - c.K₂ * (w.clock s + 1) ≤ av 0 (w.base (w.next s i)) ∧
    av 0 (w.base (w.next s i)) ≤ av 0 (w.base s)
  /-- the first node of the chain lies on `K'` below `e_0`, that is at `-(i u_1 + i' u_2)` -/
  below : ∀ s, w.ph s ≤ 3 → ∃ i i' : ℕ, w.base s = ((i' : ℤ), -(i : ℤ) - i') ∧ (w.ph s = 0 → |(i : ℝ) - i'| ≤ c.K₂)
  /-- (c) for `g ≥ 4` it is the last crossing with the half-line `h` above `e_0`, that is `i u_1 + i' u_2` -/
  above : ∀ s, 4 ≤ w.ph s → w.ph s ≤ 6 → ∃ i i' : ℕ, w.base s = (-(i' : ℤ), (i : ℤ) + i')
  /-- a plan costs at least `η` per edge, up to `K₁`, and at least `r` edges lie on its last ray (`plan_error`) -/
  plan : ∀ s, w.ph s ≤ 6 → ¬ w.start s → 0 ≤ w.r s ∧ |c.η * (av (w.dir s) (w.goal s) - av (w.dir s) (w.front s) - w.r s)| ≤ w.X c s + c.K₁ ∧
    |c.η * (av (w.dir s - 1) (w.goal s) - av (w.dir s - 1) (w.front s))| ≤ w.X c s + c.K₁
  /-- one unit in the first phase -/
  unit : ∀ s, w.ph s = 0 → ¬ w.start s → ¬ w.failed c s → ¬ w.turn s → w.safe c s → w.Fall c s ∧ ∀ i, w.Stay c s (w.next s i)
  /-- one unit in a later phase: old rays of the phases before `g - 1` are far away, because the front was always in its sector -/
  unit' : ∀ N s f, w.Path N s f → ∀ τ k, k < N → w.Began c f τ k → w.Tame c f τ k → 1 ≤ w.ph (f k) → w.ph (f k) ≤ 5 → ¬ w.turn (f k) → w.safe c (f k) →
    w.Fall c (f k) ∧ ∀ i, w.Stay c (f k) (w.next (f k) i)
  /-- (b) `late` is reached when the tangent has turned by 60 degrees; then the final direction is raised as soon as one or two more units succeed: after the first one the front is on the last ray (`half`), after the second one two edges of the chain are -/
  late : ∀ s, w.ph s ≤ 5 → ¬ w.start s → 2 * av (w.dir s - 1) (w.front s) ≤ av (w.dir s) (w.front s) → w.late s
  raise : ∀ N s f, w.Path N s f → ∀ τ k, k < N → w.Began c f τ k → w.Tame c f τ k → w.ph (f k) ≤ 5 → ¬ w.turn (f k) → w.safe c (f k) → w.late (f k) → w.Two c.p₀ w.turn w.half (f k)
  turn_late : ∀ s, w.turn s → w.late s
  turned : ∀ N s f, w.Path N s f → ∀ τ k, k < N → w.Began c f τ k → w.Tame c f τ k → w.ph (f k) ≤ 4 → w.turn (f k) → w.safe c (f k) → w.Turned c (f k) (f (k + 1))
  /-- (f) the last target line -/
  last : ∀ N s f, w.Path N s f → ∀ τ k, k < N → w.Began c f τ k → w.Tame c f τ k → w.ph (f k) = 5 → w.turn (f k) → w.safe c (f k) → w.Last c (f k) (f (k + 1))
  /-- (d), (e), (f): a unit that does not touch `K'`, or one that does; the front is far below `e_0` and the plan is hardly more than its last ray (both supplied for typical paths by `Rule.closes_met`) -/
  close : ∀ N s f, w.Path N s f → ∀ τ k, k < N → w.Began c f τ k → w.Tame c f τ k → w.ph (f k) = 6 → w.safe c (f k) → c.n / 1048576 ≤ av 5 (w.front (f k)) → w.X c (f k) ≤ c.η * c.n / 2097152 → (w.Fall c (f k) ∧ ∀ i, w.StayLast (f k) (w.next (f k) i)) ∨
    ((∀ i, w.V (w.next (f k) i) - w.V (f k) ≤ c.J ∧ (w.ph (w.next (f k) i) = 7 ∨ w.StayLast (f k) (w.next (f k) i))) ∧ c.pc ≤ w.chance (fun t => w.ph t = 7) (f k))
  /-- the new front is near the old one, or it is an older node of the chain, that is, near an older front -/
  jump : ∀ N s f, w.Path N s f → ∀ τ k, k < N → w.Began c f τ k → w.Tame c f τ k → w.ph (f k) ≤ 6 → ¬ (w.ph (f k) ≤ 5 ∧ w.turn (f k)) → w.safe c (f k) → w.ph (f (k + 1)) ≤ 6 →
    ∃ j, w.Older f τ k (w.dir (f k)) j ∧ ∀ i, |av i (w.front (f (k + 1))) - av i (w.front (f j))| ≤ c.K₂
  /-- every node of the chain was near the front once -/
  chain : ∀ N s f, w.Path N s f → ∀ τ k, k < N → w.Began c f τ k → w.Tame c f τ k → w.ph (f k) ≤ 4 → w.turn (f k) → w.safe c (f k) →
    ∃ j, w.Older f τ k (w.dir (f k) + 1) j ∧ av (w.dir (f k) + 1) (w.goal (f (k + 1))) - w.r (f (k + 1)) ≤ av (w.dir (f k) + 1) (w.front (f j)) + c.K₂

variable {w c} in
/-- one unit in any phase -/
theorem Lawful.unitAt (hw : w.Lawful c) {N : ℕ} {s : S} {f : ℕ → S} (hs : w.Path N s f) {τ k : ℕ} (hk : k < N) (b : w.Began c f τ k) (t : w.Tame c f τ k) (h5 : w.ph (f k) ≤ 5)
    (nt : ¬ w.turn (f k)) (sf : w.safe c (f k)) : w.Fall c (f k) ∧ ∀ i, w.Stay c (f k) (w.next (f k) i) := by
  rcases Nat.eq_zero_or_pos (w.ph (f k)) with h | h
  · exact hw.unit _ h (b.2.2.2 k b.1 le_rfl).1 (b.2.2.2 k b.1 le_rfl).2 nt sf
  · exact hw.unit' N s f hs τ k hk b t h h5 nt sf

end Rule

/-! ## Three facts about the advance -/

theorem advance_next (j : ℤ) (v : ℤ × ℤ) : advance (j + 1) v = advance j v - advance (j - 1) v := by
  obtain ⟨x, y⟩ := v
  change adv (j + 1) x y = adv j x y - adv (j - 1) x y
  rcases adv_cases j x y with h | h | h | h | h | h <;> rcases adv_cases (j - 1) x y with k | k | k | k | k | k <;>
    rcases adv_cases (j + 1) x y with l | l | l | l | l | l <;> omega

theorem advance_opp (j : ℤ) (v : ℤ × ℤ) : advance (j + 2) v = -advance (j - 1) v := by
  have h1 := advance_next (j + 1) v
  have h2 := advance_next j v
  rw [show j + 1 + 1 = j + 2 by ring, show j + 1 - 1 = j by ring] at h1
  omega

theorem av_next (j : ℤ) (v : ℤ × ℤ) : av (j + 1) v = av j v - av (j - 1) v := by unfold av; rw [advance_next]; push_cast; ring

theorem av_opp (j : ℤ) (v : ℤ × ℤ) : av (j + 2) v = -av (j - 1) v := by unfold av; rw [advance_opp]; push_cast; ring

/-- two neighbouring values and their difference give all six -/
theorem av_all {g : ℤ} {v : ℤ × ℤ} {M : ℝ} (h1 : |av (g - 1) v| ≤ M) (h2 : |av g v| ≤ M) (h3 : |av g v - av (g - 1) v| ≤ M) (i : ℤ) : |av i v| ≤ M := by
  have key : advance i v = advance (g - 1) v ∨ advance i v = advance g v ∨ advance i v = advance g v - advance (g - 1) v ∨
      advance i v = -advance (g - 1) v ∨ advance i v = -advance g v ∨ advance i v = -(advance g v - advance (g - 1) v) := by
    obtain ⟨x, y⟩ := v
    change adv i x y = adv (g - 1) x y ∨ adv i x y = adv g x y ∨ adv i x y = adv g x y - adv (g - 1) x y ∨
      adv i x y = -adv (g - 1) x y ∨ adv i x y = -adv g x y ∨ adv i x y = -(adv g x y - adv (g - 1) x y)
    rcases adv_cases g x y with h | h | h | h | h | h <;> rcases adv_cases (g - 1) x y with k | k | k | k | k | k <;>
      rcases adv_cases i x y with l | l | l | l | l | l <;> omega
  unfold av at *
  rcases key with h | h | h | h | h | h <;> rw [h] <;> push_cast <;> first | exact h1 | exact h2 | exact h3 | (rw [abs_neg]; first | exact h1 | exact h2 | exact h3)

/-- **the base path from the table:** for `g = 1, 2, 3` a node of `K'` below `e_0`, and for `g = 4, 5` a node of `h` above `e_0`, is not in front of `e_0` -/
theorem below_table (i i' : ℕ) : av 0 ((i' : ℤ), -(i : ℤ) - i') = i' ∧ av (-1) ((i' : ℤ), -(i : ℤ) - i') = i + i' ∧
    av 1 ((i' : ℤ), -(i : ℤ) - i') ≤ 0 ∧ av 2 ((i' : ℤ), -(i : ℤ) - i') ≤ 0 ∧ av 3 ((i' : ℤ), -(i : ℤ) - i') ≤ 0 := by
  have h : ((0 : ℤ) ≤ i) ∧ ((0 : ℤ) ≤ i') := ⟨by omega, by omega⟩
  have a1 : advance 0 ((i' : ℤ), -(i : ℤ) - i') = i' := by simp [advance, adv] <;> ring
  have a2 : advance (-1) ((i' : ℤ), -(i : ℤ) - i') = i + i' := by simp [advance, adv] <;> ring
  have a3 : advance 1 ((i' : ℤ), -(i : ℤ) - i') = -i := by simp [advance, adv] <;> ring
  have a4 : advance 2 ((i' : ℤ), -(i : ℤ) - i') = -i - i' := by simp [advance, adv] <;> ring
  have a5 : advance 3 ((i' : ℤ), -(i : ℤ) - i') = -i' := by simp [advance, adv] <;> ring
  unfold av
  rw [a1, a2, a3, a4, a5]
  refine ⟨by push_cast; ring, by push_cast; ring, ?_, ?_, ?_⟩ <;> exact_mod_cast (by omega)

theorem above_table (i i' : ℕ) : av 4 (-(i' : ℤ), (i : ℤ) + i') ≤ 0 ∧ av 5 (-(i' : ℤ), (i : ℤ) + i') ≤ 0 := by
  have a1 : advance 4 (-(i' : ℤ), (i : ℤ) + i') = -i := by simp [advance, adv] <;> ring
  have a2 : advance 5 (-(i' : ℤ), (i : ℤ) + i') = -i - i' := by simp [advance, adv] <;> ring
  unfold av
  rw [a1, a2]
  constructor <;> exact_mod_cast (by omega)

/-- one phase in real numbers, everything multiplied by `η`: `v` cost, `R` distance, `A`, `B` the advances `g - 1` and `g` of the front, `EA`, `T` those of the end of the plan -/
theorem segment {v R A B EA : ℕ → ℝ} {T K₁ a q d x₀ : ℝ} {L : ℕ} (h0 : 0 ≤ K₁) (h1 : K₁ ≤ x₀) (h2 : a ≤ x₀) (hd : 0 ≤ d)
    (begin_ : v 0 - R 0 ≤ x₀) (down : ∀ k, k < L → R (k + 1) < R k → v (k + 1) - R (k + 1) ≤ K₁) (left : ∀ k, k < L → EA (k + 1) ≤ EA k)
    (step : ∀ k, k < L → R k - d ≤ R (k + 1)) (reg : ∀ l k, l + k ≤ L → v (l + k) ≤ v l + a - q / 2 * k) (hq : 0 ≤ q)
    (plan : ∀ k, k ≤ L → |T - B k - R k| ≤ v k - R k + K₁ ∧ |EA k - A k| ≤ v k - R k + K₁) :
    (∀ k, k ≤ L → v k - R k ≤ 2 * x₀) ∧ (∀ l k, l + k ≤ L → A (l + k) ≤ A l + 6 * x₀) ∧ (∀ l k, l + k ≤ L → B l - 10 * x₀ + q / 2 * k ≤ B (l + k)) ∧
    (∀ l k, l + k ≤ L → R l - d * k ≤ R (l + k)) := by
  have X : ∀ k, k ≤ L → ∃ l j, l + j = k ∧ v l - R l ≤ x₀ ∧ R l ≤ R k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨0, 0, rfl, begin_, le_rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨l, j, e, a1, a2⟩ := ih (by omega)
      by_cases h : R (k + 1) < R k
      · exact ⟨k + 1, 0, rfl, (down k (by omega) h).trans h1, le_rfl⟩
      · exact ⟨l, j + 1, by omega, a1, a2.trans (not_lt.mp h)⟩
  have X2 : ∀ k, k ≤ L → v k - R k ≤ 2 * x₀ := by
    intro k hk
    obtain ⟨l, j, rfl, a1, a2⟩ := X k hk
    have := reg l j hk
    have : 0 ≤ q / 2 * (j : ℝ) := by positivity
    linarith
  have EAm : ∀ l k, l + k ≤ L → EA (l + k) ≤ EA l := by
    intro l k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih => intro hk; exact (left (l + k) (by omega)).trans (ih (by omega))
  refine ⟨X2, ?_, ?_, ?_⟩
  · intro l k hk
    have b1 := EAm l k hk
    have b2 := abs_le.mp (plan (l + k) hk).2
    have b3 := abs_le.mp (plan l (by omega)).2
    have b4 := X2 (l + k) hk
    have b5 := X2 l (by omega)
    linarith [b2.1, b3.2]
  · intro l k hk
    have b1 := reg l k hk
    have b2 := abs_le.mp (plan (l + k) hk).1
    have b3 := abs_le.mp (plan l (by omega)).1
    have b4 := X2 (l + k) hk
    have b5 := X2 l (by omega)
    have b6 := (abs_nonneg _).trans (plan (l + k) hk).1
    linarith [b2.2, b3.1]
  · intro l k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have := step (l + k) (by omega)
      rw [show l + (k + 1) = l + k + 1 by omega]
      push_cast
      linarith

theorem adv_ge (g d : ℤ) : -1 ≤ adv g (ux d) (uy d) := by
  rcases adv_cases g (ux d) (uy d) with k | k | k | k | k | k <;> rcases u_cases d with h | h | h | h | h | h <;> omega

/-- the error in `Lawful.plan` (`j = g`, `j = g - 1`): a plan with the edges `ds` before its last ray, which has `L` edges of direction `g`.  Its cost is at least `η (ds.length + L) - K₁`, and
`L ≥ r` by Lemma 8.1 (i), so both errors are at most `ds.length + L - r ≤ (X + K₁) / η`. -/
theorem plan_error (g j : ℤ) (P : ℤ × ℤ) (ds : List ℤ) (L : ℕ) :
    |av j (node P ds ds.length + ku L g) - av j P - L * (adv j (ux g) (uy g) : ℤ)| ≤ ds.length := by
  have key : ∀ t, t ≤ ds.length → |advance j (node P ds t) - advance j P| ≤ t := by
    intro t
    induction t with
    | zero => intro _; simp
    | succ t ih =>
      intro h
      have h1 := abs_le.mp (ih (by omega))
      have h2 := adv_ge j (ds.getD t 0)
      have h3 := adv_le_one j (ds.getD t 0)
      rw [node_succ ds P t (by omega), advance_add]
      change |_ + adv j (ux (ds.getD t 0)) (uy (ds.getD t 0)) - _| ≤ _
      push_cast
      rw [abs_le]
      constructor <;> linarith [h1.1, h1.2]
  have h := key ds.length le_rfl
  have e : av j (node P ds ds.length + ku L g) - av j P - L * (adv j (ux g) (uy g) : ℤ) = ((advance j (node P ds ds.length) - advance j P : ℤ) : ℝ) := by
    unfold av; rw [advance_ku]; push_cast; ring
  rw [e]
  exact_mod_cast h

end KagomeFront
