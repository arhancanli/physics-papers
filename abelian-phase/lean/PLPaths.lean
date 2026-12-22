import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Count
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Tactic

/-!
# Signed directed paths around a vortex (proof of Lemma 4.1 of the paper)

The plane `ℤ × ℤ` carries a sign on every bond `p → p + e1` and `p → p + e2`. A directed path is a list of hops,
`true` for `e1` and `false` for `e2`; its sign is the product of the signs of its bonds. A plaquette is a vortex
if the product of its four signs is `-1`.
-/

namespace PLC2

/-- A sign on every bond: `X p` on `p → p + e1`, `Y p` on `p → p + e2`. -/
structure Gauge where
  X : ℤ × ℤ → ℤˣ
  Y : ℤ × ℤ → ℤˣ

/-- Product of the four signs around the plaquette with lower left corner `p`. -/
def Gauge.flux (u : Gauge) (p : ℤ × ℤ) : ℤˣ := u.X p * u.Y (p + (1, 0)) * u.X (p + (0, 1)) * u.Y p

/-- Sign of the directed path that starts in `p` and makes the hops of the list. -/
def Gauge.sign (u : Gauge) : ℤ × ℤ → List Bool → ℤˣ
  | _, [] => 1
  | p, true :: l => u.X p * u.sign (p + (1, 0)) l
  | p, false :: l => u.Y p * u.sign (p + (0, 1)) l

/-- Directed paths with `i` hops `e1` and `j` hops `e2`. -/
def Paths (i j : ℕ) : Set (List Bool) := {l | l.count true = i ∧ l.count false = j}

/-- Number of directed paths from `p` to `p + (i, j)` with sign `+1`. -/
noncomputable def Np (u : Gauge) (p : ℤ × ℤ) (i j : ℕ) : ℕ := Set.ncard {l | l ∈ Paths i j ∧ u.sign p l = 1}

/-- Number of directed paths from `p` to `p + (i, j)` with sign `-1`. -/
noncomputable def Nm (u : Gauge) (p : ℤ × ℤ) (i j : ℕ) : ℕ := Set.ncard {l | l ∈ Paths i j ∧ u.sign p l = -1}

lemma paths_zero_left (j : ℕ) : Paths 0 j = {List.replicate j false} := by
  ext l
  simp only [Paths, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, h1⟩
    rw [List.eq_replicate_iff]
    have hall : ∀ b ∈ l, b = false := by
      intro b hb
      cases b with
      | false => rfl
      | true => exact absurd hb (List.count_eq_zero.mp h0)
    refine ⟨?_, hall⟩
    rw [← h1, eq_comm, List.count_eq_length]
    intro b hb; exact (hall b hb).symm
  · rintro rfl
    simp [List.count_replicate]

lemma paths_zero_right (i : ℕ) : Paths i 0 = {List.replicate i true} := by
  ext l
  simp only [Paths, Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h0⟩
    rw [List.eq_replicate_iff]
    have hall : ∀ b ∈ l, b = true := by
      intro b hb
      cases b with
      | true => rfl
      | false => exact absurd hb (List.count_eq_zero.mp h0)
    refine ⟨?_, hall⟩
    rw [← h1, eq_comm, List.count_eq_length]
    intro b hb; exact (hall b hb).symm
  · rintro rfl
    simp [List.count_replicate]

lemma paths_succ (i j : ℕ) :
    Paths (i + 1) (j + 1) = List.cons true '' Paths i (j + 1) ∪ List.cons false '' Paths (i + 1) j := by
  ext l
  cases l with
  | nil => simp [Paths]
  | cons b l => cases b <;> simp [Paths]

lemma paths_finite_card (i j : ℕ) : (Paths i j).Finite ∧ (Paths i j).ncard = (i + j).choose i := by
  induction i generalizing j with
  | zero => rw [paths_zero_left]; simp
  | succ i ih =>
    induction j with
    | zero => rw [paths_zero_right]; simp
    | succ j jh =>
      obtain ⟨f1, c1⟩ := ih (j + 1)
      obtain ⟨f2, c2⟩ := jh
      rw [paths_succ]
      refine ⟨(f1.image _).union (f2.image _), ?_⟩
      rw [Set.ncard_union_eq _ (f1.image _) (f2.image _),
        Set.ncard_image_of_injective _ (List.cons_injective), Set.ncard_image_of_injective _ (List.cons_injective),
        c1, c2]
      · have : i + 1 + (j + 1) = (i + (j + 1)) + 1 := by ring
        rw [this, Nat.choose_succ_succ]
        congr 2; ring
      · rw [Set.disjoint_left]
        rintro _ ⟨a, _, rfl⟩ ⟨b, _, hb⟩
        simp at hb

/-- **Total number.** Every directed path has sign `+1` or `-1`: `N₊ + N₋ = binom (i+j) i`. -/
theorem Np_add_Nm (u : Gauge) (p : ℤ × ℤ) (i j : ℕ) : Np u p i j + Nm u p i j = (i + j).choose i := by
  obtain ⟨hf, hc⟩ := paths_finite_card i j
  rw [← hc, Np, Nm, ← Set.ncard_union_eq _ (hf.subset fun _ h => h.1) (hf.subset fun _ h => h.1)]
  · congr 1
    ext l
    simp only [Set.mem_union, Set.mem_setOf_eq]
    rcases Int.units_eq_one_or (u.sign p l) with h | h <;> simp [h]
  · rw [Set.disjoint_left]
    rintro l ⟨_, h1⟩ ⟨_, h2⟩
    rw [h1] at h2
    exact absurd h2 (by decide)

lemma sign_append (u : Gauge) (l l' : List Bool) (p : ℤ × ℤ) :
    u.sign p (l ++ l') = u.sign p l * u.sign (p + ((l.count true : ℤ), (l.count false : ℤ))) l' := by
  induction l generalizing p with
  | nil =>
    simp only [List.nil_append, Gauge.sign, one_mul]
    congr 1
    refine Prod.ext ?_ ?_ <;> simp
  | cons b l ih =>
    cases b <;>
    · simp only [List.cons_append, Gauge.sign, ih, mul_assoc]
      congr 3
      refine Prod.ext ?_ ?_ <;> simp <;> ring

/-- **A vortex in the rectangle gives both signs.** -/
theorem Np_Nm_pos (u : Gauge) (p : ℤ × ℤ) (i j a b : ℕ) (ha : a < i) (hb : b < j)
    (hv : u.flux (p + ((a : ℤ), (b : ℤ))) = -1) : 1 ≤ Np u p i j ∧ 1 ≤ Nm u p i j := by
  obtain ⟨hf, -⟩ := paths_finite_card i j
  let pre := List.replicate a true ++ List.replicate b false
  let post := List.replicate (i - a - 1) true ++ List.replicate (j - b - 1) false
  let l1 := pre ++ (true :: false :: post)
  let l2 := pre ++ (false :: true :: post)
  have h1 : l1 ∈ Paths i j := by
    simp only [Paths, Set.mem_setOf_eq, l1, pre, post]
    simp [List.count_append, List.count_cons, List.count_replicate]
    omega
  have h2 : l2 ∈ Paths i j := by
    simp only [Paths, Set.mem_setOf_eq, l2, pre, post]
    simp [List.count_append, List.count_cons, List.count_replicate]
    omega
  have hpre : ((pre.count true : ℤ), (pre.count false : ℤ)) = ((a : ℤ), (b : ℤ)) := by
    simp [pre, List.count_append, List.count_replicate]
  have hs : u.sign p l1 = - u.sign p l2 := by
    simp only [l1, l2]
    rw [sign_append u pre, sign_append u pre, hpre]
    set c := p + ((a : ℤ), (b : ℤ)) with hc
    have e : c + (1, 0) + (0, 1) = c + (0, 1) + (1, 0) := by abel
    simp only [Gauge.sign, e]
    simp only [Gauge.flux] at hv
    set S := u.sign (c + (0, 1) + (1, 0)) post
    set T := u.sign p pre
    revert hv
    rcases Int.units_eq_one_or (u.X c) with h1 | h1 <;> rcases Int.units_eq_one_or (u.Y c) with h2 | h2 <;>
    rcases Int.units_eq_one_or (u.X (c + (0, 1))) with h3 | h3 <;>
    rcases Int.units_eq_one_or (u.Y (c + (1, 0))) with h4 | h4 <;>
    simp [h1, h2, h3, h4]
  have pos : ∀ (s : ℤˣ) (l : List Bool), l ∈ Paths i j → u.sign p l = s →
      1 ≤ Set.ncard {l | l ∈ Paths i j ∧ u.sign p l = s} := by
    intro s l hl hs
    rw [Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Set.ncard_pos (hf.subset fun _ h => h.1)]
    exact ⟨l, hl, hs⟩
  rcases Int.units_eq_one_or (u.sign p l2) with h | h
  · exact ⟨pos 1 l2 h2 h, pos (-1) l1 h1 (by rw [hs, h])⟩
  · exact ⟨pos 1 l1 h1 (by rw [hs, h, neg_neg]), pos (-1) l2 h2 h⟩

/-- **Main statement.** If the rectangle `p + [0,i] x [0,j]` contains a vortex, then
`4 N₊ N₋ ≥ 4 (binom (i+j) i - 1)`. -/
theorem four_Np_Nm (u : Gauge) (p : ℤ × ℤ) (i j a b : ℕ) (ha : a < i) (hb : b < j)
    (hv : u.flux (p + ((a : ℤ), (b : ℤ))) = -1) :
    4 * (((i + j).choose i : ℤ) - 1) ≤ 4 * (Np u p i j : ℤ) * (Nm u p i j : ℤ) := by
  obtain ⟨h1, h2⟩ := Np_Nm_pos u p i j a b ha hb hv
  rw [← Np_add_Nm u p i j]
  push_cast
  have h1' : (1 : ℤ) ≤ Np u p i j := by exact_mod_cast h1
  have h2' : (1 : ℤ) ≤ Nm u p i j := by exact_mod_cast h2
  nlinarith

lemma sign_flat_aux (u : Gauge) (j : ℕ) (i : ℕ) (p : ℤ × ℤ)
    (h : ∀ a : ℕ, a < i → u.flux (p + ((a : ℤ), 0)) = 1) :
    u.Y p * u.sign (p + (0, 1)) (List.replicate i true ++ List.replicate j false)
      = u.sign p (List.replicate i true ++ List.replicate (j + 1) false) := by
  induction i generalizing p with
  | zero => simp [Gauge.sign, List.replicate_succ]
  | succ i ih =>
    have h0 := h 0 (Nat.succ_pos i)
    have ih' := ih (p + (1, 0)) (fun a ha => by
      have := h (a + 1) (by omega)
      rw [← this]; congr 1; refine Prod.ext ?_ ?_ <;> simp <;> ring)
    simp only [List.replicate_succ (n := i), List.cons_append, Gauge.sign]
    rw [← ih']
    have e : p + (1, 0) + (0, 1) = p + (0, 1) + (1, 0) := by abel
    rw [e]
    have e0 : p + (((0 : ℕ) : ℤ), 0) = p := by simp
    rw [e0] at h0
    simp only [Gauge.flux] at h0
    revert h0
    rcases Int.units_eq_one_or (u.X p) with h1 | h1 <;> rcases Int.units_eq_one_or (u.Y p) with h2 | h2 <;>
    rcases Int.units_eq_one_or (u.X (p + (0, 1))) with h3 | h3 <;>
    rcases Int.units_eq_one_or (u.Y (p + (1, 0))) with h4 | h4 <;>
    simp [h1, h2, h3, h4]

lemma sign_flat (u : Gauge) (l : List Bool) (p : ℤ × ℤ)
    (h : ∀ a b : ℕ, a < l.count true → b < l.count false → u.flux (p + ((a : ℤ), (b : ℤ))) = 1) :
    u.sign p l = u.sign p (List.replicate (l.count true) true ++ List.replicate (l.count false) false) := by
  induction l generalizing p with
  | nil => simp
  | cons c l ih =>
    cases c with
    | true =>
      have := ih (p + (1, 0)) (fun a b ha hb => by
        have := h (a + 1) b (by simp; omega) (by simpa using hb)
        rw [← this]; congr 1; refine Prod.ext ?_ ?_ <;> simp <;> ring)
      simp only [Gauge.sign, this]
      simp [List.replicate_succ, Gauge.sign]
    | false =>
      have := ih (p + (0, 1)) (fun a b ha hb => by
        have := h a (b + 1) (by simpa using ha) (by simp; omega)
        rw [← this]; congr 1; refine Prod.ext ?_ ?_ <;> simp <;> ring)
      simp only [Gauge.sign, this]
      rw [sign_flat_aux u _ _ p (fun a ha => by
        have := h a 0 (by simpa using ha) (by simp)
        simpa using this)]
      simp

/-- **No vortex.** If no plaquette of the rectangle is a vortex, all paths have the same sign: `N₊ N₋ = 0`. -/
theorem Np_mul_Nm_eq_zero (u : Gauge) (p : ℤ × ℤ) (i j : ℕ)
    (h : ∀ a b : ℕ, a < i → b < j → u.flux (p + ((a : ℤ), (b : ℤ))) = 1) :
    Np u p i j * Nm u p i j = 0 := by
  have key : ∀ l ∈ Paths i j, u.sign p l = u.sign p (List.replicate i true ++ List.replicate j false) := by
    rintro l ⟨rfl, rfl⟩
    exact sign_flat u l p h
  rcases Int.units_eq_one_or (u.sign p (List.replicate i true ++ List.replicate j false)) with hs | hs
  · have : Nm u p i j = 0 := by
      have he : {l | l ∈ Paths i j ∧ u.sign p l = -1} = ∅ := by
        ext l; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hl; rw [key l hl, hs]; decide
      rw [Nm, he, Set.ncard_empty]
    rw [this, mul_zero]
  · have : Np u p i j = 0 := by
      have he : {l | l ∈ Paths i j ∧ u.sign p l = 1} = ∅ := by
        ext l; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hl; rw [key l hl, hs]; decide
      rw [Np, he, Set.ncard_empty]
    rw [this, zero_mul]

/-- The sum of the signs of all directed paths is `N₊ - N₋`. -/
theorem sum_sign (u : Gauge) (p : ℤ × ℤ) (i j : ℕ) :
    ∑ l ∈ (paths_finite_card i j).1.toFinset, ((u.sign p l : ℤˣ) : ℤ) = (Np u p i j : ℤ) - Nm u p i j := by
  classical
  set F := (paths_finite_card i j).1.toFinset with hF
  have h1 : Np u p i j = (F.filter fun l => u.sign p l = 1).card := by
    rw [Np, ← Set.ncard_coe_finset]; congr 1; ext l; simp [hF]
  have h2 : Nm u p i j = (F.filter fun l => u.sign p l = -1).card := by
    rw [Nm, ← Set.ncard_coe_finset]; congr 1; ext l; simp [hF]
  rw [h1, h2, Finset.card_filter, Finset.card_filter]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rcases Int.units_eq_one_or (u.sign p l) with h | h <;> simp [h] <;> decide

/-- **As used in the proof of Lemma 4.1.** A vortex in the rectangle lowers `|sum of the signs|^2` below its vortex-free value
`binom (i+j) i ^ 2` by at least `4 (binom (i+j) i - 1)`. -/
theorem sum_sign_sq_le (u : Gauge) (p : ℤ × ℤ) (i j a b : ℕ) (ha : a < i) (hb : b < j)
    (hv : u.flux (p + ((a : ℤ), (b : ℤ))) = -1) :
    (∑ l ∈ (paths_finite_card i j).1.toFinset, ((u.sign p l : ℤˣ) : ℤ)) ^ 2
      ≤ ((i + j).choose i : ℤ) ^ 2 - 4 * (((i + j).choose i : ℤ) - 1) := by
  have h := four_Np_Nm u p i j a b ha hb hv
  rw [sum_sign]
  have h2 : ((i + j).choose i : ℤ) = Np u p i j + Nm u p i j := by exact_mod_cast (Np_add_Nm u p i j).symm
  rw [h2] at h ⊢
  nlinarith

end PLC2

#print axioms PLC2.Np_add_Nm
#print axioms PLC2.Np_Nm_pos
#print axioms PLC2.four_Np_Nm
#print axioms PLC2.Np_mul_Nm_eq_zero
#print axioms PLC2.sum_sign_sq_le
