/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.PictureCover
import KagomeFront.PictureFall

/-! # The three lines as data

`Line`: weights, losses, a constant allowance and an allowance `al` that depends on the start and on the length of the first ray.  Everything else (chains, pictures, dead nodes, the search) is the same for all
lines and is taken from `Pictures`. -/

namespace KagomeFront.Pic.Gen

open Cost

/-- a line of the paper: weights in units of `1/1000`, `h = 2 η`, losses in units of `10^-4`, allowances of Lemma 7.4.  `e`: four lists for the lengths `0, ..., 7` of the first ray (left start or shield; the same if
this ray is the last one; straight on at a tip; the same if this ray is the last one) -/
structure Line where
  w : List ℕ
  h : ℕ
  f₀ : ℕ
  f₁ : ℕ
  f₂ : ℕ
  s : ℕ
  allow : ℕ
  e : List (List ℕ)

/-- the allowance that depends on the start `kd` and on the length `L` of the first ray, with the period `2` from length `6` on -/
def Line.al (ℓ : Line) (kd : ℕ) (l : Bool) (L : ℕ) : ℕ := (ℓ.e.getD ((if kd = 1 then 2 else 0) + if l then 1 else 0) []).getD (if L < 8 then L else 6 + L % 2) 0

theorem Line.al_per (ℓ : Line) (kd : ℕ) (l : Bool) {L : ℕ} (hL : 6 ≤ L) : ℓ.al kd l (L + 2) = ℓ.al kd l L := by
  unfold Line.al
  rw [if_neg (show ¬ L + 2 < 8 by omega)]
  split_ifs with h1
  all_goals first
    | (have : L = 6 ∨ L = 7 := by omega
       rcases this with rfl | rfl <;> rfl)
    | rw [show (L + 2) % 2 = L % 2 by omega]

variable (ℓ : Line)

/-- losses of the steps of the units, in units of `10^-4` -/
def losses : ℕ → List ℕ
  | 0 => [ℓ.f₀, ℓ.f₁, ℓ.f₂]
  | 1 => [ℓ.f₀, ℓ.f₁, ℓ.f₂, ℓ.s, ℓ.s, ℓ.s]
  | 2 => [ℓ.s, ℓ.s, ℓ.s, ℓ.s, ℓ.s, ℓ.s]
  | _ => [ℓ.s, ℓ.s, ℓ.s]

/-- cost of the first run of a new plan with the allowance that belongs to its start and length (`kd = 1`: straight on at a tip, the dearest class) -/
def firstCost (kd : ℕ) (l : Bool) (L : ℕ) : ℕ :=
  (if kd = 1 then max (max (X ℓ.w l 2 L) (X ℓ.w l 3 L)) (max (X ℓ.w l 4 L) (X ℓ.w l 5 L)) else X ℓ.w l 0 L) + ℓ.al kd l L

/-- cost of a run; `h = true`: the largest value of `cost (L + 2 i) - 2 i η` (the costs have the period `2` from length `6` on) -/
def runCost (h : Bool) (f : ℕ → ℕ) (L : ℕ) : ℕ :=
  if h then max (max (f L) (f (L + 2) - ℓ.h)) (max (f (L + 4) - 2 * ℓ.h) (f (L + 6) - 3 * ℓ.h)) else f L

/-- cost of the rays behind the first corner; the ray number `k` (from `1`) is long -/
def restCost (last : Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, [L] => runCost ℓ (k == 1) (X ℓ.w last 1) L
  | k, L :: L' :: Ls => runCost ℓ (k == 1) (X ℓ.w false 1) L + restCost last (k - 1) (L' :: Ls)

def newCost (kd : ℕ) (last : Bool) (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | L :: Ls => runCost ℓ (k == 1) (firstCost ℓ kd (last && Ls.isEmpty)) L + restCost ℓ last (k - 1) Ls

/-- cost of the plan ahead: its first ray began at a corner of type `t` (`0` left, `1` right), `n` edges before the unit -/
def oldCost (b : Beg) (t n : ℕ) : ℕ :=
  match b.l with
  | [] => 0
  | L :: Ls => (if b.lone then (if n = 0 then lray ℓ.w t L else ltail ℓ.w t L n) else if n = 0 then ray ℓ.w t L else tip ℓ.w t n L) + restCost ℓ b.last 0 Ls

/-- a new plan after the loss of step `i`: first node `P`, first direction `d`, lengths `R` of the rays.  `kd = 0`: it starts at a node of the chain to the left; `kd = 1`: straight on at a tip;
`kd = 2`: at the right corner with which the present ray began, `N ≤ 2` edges before the front (the shield) -/
structure Plan (b : Beg) (A : ℕ → ℤ) (m T N i cost : ℕ) (kd : ℕ) (P : ℤ × ℤ) (d : ℤ) (R : List ℕ) : Prop where
  fits : Fits b.last (dirs 0 b.l) P (dirs d R)
  first : 1 ≤ R.headD 0
  /-- a ray between two corners has at least two edges (the costs have no meaning for shorter ones) -/
  two : ∀ q ∈ R.tail, 2 ≤ q
  cost_eq : newCost ℓ kd b.last (b.place d) R = cost
  /-- if a ray is long: the new plan has a parallel ray, everything before it is near, and the plan fits also when both rays are longer by any number `q` of edges -/
  long : b.lg ≠ 0 → 1 ≤ d + b.lg ∧ (∀ q ∈ nodes P (dirs d (R.take (b.place d - 1))), b.near q) ∧ ∀ q, Fits b.last (dirs 0 (raise (b.lg - 1) q b.l)) P (dirs d (raise (b.place d - 1) q R))
  start : (kd = 0 ∧ ∃ j, j ≤ m ∧ P = nd A j ∧ out A j < d ∧ d ≤ out A j + 3) ∨
    (kd = 1 ∧ ∃ j, j < m ∧ A j = out A j + 1 ∧ d = A j ∧ P = nd A j + u (A j) ∧ ¬ Known b A m (P + u d)) ∨
    (kd = 2 ∧ T = 1 ∧ N ≤ 2 ∧ N ≤ m ∧ P = nd A N ∧ (d = 2 ∨ d = 3) ∧ (N + i / 3 ≤ 1 ∨ N + i / 3 = 2 ∧ i % 3 = 0))
  /-- no node of the plan and no end of an overshoot is dead; the start at the shield is an exception -/
  alive : (∀ q ∈ (nodes P (dirs d R)).tail ++ tips P (dirs d R ++ [b.g - 1]), dead (if T = 1 then N else 3) i q = false) ∧ (kd ≠ 2 → dead (if T = 1 then N else 3) i P = false)

/-- **(8.1) for one chain and one class `(T, N)` of the present ray** (`T`: type of its first corner, `N = min 3` of the number of its edges that are cut): there are virtual plans `N_i`, one for every step
of the unit, with `Σ p_i (cost N_i + E - V) ≤ q (H - number of coarse edges)`; everything is multiplied by `10^(4 s)` and by `1000`.  (With `N = 1` and an even number of edges left no unit begins.) -/
def Solved (b : Beg) (A : ℕ → ℤ) (m T N : ℕ) : Prop :=
  let K := unitK b N
  let ps := probs (losses ℓ K)
  (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧ (∀ i, i < ps.length → ∃ kd P d R, Plan ℓ b A m T N i (cs.getD i 0) kd P d R) ∧
    (List.zipWith (fun p c => p * (c + ℓ.allow)) ps cs).sum + full (losses ℓ K) * (1000 * edgesK K) ≤
      oldCost ℓ b T N * ps.sum + full (losses ℓ K) * H ℓ.w K T N (if b.lone then 4 else b.l.headD 0 - 1)

/-- one line of the table of plans -/
def entB (b : Beg) (E r : ℕ) : Bool :=
  let P : ℤ × ℤ := (((E / 2 ^ 56 % 16384 / 128 : ℕ) : ℤ) - 64, ((E / 2 ^ 56 % 16384 % 128 : ℕ) : ℤ) - 64)
  let d : ℤ := ((E / 2 ^ 70 % 4096 : ℕ) : ℤ) - 600
  let kd := min 2 (E / 2 ^ 82)
  let R := digs 20 r
  Item.passes ⟨b.last, b.lg, P, d, b.l, R⟩ && box P && (newCost ℓ kd b.last (b.place d) R == E % 2 ^ 32) && (R.tail.all fun q => Nat.ble 2 q) &&
    (b.lg == 0 || (decide (1 ≤ d + b.lg) && (nodes P (dirs d (R.take (b.place d - 1)))).all fun q => decide (b.near q))) &&
    (List.range 24).all fun c => !((E / 2 ^ 32).testBit c) ||
      ((bits ((if kd = 2 then [] else [P]) ++ (nodes P (dirs d R)).tail ++ tips P (dirs d R ++ [b.g - 1])) / 2 ^ 7168 &&& zoneT.getD c 0 == 0) &&
        (!(kd == 2) || Nat.ble (c / 6 + c % 6 / 3) 1 || (c / 6 + c % 6 / 3 == 2 && c % 6 % 3 == 0)))

def psB (b : Beg) (n : ℕ) (ps : List ℕ) : Bool := if unitK b n == 3 && n == 1 then ps == [] else ps == probs (losses ℓ (unitK b n))

def rhsB (b : Beg) (ty n v : ℕ) : Bool :=
  (unitK b n == 3 && n == 1) || Nat.ble (v + ℓ.allow * (probs (losses ℓ (unitK b n))).sum + full (losses ℓ (unitK b n)) * (1000 * edgesK (unitK b n)))
    (oldCost ℓ b ty n * (probs (losses ℓ (unitK b n))).sum + full (losses ℓ (unitK b n)) * H ℓ.w (unitK b n) ty n (if b.lone then 4 else b.l.headD 0 - 1))

def checkPlans (D : Data) : Bool := (List.range D.len).all fun j => entB ℓ D.b (look 84 D.T j) (D.rays.getD j 0)

def checkSides (D : Data) : Bool := (List.range 8).all fun c => psB ℓ D.b (c % 4) (D.ps.getD c []) && rhsB ℓ D.b (c / 4) (c % 4) (D.rhs.getD c 0)

/-- the three tests of the data of one beginning -/
def Checked (D : Data) : Prop := checkPlans ℓ D = true ∧ checkSides ℓ D = true ∧ checkTree D = true ∧ decide (D.b.near (0, 0)) = true

/-- what follows from the tests for every chain -/
def Decided (b : Beg) : Prop := ∀ A : ℕ → ℤ, (∀ j, j < 34 → (∀ i, i ≤ j → b.near (nd A i)) → Legal b A j) → ∀ r T N, Class A r T N →
  ∃ m, m ≤ 34 ∧ (∀ i, i ≤ m → b.near (nd A i)) ∧ Solved ℓ b A m T N

/-! ## The lines of the paper -/

def lA : Line := ⟨wA, 1232354, 140, 220, 300, 434, 75548, []⟩

/-- line A with the allowance by the length of the first ray -/
def lineA : Line := ⟨wA, 1232354, 140, 220, 300, 434, 0, [[0, 0, 0, 0, 62364, 75424, 72892, 75548], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]⟩

/-- line B with the allowance by the length of the first ray -/
def lineB : Line := ⟨wB, 305338, 140, 220, 300, 438, 0, [[0, 0, 0, 208, 15874, 19450, 18556, 19416], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]⟩

/-- line C with the allowance by the length of the first ray -/
def lineC : Line := ⟨wC, 237762, 111, 220, 295, 440, 0, [[0, 0, 0, 220, 12914, 15784, 15116, 15802], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0]]⟩

theorem losses_lA (K : ℕ) : losses lA K = Pic.losses K := by rcases K with _ | _ | _ | K <;> rfl

theorem newCost_lA (kd : ℕ) (last : Bool) (k : ℕ) (R : List ℕ) : newCost lA kd last k R = Pic.newCost kd last k R := by
  have r : ∀ (R : List ℕ) (k : ℕ), restCost lA last k R = Pic.restCost last k R := by
    intro R
    induction R with
    | nil => intro k; rfl
    | cons L R ih =>
      intro k
      cases R with
      | nil => rfl
      | cons L' R => change Pic.runCost (k == 1) (X wA false 1) L + restCost lA last (k - 1) (L' :: R) = Pic.runCost (k == 1) (X wA false 1) L + Pic.restCost last (k - 1) (L' :: R); rw [ih]
  cases R with
  | nil => rfl
  | cons L R =>
    change Pic.runCost (k == 1) (firstCost lA kd (last && R.isEmpty)) L + restCost lA last (k - 1) R = Pic.runCost (k == 1) (Pic.firstCost kd (last && R.isEmpty)) L + Pic.restCost last (k - 1) R
    rw [r]
    have : firstCost lA kd (last && R.isEmpty) = Pic.firstCost kd (last && R.isEmpty) := by
      funext L
      have z : lA.al kd (last && R.isEmpty) L = 0 := rfl
      unfold firstCost Pic.firstCost
      rw [z]; rfl
    rw [this]

end KagomeFront.Pic.Gen
