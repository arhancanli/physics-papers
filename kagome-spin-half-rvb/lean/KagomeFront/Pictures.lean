/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.Listed
import KagomeFront.Costs

/-! # The tree of pictures (Proposition 8.5, short rays and long rays)

First part: what is said.  The lost edge starts at the front `O = (0, 0)` in the direction `0`; `Beg` is a beginning of the plan `F` ahead; `A 0, A 1, ...` are the directions of the chain,
read backwards from the front; `Legal` is what is known of every chain; `Solved` says that (8.1) holds with virtual plans that start at the last `m` edges of the chain.
Second part: a program that goes through all chains, step by step backwards, with hints for the plans.  `PictureSound` proves: if the program accepts, every legal chain is solved.
So the completeness of the list of pictures is a theorem, not a claim about a program. -/

namespace KagomeFront.Pic

open Cost

/-! ## What is said -/

/-- nodes of the chain, backwards from the front -/
def nd (A : ℕ → ℤ) : ℕ → ℤ × ℤ
  | 0 => (0, 0)
  | m + 1 => nd A m - u (A m)

/-- the direction in which the path leaves `nd A m` (the lost edge has the direction `0`) -/
def out (A : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => A m

/-- a beginning of a plan: the lengths of its first rays; `last`: the last of them is the last ray of the plan, up to the target line; `lg = 0`: these are the true lengths; `lg = a + 1`: the ray
number `a` (from `0`) stands for all longer rays of the same parity (Lemma 8.4) -/
structure Beg where
  last : Bool
  l : List ℕ
  lg : ℕ

namespace Beg

variable (b : Beg)

/-- final direction of the known rays -/
def g : ℤ := 1 - b.l.length
/-- the known rays, and what always follows: at least two edges of the next ray, or the prolonged last ray -/
def path : List ℤ := dirs 0 b.l ++ if b.last then List.replicate 25 b.g else List.replicate 2 (b.g - 1)
/-- the plan has one ray only -/
def lone : Bool := b.last && b.l.length == 1

/-- node at which the long ray begins, and its number of edges -/
def org : ℤ × ℤ := lastNode (0, 0) (dirs 0 (b.l.take (b.lg - 1)))
def len : ℤ := (b.l.getD (b.lg - 1) 0 : ℕ)
/-- direction of the long ray -/
def way : ℤ := 1 - (b.lg : ℤ)
/-- coordinates of Lemma 8.3: `x`, `s = x + y`, `y` -/
def cx (q : ℤ × ℤ) : ℤ := advance b.way q - advance b.way b.org
def cs (q : ℤ × ℤ) : ℤ := advance (b.way + 1) q - advance (b.way + 1) b.org
def cy (q : ℤ × ℤ) : ℤ := advance (b.way + 2) q - advance (b.way + 2) b.org
/-- the nodes that do not see that the ray is longer -/
def near (q : ℤ × ℤ) : Prop := b.lg = 0 ∨ (b.cx q < b.len ∧ b.cs q < b.len)
instance (q : ℤ × ℤ) : Decidable (b.near q) := by unfold near; infer_instance
/-- the target line can be used to exclude nodes (it is not moved by the long ray) -/
def fixed : Prop := b.last = true ∧ b.lg ≠ b.l.length
instance : Decidable b.fixed := by unfold fixed; infer_instance
/-- no node of the chain is here: less than eight steps before the target line, or in the strip of Lemma 8.3 -/
def shut (q : ℤ × ℤ) : Prop :=
  (b.fixed ∧ advance b.g (lastNode (0, 0) (dirs 0 b.l)) < advance b.g q + 8) ∨ (b.lg ≠ 0 ∧ 1 ≤ b.cy q ∧ b.cy q ≤ 4 ∧ 7 ≤ b.cs q ∧ b.cs q ≤ b.len)

end Beg

/-- ends of the overshoots at the right corners of a path -/
def tips : ℤ × ℤ → List ℤ → List (ℤ × ℤ)
  | P, d :: e :: ds => if e = d - 1 then (P + u d + u d) :: tips (P + u d) (e :: ds) else tips (P + u d) (e :: ds)
  | _, _ => []

/-- nodes and tips of the plan ahead (the near ones, if a ray is long); no other piece of the chain meets them -/
def Beg.known (b : Beg) : List (ℤ × ℤ) := (nodes (0, 0) b.path ++ tips (0, 0) b.path).filter fun q => decide (b.near q)

/-- what is occupied when the chain is known back to `nd A m`: the plan ahead, the nodes, and at every corner the end of the older line (at a right corner this is the tip) -/
def Known (b : Beg) (A : ℕ → ℤ) (m : ℕ) (q : ℤ × ℤ) : Prop :=
  q ∈ b.known ∨ (∃ j, j ≤ m ∧ q = nd A j) ∨ ∃ j, j < m ∧ A j ≠ out A j ∧ q = nd A j + u (A j)

/-- the step from `nd A m` back to `nd A (m + 1)` is that of a chain -/
structure Legal (b : Beg) (A : ℕ → ℤ) (m : ℕ) : Prop where
  /-- a right corner turns by 60 degrees, a left corner by 60 or 120 -/
  turn : A m = out A m ∨ A m = out A m + 1 ∨ A m = out A m - 1 ∨ A m = out A m - 2
  free : ¬ Known b A m (nd A (m + 1))
  line : A m ≠ out A m → ¬ Known b A m (nd A m + u (A m))
  /-- rays between two right corners have at least two edges -/
  two : A m = out A m + 1 → (m = 0 → b.l.headD 0 ≠ 1 ∨ b.lone = true) ∧ ∀ j, m = j + 1 → A j ≠ out A j + 1
  /-- the rays of the chain near the front have directions `≥ g - 1`, if `g` is known -/
  low : b.last = true → b.g - 1 ≤ A m
  /-- see `Beg.shut` -/
  open_ : ¬ b.shut (nd A (m + 1))

/-- dead nodes after the loss of step `i % 3` of the edge number `i / 3` of the unit; `c`: the ray began with a right corner `c ≤ 2` edges before the unit; `c = 3`: all other rays.  Half-planes and
shield of Lemma 6.1 (iii), (iv) -/
def dead (c i : ℕ) (q : ℤ × ℤ) : Bool :=
  let x := q.1 - (i / 3 : ℕ)
  let y := q.2
  let a : ℤ := if i % 3 = 0 then -3 else -2
  let b : ℤ := if i % 3 = 2 then 4 else 3
  let m := if c = 3 then 3 else min 3 (c + i / 3)
  decide (a < x) && decide (a < x + y) && decide (y < 3) && decide (-3 < y) && decide (x + y < b) && decide (x < b) &&
    !(m == 0 && (if i % 3 = 0 then decide (x < 0) else decide (x = -1))) && !(m == 1 && i % 3 == 0 && decide (x = -2))

/-- cost of the first run of a new plan (`kd = 1`: straight on at a tip, the dearest class) -/
def firstCost (kd : ℕ) (l : Bool) (L : ℕ) : ℕ :=
  if kd = 1 then max (max (X wA l 2 L) (X wA l 3 L)) (max (X wA l 4 L) (X wA l 5 L)) else X wA l 0 L

/-- cost of a run; `h = true`: the largest value of `cost (L + 2 i) - 2 i η` (the costs have the period `2` from length `6` on) -/
def runCost (h : Bool) (f : ℕ → ℕ) (L : ℕ) : ℕ :=
  if h then max (max (f L) (f (L + 2) - 1232354)) (max (f (L + 4) - 2 * 1232354) (f (L + 6) - 3 * 1232354)) else f L

/-- cost of the rays behind the first corner; the ray number `k` (from `1`) is long -/
def restCost (last : Bool) : ℕ → List ℕ → ℕ
  | _, [] => 0
  | k, [L] => runCost (k == 1) (X wA last 1) L
  | k, L :: L' :: Ls => runCost (k == 1) (X wA false 1) L + restCost last (k - 1) (L' :: Ls)

def newCost (kd : ℕ) (last : Bool) (k : ℕ) : List ℕ → ℕ
  | [] => 0
  | L :: Ls => runCost (k == 1) (firstCost kd (last && Ls.isEmpty)) L + restCost last (k - 1) Ls

/-- number (from `1`) of the long ray of a new plan with the first direction `d`: it is parallel to the long ray of the old plan; `0`: there is none -/
def Beg.place (b : Beg) (d : ℤ) : ℕ := if b.lg = 0 then 0 else (d + b.lg).toNat

/-- cost of the plan ahead: its first ray began at a corner of type `t` (`0` left, `1` right), `n` edges before the unit -/
def oldCost (b : Beg) (t n : ℕ) : ℕ :=
  match b.l with
  | [] => 0
  | L :: Ls => (if b.lone then (if n = 0 then lray wA t L else ltail wA t L n) else if n = 0 then ray wA t L else tip wA t n L) + restCost b.last 0 Ls

/-- the unit that begins at the front: number `0, ..., 3` as in Section 8.1; the first ray has `L` edges left -/
def unitK (b : Beg) (n : ℕ) : ℕ := if b.lone then (if n = 0 then 0 else 2) else if n = 0 then (if b.l.headD 0 % 2 = 1 then 1 else 0) else if b.l.headD 0 % 2 = 1 then 2 else 3

/-- losses of the steps of the units, in units of `10^-4` (line A) -/
def losses : ℕ → List ℕ
  | 0 => [140, 220, 300]
  | 1 => [140, 220, 300, 434, 434, 434]
  | 2 => [434, 434, 434, 434, 434, 434]
  | _ => [434, 434, 434]

/-- `10^(4 s)` times the probability that the steps before are cut and this one is lost -/
def probs : List ℕ → List ℕ
  | [] => []
  | f :: fs => f * 10000 ^ fs.length :: (probs fs).map (fun p => (10000 - f) * p)

/-- `10^(4 s)` times the probability that all steps are cut -/
def full (fs : List ℕ) : ℕ := (fs.map (fun f => 10000 - f)).prod

/-- coarse edges of a unit -/
def edgesK : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 2
  | _ => 1

/-- the allowance `E` of Lemma 7.4 for line A (`lineA`) -/
def allow : ℕ := 75548

/-- a new plan after the loss of step `i`: first node `P`, first direction `d`, lengths `R` of the rays.  `kd = 0`: it starts at a node of the chain to the left; `kd = 1`: straight on at a tip;
`kd = 2`: at the right corner with which the present ray began, `N ≤ 2` edges before the front (the shield) -/
structure Plan (b : Beg) (A : ℕ → ℤ) (m T N i cost : ℕ) (kd : ℕ) (P : ℤ × ℤ) (d : ℤ) (R : List ℕ) : Prop where
  fits : Fits b.last (dirs 0 b.l) P (dirs d R)
  first : 1 ≤ R.headD 0
  /-- a ray between two corners has at least two edges (the costs have no meaning for shorter ones) -/
  two : ∀ q ∈ R.tail, 2 ≤ q
  cost_eq : newCost kd b.last (b.place d) R = cost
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
  let ps := probs (losses K)
  (K = 3 ∧ N = 1) ∨ ∃ cs : List ℕ, cs.length = ps.length ∧ (∀ i, i < ps.length → ∃ kd P d R, Plan b A m T N i (cs.getD i 0) kd P d R) ∧
    (List.zipWith (fun p c => p * (c + allow)) ps cs).sum + full (losses K) * (1000 * edgesK K) ≤
      oldCost b T N * ps.sum + full (losses K) * H wA K T N (if b.lone then 4 else b.l.headD 0 - 1)

/-- class of the present ray of a chain that goes straight for exactly `r` edges before the front -/
structure Class (A : ℕ → ℤ) (r T N : ℕ) : Prop where
  straight : ∀ j, j < r → A j = 0
  corner : A r ≠ 0
  N : N = min r 3
  T : T = if A r = 1 then 1 else 0

/-! ## The program -/

/-- number of a node with coordinates of modulus below `64` -/
def cod (p : ℤ × ℤ) : ℕ := (128 * (p.1 + 64) + (p.2 + 64)).toNat
def box (p : ℤ × ℤ) : Bool := decide (-63 ≤ p.1) && decide (p.1 ≤ 63) && decide (-63 ≤ p.2) && decide (p.2 ≤ 63)
/-- the set of the nodes of a list as a number -/
def bits : List (ℤ × ℤ) → ℕ
  | [] => 0
  | p :: ps => (if box p then 2 ^ cod p else 0) ||| bits ps

/-- `k n`; the kernel computes the number `n` first and hands on the result.  (From here on the functions are written for the kernel: numbers only, and `Nat.add` in place of `+`.) -/
noncomputable def force {α : Type} (n : ℕ) (k : ℕ → α) : α := Nat.rec (k 0) (fun m _ => k (Nat.succ m)) n

theorem force_eq {α : Type} (n : ℕ) (k : ℕ → α) : force n k = k n := by cases n <;> rfl

/-- one step from the node `p` in the direction `D - 600` -/
def fw (D p : ℕ) : ℕ := Nat.sub (Nat.add p (Nat.mod (Nat.div 8980742256526080 (Nat.pow 512 (Nat.mod D 6))) 512)) 128

/-- number `j` of a list of numbers below `2^w` that is written as one number -/
def look (w T j : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul w j)) (Nat.pow 2 w)

def clr (occ q : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight occ q) 1) 0

/-- the start `a` nodes before the last known one; `E = cost + 2^32 (mask + 2^24 (P + 2^14 (D + 2^12 kd)))`, `hist`: the nodes, the last one first, each with the direction in which the path leaves it -/
noncomputable def startB (m hist occ ty n E a : ℕ) : Bool :=
  force (Nat.mod (Nat.shiftRight E 56) 16384) fun P => force (Nat.mod (Nat.shiftRight E 70) 4096) fun Dn => force (look 26 hist a) fun e =>
    match Nat.shiftRight E 82 with
    | 0 => Nat.ble a m && (Nat.beq (Nat.mod e 16384) P && (Nat.ble (Nat.succ (Nat.div e 16384)) Dn && Nat.ble Dn (Nat.add (Nat.div e 16384) 3)))
    | 1 => Nat.ble 1 a && (Nat.ble a m && (Nat.beq (Nat.div (look 26 hist (Nat.sub a 1)) 16384) Dn && (Nat.beq (Nat.succ (Nat.div e 16384)) Dn &&
        (Nat.beq (fw Dn (Nat.mod e 16384)) P && clr occ (fw Dn P)))))
    | _ => Nat.beq ty 1 && (Nat.ble n 2 && (Nat.ble n m && (Nat.beq P (Nat.sub 8256 (Nat.mul 128 n)) && (Nat.beq Dn 602 || Nat.beq Dn 603))))

/-- the sum of (8.1): `v` has one digit (base `2^16`) for every step, plan and start -/
noncomputable def sumB (T len m hist occ ty n base rhs : ℕ) : List ℕ → ℕ → ℕ → ℕ → Bool
  | [], _, _, acc => Nat.ble acc rhs
  | p :: ps, i, v, acc => force (Nat.div (Nat.mod v 65536) 32) fun j => force (look 84 T j) fun E =>
      cond (Nat.ble (Nat.succ j) len && (!(clr (Nat.shiftRight E 32) (Nat.add base i)) && startB m hist occ ty n E (Nat.mod v 32)))
        (force (Nat.add acc (Nat.mul p (Nat.mod E 4294967296))) fun acc' => force (Nat.div v 65536) fun v' => sumB T len m hist occ ty n base rhs ps (Nat.succ i) v' acc') false

/-- data for one beginning -/
structure Data where
  b : Beg
  /-- the plans, `len` numbers below `2^84` -/
  T : ℕ
  len : ℕ
  /-- lengths of their rays -/
  rays : List ℕ
  /-- for the eight classes `4 T + N`: the probabilities of the unit (nothing if no unit begins), and the right side without the constant part of the left side -/
  ps : List (List ℕ)
  rhs : List ℕ
  /-- one number for every solved picture: `z + 4096 v`, `v` the plans, `z` the number of pictures before it that have to be continued -/
  hint : List ℕ

noncomputable def famB (D : Data) (m hist occ ty n v : ℕ) : Bool :=
  force (Nat.add (Nat.mul 4 ty) n) fun c => force (D.rhs.getD c 0) fun rhs => force D.T fun T => force D.len fun len =>
    sumB T len m hist occ ty n (Nat.mul 6 (cond (Nat.beq ty 1) n 3)) rhs (D.ps.getD c []) 0 v 0

noncomputable def leaf (D : Data) (m hist occ n t v : ℕ) : Bool :=
  cond (Nat.beq t 2) (Nat.beq n 3 && (famB D m hist occ 0 3 (Nat.mod v 79228162514264337593543950336) && famB D m hist occ 1 3 (Nat.div v 79228162514264337593543950336))) (famB D m hist occ t n v)

/-- `128` plus the advance of a node, for the final directions `0, ..., 5` -/
def val (c q : ℕ) : ℕ :=
  match c with
  | 0 => Nat.add (Nat.div q 128) 64
  | 1 => Nat.add (Nat.div q 128) (Nat.mod q 128)
  | 2 => Nat.add (Nat.mod q 128) 64
  | 3 => Nat.sub 192 (Nat.div q 128)
  | 4 => Nat.sub 256 (Nat.add (Nat.div q 128) (Nat.mod q 128))
  | _ => Nat.sub 192 (Nat.mod q 128)

/-- the numbers of a beginning for `low`, `shut` and `near` -/
structure Par where
  (gl w gc lim lf c0 c1 c2 X S S7 Y : ℕ)

def cl (g : ℤ) : ℕ := (g % 6).toNat

def Beg.par (b : Beg) : Par :=
  ⟨if b.last then (b.g + 599).toNat else 0, if b.fixed then 1 else 0, cl b.g, (advance b.g (lastNode (0, 0) (dirs 0 b.l)) + 128).toNat, if b.lg = 0 then 0 else 1, cl b.way, cl (b.way + 1), cl (b.way + 2),
    (advance b.way b.org + b.len + 128).toNat, (advance (b.way + 1) b.org + b.len + 128).toNat, (advance (b.way + 1) b.org + 7 + 128).toNat, (advance (b.way + 2) b.org + 128).toNat⟩

/-- the numbers in `par` are not negative -/
def Beg.small (b : Beg) : Prop := b.lg = 0 ∨ (-128 ≤ advance (b.way + 1) b.org ∧ -128 ≤ advance (b.way + 2) b.org)
instance (b : Beg) : Decidable b.small := by unfold Beg.small; infer_instance

/-- the node may belong to the chain -/
def gate (P : Par) (q : ℕ) : Bool :=
  (Nat.beq P.w 0 || Nat.ble (Nat.add (val P.gc q) 8) P.lim) &&
    (Nat.beq P.lf 0 || !(Nat.ble (Nat.succ P.Y) (val P.c2 q) && (Nat.ble (val P.c2 q) (Nat.add P.Y 4) && (Nat.ble P.S7 (val P.c1 q) && Nat.ble (val P.c1 q) P.S))))

/-- the node is near -/
def stay (P : Par) (q : ℕ) : Bool := Nat.beq P.lf 0 || (Nat.ble (Nat.succ (val P.c0 q)) P.X && Nat.ble (Nat.succ (val P.c1 q)) P.S)

/-- all numbers computed first -/
noncomputable def forcePar {α : Type} (P : Par) (k : Par → α) : α :=
  force P.gl fun gl => force P.w fun w => force P.gc fun gc => force P.lim fun lim => force P.lf fun lf => force P.c0 fun c0 => force P.c1 fun c1 => force P.c2 fun c2 => force P.X fun X =>
    force P.S fun S => force P.S7 fun S7 => force P.Y fun Y => k ⟨gl, w, gc, lim, lf, c0, c1, c2, X, S, S7, Y⟩

theorem forcePar_eq {α : Type} (P : Par) (k : Par → α) : forcePar P k = k P := by unfold forcePar; simp only [force_eq]

/-- the state behind the first `m` edges, seen backwards: last known node `p`; direction `cu - 600` in which the path leaves it; occupied nodes; `hist`; whether there is a right corner directly in front;
length `n ≤ 3` of the present ray as far as it is known and type `t` of its corner (`2`: not reached yet) -/
abbrev Run := (m p cu occ hist : ℕ) → (pr : Bool) → (n t : ℕ) → List ℕ → Option (List ℕ)

/-- one more edge, of direction `Dn - 600`; `kind = 0`: straight on, `1`: a right corner, `2`: a left corner -/
noncomputable def child (D : Data) (W : Par) (rec : Run) (m p occ hist n t : ℕ) (kind : ℕ) (ok : Bool) (Dn : ℕ) (hs : List ℕ) : Option (List ℕ) :=
  force Dn fun Dn => force (fw (Nat.add Dn 3) p) fun q => force (fw Dn p) fun x =>
  cond (ok && (clr occ q && ((Nat.beq kind 0 || clr occ x) && (Nat.ble W.gl Dn && gate W q))))
    (cond (stay W q) (match hs with
      | [] => none
      | h :: ht =>
        force (Nat.lor (Nat.lor occ (Nat.pow 2 q)) (cond (Nat.beq kind 0) 0 (Nat.pow 2 x))) fun occ' =>
        force (Nat.add (Nat.mul hist 67108864) (Nat.add q (Nat.mul 16384 Dn))) fun hist' =>
        force (cond (Nat.beq t 2) (cond (Nat.beq kind 0) (cond (Nat.beq n 3) 3 (Nat.succ n)) n) n) fun n' =>
        force (cond (Nat.beq t 2) (cond (Nat.beq kind 0) 2 (cond (Nat.beq kind 1) 1 0)) t) fun t' =>
        cond (Nat.beq (Nat.mod h 4096) 0) (cond (leaf D (Nat.succ m) hist' occ' n' t' (Nat.div h 4096)) (some ht) none)
          (force (Nat.pred h) fun h' => rec (Nat.succ m) q Dn occ' hist' (Nat.beq kind 1) n' t' (h' :: ht))) none)
    (some hs)

noncomputable def run (D : Data) (W : Par) (fuel : ℕ) : Run :=
  Nat.rec (fun _ _ _ _ _ _ _ _ _ => none) (fun _ rec m p cu occ hist pr n t hs =>
    (child D W rec m p occ hist n t 0 true cu hs).bind fun h1 => (child D W rec m p occ hist n t 1 (!pr) (Nat.succ cu) h1).bind fun h2 =>
      (child D W rec m p occ hist n t 2 true (Nat.pred cu) h2).bind fun h3 => child D W rec m p occ hist n t 2 true (Nat.pred (Nat.pred cu)) h3) fuel

/-- lengths of the rays from the digits (base `100`) -/
def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, c => if c = 0 then [] else c % 100 :: digs k (c / 100)

/-- the dead nodes for the class `c = 6 cl + i` as a number -/
def square : List (ℤ × ℤ) := (List.range 256).map fun k => (((k / 16 : ℕ) : ℤ) - 8, ((k % 16 : ℕ) : ℤ) - 8)
def zone (c : ℕ) : ℕ := bits (square.filter (fun q => dead (c / 6) (c % 6) q))

/-- the same numbers, written down (divided by `2^7168`) -/
def zoneT : List ℕ := [671973615360237228837937667844535483512181414416081891738401166846214887634251899639086690030172008054351747614651171731037237020742336444143129503930976352252358990054490868281322924038303304841327257624333985591278311517227520615364208442624194147376093834595464793806905443444383970511818248035165273736753316457167685950737193958008886929229887969769028995994679332745665758300484180564446300887580672,
  671973615360237228837937667844535483512181414416081891738401166846214887634251070599457143285879236233411586929361496746999803094625546576180649149260105843311489520322849781819390637767371063179738204967745653381197064230341363350427569907254357331559944978141353179992771725355972946148017418052513166195459776705822946993194422000017412307709801612102765011856307497548190344258829672193538781932945408,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774530964219649473657388782145028051703916703369766129892450290868815613048522246810565965946501599222596922063118274871659725440448102392247984935220997074567565065470795195694636640415675069675148702757286272832240021104190267958998236923477500572648098201547677988955952197109061640993636352,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774530964219649473657388782145028051703916703369766129892450290868815613048522246810565965946501599222596922063118274871659725440448102392247984935220997074567565065470795195694636640415675069675148702757286272832240021104190267958998236923477500572648098201547677988955952197109061640993636352,
  228660772343201815368042435238106181804290263616581347034870432968225156336900993422045949584172446883479920494767580568781541184521650360909262110089709876235916573234765733665716943441224756026833699014980435377770717577970339136182412959328445323047842012893921375758636364813324986938489912854605338993453362749365390380922510679199389139706254363599014563137731495195391044933181338921843337694361728275527219215778525173400711864977981440,
  77809228834914578085029424614655387553173647765548079841913409918150601475962242987423740111178542234892681623864307171966066555114067831244518542813477328149089058913471611150263976528972532547415685453207390639021639112938098698437031871220504770483676302501902224075498496198679828362231456542125901327474703832497469677258721720544959973080688805364169486769101937881064319169684744798687709780440891720590237613997306301346898071957229677264163773330387754845577812911434235904,
  671973615360237228837937667844535483512181414416081891738401166846214887634251899639086690030172008054351747614651244820892322520735439094511038567843307923953790952610942377579752021153484053037095749737328100668222501304099256180375584386398183170581443169500187138707551928027133644059542278957581449139115962454118780088578746599993327390791981067496145013236775540786689040382087294278871240243412992,
  671973615360237228837937667844535483512181414416081891738401166846214887634251070599457143285879236233411586929361564964197882894619109049857364275578281976899492685375537857164591128408206428162455464273206827453011641364754983211104854121443413753218271024052427368566708444299872641459226513580101596570998246302977301521846537799202890071834421836648073294615597291719812074201659244993668725331722240,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774599181417729273650951255821743178022092836957769294945138366214016103689357611793283225251962773294411499197531894732337009654637158813906310981132071263141501784414694891005845735943263500050687172354440627360892136903375745723122857148022808855407387995719299718898781769909191584392413184,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774599181417729273650951255821743178022092836957769294945138366214016103689357611793283225251962773294411499197531894732337009654637158813906310981132071263141501784414694891005845735943263500050687172354440627360892136903375745723122857148022808855407387995719299718898781769909191584392413184,
  228660772343201815368042435238106181804290263616581347034870432968225156336900993422045949584172446883479920494767580568781541184521650360909262110089709876235916573234765733665716943441224756026833699014980435377770717577970339136182412959328445323047842012893921375758636364813324986938489912854605338993453362749365390380922510679199389139706254363599014563137731495195391044933181338921843337694361728275527219215778525173400711864977981440,
  77809228834914578085029424614655387553173647765548079841913409918150601475962242987423740111178542234892681623864307171966066555114067831244518542813477328149089058913471611150263976528972532547415685453207390639021639112938098698437031871220504770483676302501902224075498496198679828362231456542125901327474703832497469677258721720544959973080688805364169486769101937881064319169684744798687709780440891720590237613997306301346898071957229677264163773330387754845577812911434235904,
  671973615360237228837937667844535483512181414416081891738401166846214887634251899639086690030172008054351747614651244820892322520735439094511038567843308124426118381935670808511239556877353488089269954931895806758370417481547293650704699803388043942980071175016751671705592448805158943573179182072763740091173306044238935943063462467602157743643414782776202635453507872300564287545172601790380985563480064,
  671973615360237228837937667844535483512181414416081891738401166846214887634251070599457143285879236233411586929361564964197882894619109049857364275578281976899492685375537857164591128408206428162455464273206827453011641364754983211104854121443413753218271024052427368566708444299872641459226513580101596570998246302977301521846537799202890071834421836648073294615597291719812074201659244993668725331722240,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774599181417729273650951255821743178022092836957769294945138366214016103689357611793283225251962773294411499197531894732337009654637158813906310981132071263141501784414694891005845735943263500050687172354440627360892136903375745723122857148022808855407387995719299718898781769909191584392413184,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774599181417729273650951255821743178022092836957769294945138366214016103689357611793283225251962773294411499197531894732337009654637158813906310981132071263141501784414694891005845735943263500050687172354440627360892136903375745723122857148022808855407387995719299718898781769909191584392413184,
  228660772343201815368042435238106181804290263616581347034870432968225156336900993422045949584172446883479920494767580568781541184521650360909262110089709876235916573234765733665716943441224756026833699014980435377770717577970339136182412959328445323047842012893921375758636364813324986938489912854605338993453362749365390380922510679199389139706254363599014563137731495195391044933181338921843337694361728275527219215778525173400711864977981440,
  77809228834914578085029424614655387553173647765548079841913409918150601475962242987423740111178542234892681623864307171966066555114067831244518542813477328149089058913471611150263976528972532547415685453207390639021639112938098698437031871220504770483676302501902224075498496198679828362231456542125901327474703832497469677258721720544959973080688805364169486769101937881064319169684744798687709780440891720590237613997306301346898071957229677264163773330387754845577812911434235904,
  671973615360237228837937667844535483512181414416081891738401166846214887634251899639086690030172008054351747614651244820892322520735439094511038567843308124426118381935670808511239556877353488089269954931895806758370417481547293650704699803388043942980071175016751671705592448805158943573179182072763740091173306044238935943063462467602157743643414782776202635453507872300564287545172601790380985563480064,
  671973615360237228837937667844535483512181414416081891738401166846214887634251070599457143285879236233411586929361564964197882894619109049857364275578281976899492685375537857164591128408206428162455464273206827453011641364754983211104854121443413753218271024052427368566708444299872641459226513580101596570998246302977301521846537799202890071834421836648073294615597291719812074201659244993668725331722240,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774599181417729273650951255821743178022092836957769294945138366214016103689357611793283225251962773294411499197531894732337009654637158813906310981132071263141501784414694891005845735943263500050687172354440627360892136903375745723122857148022808855407387995719299718898781769909191584392413184,
  228660772343201815368042435238106181804290263616581347034870432968225156336901275529613363008310573299396092621147345200347829709345913581903142341195774599181417729273650951255821743178022092836957769294945138366214016103689357611793283225251962773294411499197531894732337009654637158813906310981132071263141501784414694891005845735943263500050687172354440627360892136903375745723122857148022808855407387995719299718898781769909191584392413184,
  228660772343201815368042435238106181804290263616581347034870432968225156336900993422045949584172446883479920494767580568781541184521650360909262110089709876235916573234765733665716943441224756026833699014980435377770717577970339136182412959328445323047842012893921375758636364813324986938489912854605338993453362749365390380922510679199389139706254363599014563137731495195391044933181338921843337694361728275527219215778525173400711864977981440,
  77809228834914578085029424614655387553173647765548079841913409918150601475962242987423740111178542234892681623864307171966066555114067831244518542813477328149089058913471611150263976528972532547415685453207390639021639112938098698437031871220504770483676302501902224075498496198679828362231456542125901327474703832497469677258721720544959973080688805364169486769101937881064319169684744798687709780440891720590237613997306301346898071957229677264163773330387754845577812911434235904]

theorem zoneT_ok : (List.range 24).all (fun c => zoneT.getD c 0 * 2 ^ 7168 == zone c) = true := by decide +kernel

/-- one line of the table of plans -/
def entB (b : Beg) (E r : ℕ) : Bool :=
  let P : ℤ × ℤ := (((E / 2 ^ 56 % 16384 / 128 : ℕ) : ℤ) - 64, ((E / 2 ^ 56 % 16384 % 128 : ℕ) : ℤ) - 64)
  let d : ℤ := ((E / 2 ^ 70 % 4096 : ℕ) : ℤ) - 600
  let kd := min 2 (E / 2 ^ 82)
  let R := digs 20 r
  Item.passes ⟨b.last, b.lg, P, d, b.l, R⟩ && box P && (newCost kd b.last (b.place d) R == E % 2 ^ 32) && (R.tail.all fun q => Nat.ble 2 q) &&
    (b.lg == 0 || (decide (1 ≤ d + b.lg) && (nodes P (dirs d (R.take (b.place d - 1)))).all fun q => decide (b.near q))) &&
    (List.range 24).all fun c => !((E / 2 ^ 32).testBit c) ||
      ((bits ((if kd = 2 then [] else [P]) ++ (nodes P (dirs d R)).tail ++ tips P (dirs d R ++ [b.g - 1])) / 2 ^ 7168 &&& zoneT.getD c 0 == 0) &&
        (!(kd == 2) || Nat.ble (c / 6 + c % 6 / 3) 1 || (c / 6 + c % 6 / 3 == 2 && c % 6 % 3 == 0)))

def psB (b : Beg) (n : ℕ) (ps : List ℕ) : Bool := if unitK b n == 3 && n == 1 then ps == [] else ps == probs (losses (unitK b n))

def rhsB (b : Beg) (ty n v : ℕ) : Bool :=
  (unitK b n == 3 && n == 1) || Nat.ble (v + allow * (probs (losses (unitK b n))).sum + full (losses (unitK b n)) * (1000 * edgesK (unitK b n)))
    (oldCost b ty n * (probs (losses (unitK b n))).sum + full (losses (unitK b n)) * H wA (unitK b n) ty n (if b.lone then 4 else b.l.headD 0 - 1))

def checkPlans (D : Data) : Bool := (List.range D.len).all fun j => entB D.b (look 84 D.T j) (D.rays.getD j 0)
def checkSides (D : Data) : Bool := (List.range 8).all fun c => psB D.b (c % 4) (D.ps.getD c []) && rhsB D.b (c / 4) (c % 4) (D.rhs.getD c 0)
noncomputable def checkTree (D : Data) : Bool :=
  decide D.b.small && forcePar D.b.par fun W => force (bits D.b.known) fun occ => (run D W 34 0 8256 600 occ 9838656 (D.b.l.headD 0 == 1 && !D.b.lone) 0 2 D.hint).isSome

end KagomeFront.Pic
