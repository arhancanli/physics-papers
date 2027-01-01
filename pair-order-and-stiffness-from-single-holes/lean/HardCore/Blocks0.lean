/-
Copyright (c) 2026 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib
import HardCore.Lattice

/-!
# Lattice sums, second part: the numerical certificate

`gN E t W` is an upper bound, in units of `1 / (6 · 10⁸)`, of `A √(A/w)` on a block with `A = (E - t) / 60000` and `w = W / 40000`; the square root is
bounded by four Newton steps in integers. `cert_low`, `cert_high`: the sums of these integers over the `48³` blocks, evaluated by the kernel.
`pt`: one momentum. `sum_blk`: the sum over the momenta.
-/

namespace BoseHubbard
open Finset

/-- One Newton step for the square root, rounded up. -/
def stepN (Q q : ℕ) : ℕ := (q + Q / q) / 2 + 1
def q4 (Q : ℕ) : ℕ := stepN Q (stepN Q (stepN Q (stepN Q 10000)))
def gN (E t W : ℕ) : ℕ := (E - t) * if W = 0 then 10000 else q4 (200000000 * (E - t) / (3 * W) + 1)

theorem step_sq (Q : ℕ) {q : ℕ} (hq : 1 ≤ q) : Q ≤ stepN Q q ^ 2 := by
  have h1 := Nat.lt_div_mul_add (a := Q) hq
  rw [stepN]
  generalize Q / q = u at *
  have h2 : q + u + 1 ≤ 2 * ((q + u) / 2 + 1) := by omega
  generalize (q + u) / 2 + 1 = m at *
  have h3 : (q + u + 1) * (q + u + 1) ≤ 2 * m * (2 * m) := Nat.mul_le_mul h2 h2
  zify at *
  nlinarith [sq_nonneg ((q : ℤ) - u - 1)]
theorem q4_sq (Q : ℕ) : Q ≤ q4 Q ^ 2 := step_sq Q (Nat.le_add_left 1 _)

/-- The table for `1 - cos` and `sin²`. -/
def PL : List (ℕ × ℕ) := [(0, 0), (42, 171), (171, 681), (384, 1522), (681, 2678), (1061, 4130), (1522, 5853), (2061, 7816),
  (2678, 9986), (3368, 12325), (4130, 14793), (4959, 17348), (5853, 19946), (6806, 22542), (7816, 25092), (8877, 27554),
  (9986, 29886), (11137, 32048), (12325, 34006), (13546, 35728), (14793, 37185), (16063, 38355), (17348, 39220), (18644, 39769),
  (19946, 39769), (21247, 39220), (22542, 38355), (23825, 37185), (25092, 35728), (26337, 34006), (27554, 32048), (28739, 29886),
  (29886, 27554), (30990, 25092), (32048, 22542), (33055, 19946), (34006, 17348), (34898, 14793), (35728, 12325), (36491, 9986),
  (37185, 7816), (37807, 5853), (38355, 4130), (38826, 2678), (39220, 1522), (39535, 681), (39769, 171), (39922, 0)]
/-- Values on the blocks. -/
def tt (i : Fin 48) : ℕ := TT.getD i 0
def tw (i : Fin 48) : ℕ := TT.getD (sx i) 0
theorem PL_ok : ∀ i : Fin 48, PL.getD i (0, 0) = (tt i, tw i) := by decide +kernel
theorem PL_len : PL.length = 48 := by decide +kernel
noncomputable def lsumP (f : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) : ℕ := @List.rec (ℕ × ℕ) (fun _ => ℕ) 0 (fun a _ ih => f a + ih) l
theorem lsumP_eq (f : ℕ × ℕ → ℕ) (l : List (ℕ × ℕ)) : lsumP f l = (l.map f).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.sum_cons, ← ih]; rfl

/-- The certificate sums are cut into pieces of 2 indices, so that the kernel needs little memory. -/
theorem lsumP_append (f : ℕ × ℕ → ℕ) (l l' : List (ℕ × ℕ)) : lsumP f (l ++ l') = lsumP f l + lsumP f l' := by
  rw [lsumP_eq, lsumP_eq, lsumP_eq, List.map_append, List.sum_append]

end BoseHubbard
