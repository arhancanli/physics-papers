/-
Copyright (c) 2026 the author. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KagomeFront.WindowSound

/-! # The finite lists behind the three exceptions of `DeadW`

`(iv')`: behind the corner `S_0 = (-m, 0)` where the present ray began; `(iv'')`: above a roof; `(iv''')`: beyond the edge from `(2,0)` to `(1,1)`.  Everything relative to the lost edge from `(0,0)` to `(1,0)`,
lost at the step `j`. -/

namespace KagomeFront.Win

/-- the cut steps: the ray from `(-m, 0)` to `(0, 0)`, the older line at `(-m, 0)` for one coarse edge on both sides (direction `e` and back), more coarse edges `ext` -/
def cuts (m : ℕ) (line : List ℕ) (ext : List ((ℤ × ℤ) × ℕ)) : List Step :=
  ((List.range m).flatMap fun t : ℕ => fine (-(t : ℤ) - 1, 0) 0) ++ (line.flatMap fun e => fine (-(m : ℤ), 0) e ++ fine (-(m : ℤ), 0) ((e + 3) % 6)) ++ ext.flatMap fun E => fine E.1 E.2

/-- the edges on `y = 1` from `(-n - 1, 1)` to `(a, 1)` -/
def roof (n a : ℕ) : List ((ℤ × ℤ) × ℕ) := (List.range (n + a + 1)).map fun x : ℕ => (((x : ℤ) - n, 1), 3)
/-- the one edge between `(2, 0)` and `(1, 1)` -/
def fence : List ((ℤ × ℤ) × ℕ) := [((2, 0), 2)]

def grid : List (ℤ × ℤ) := (List.range 10).flatMap fun a : ℕ => (List.range 10).map fun b : ℕ => ((a : ℤ) - 4, (b : ℤ) - 4)
/-- edges with a dead end and both ends in a region -/
def cand (j d : ℕ) (reg : ℤ × ℤ → Bool) : List (ℤ × ℤ) := grid.filter fun X => (Pic.dead 3 j X || Pic.dead 3 j (go X d 1)) && (reg X && reg (go X d 1))

def half (e m : ℕ) (q : ℤ × ℤ) : Bool := if e = 5 then decide (q.1 + q.2 ≤ -1 - m) else decide (q.1 ≤ -1 - m)
def half' (e m : ℕ) (q : ℤ × ℤ) : Bool := if e = 5 then decide (q.1 ≤ -2 - m) else decide (q.1 + q.2 ≤ -2 - m)

noncomputable def behindOK (m : ℕ) : Bool := [1, 5].all fun e => (List.range 3).all fun j => (List.range 6).all fun d => listOK (cuts m [e] []) j d (cand j d (half e m) ++ cand j d (half' e m))
noncomputable def roofOK (m n a : ℕ) (lines : List (List ℕ)) : Bool := lines.all fun e => (List.range 3).all fun j => (List.range 6).all fun d => listOK (cuts m e (roof n a)) j d (cand j d fun q => decide (2 ≤ q.2))
noncomputable def fenceOK (m : ℕ) (lines : List (List ℕ)) : Bool := lines.all fun e => (List.range 3).all fun j => (List.range 6).all fun d => listOK (cuts m e fence) j d (cand j d fun q => decide (3 ≤ q.1 + q.2))

set_option maxRecDepth 100000 in
theorem behind0 : behindOK 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem behind1 : behindOK 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem behind2 : behindOK 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fence1 : fenceOK 1 [[1], [5]] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fence2 : fenceOK 2 [[1], [5]] = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem fence3 : fenceOK 3 [[]] = true := by decide +kernel
/-- controls: without the roof, without the fence, without the older line the check fails -/
theorem control_roof : roofOK 1 0 0 [[1]] = false := by decide +kernel
theorem control_fence : ((List.range 3).all fun j => (List.range 6).all fun d => listOK (cuts 1 [1] []) j d (cand j d fun q => decide (3 ≤ q.1 + q.2))) = false := by decide +kernel
theorem control_line : ((List.range 3).all fun j => (List.range 6).all fun d => listOK (cuts 0 [] []) j d (cand j d (half 1 0))) = false := by decide +kernel

end KagomeFront.Win
