import Meissner
/-! Control: the kernel of Lean has to refuse the changed statements and to accept the unchanged ones. -/
open Lean Elab Command Term
/-- The number `n` becomes `r`. -/
def num (n : Nat) (r : Expr) (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``OfNat.ofNat 3 && e.nat? == some n then some r else none
/-- `1/3000` becomes `3`: false, a small constant twist costs less (Remark 2.6 of the paper). -/
def three (r : Expr) (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).nat? == some 3000 then some r else none
/-- `1 / (2 * π)` becomes `1 / (3 * π)`: false, `QFlux.example_dirac` has equality with `1 / (2 * π)`. -/
def pi3 (r : Expr) (e : Expr) : Expr := e.replace fun e =>
  if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 4).nat? == some 1 then some (num 2 r e) else none
/-- The bound of the sum over closed walks replaced by `k`. -/
def bnd (k : Nat) (e : Expr) : Expr := e.replace fun e => if e == .lit (.natVal 149304972000000000000) then some (.lit (.natVal k)) else none
def try1 (what : String) (n : Name) (f : Expr → Expr) (nm : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo t0) := env.find? n | throwError "none"
  -- `decide` puts the evaluation into an auxiliary theorem: take that one
  let t := match t0.value with | .const m _ => (match env.find? m with | some (.thmInfo t1) => t1 | _ => t0) | _ => t0
  let changed := f t.type != t.type
  let r : Option String ← liftCoreM <| do
    try
      addDecl (.thmDecl { name := nm, levelParams := t.levelParams, type := f t.type, value := f t.value })
      return none
    catch ex => return some (← ex.toMessageData.toString)
  match r with
  | none => logInfo m!"{what}: statement changed {changed}; ACCEPTED"
  | some e => logInfo m!"{what}: statement changed {changed}; REFUSED: {(e.take 200).toString}"
set_option Elab.async false in
run_cmd do
  let real (s : TermElabM Term) : CommandElabM Expr := liftTermElabM <| do let e ← elabTermEnsuringType (← s) none; synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  let r3 ← real `((3 : ℝ))
  let r1 ← real `((1 / 100 : ℝ))
  try1 "no_flux, unchanged" ``QFlux.no_flux_plain id `Control.a0
  -- false by Theorem 2.1(ii) of the paper: for g = 1 flux enters above 0.507, and this statement would exclude it up to 2.8
  try1 "no_flux with 1/100 in the place of 3000" ``QFlux.no_flux_plain (num 3000 r1) `Control.a1
  try1 "local_bound, unchanged" ``XYT.local_bound_three id `Control.b0
  try1 "local_bound with 3 in the place of 1/3000" ``XYT.local_bound_three (three r3) `Control.b1
  try1 "flux_inequality, unchanged" ``QFlux.flux_inequality id `Control.c0
  try1 "flux_inequality with 3 pi in the place of 2 pi" ``QFlux.flux_inequality (pi3 r3) `Control.c1
  try1 "wgo_le, unchanged" ``Potts.LS.wgo_le id `Control.s0
  -- the exact value of the sum, computed before with another program
  try1 "wgo_le, exact value" ``Potts.LS.wgo_le (bnd 149304971892880304895) `Control.s1
  try1 "wgo_le, exact value minus one" ``Potts.LS.wgo_le (bnd 149304971892880304894) `Control.s2
