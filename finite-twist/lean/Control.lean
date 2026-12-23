import XYTwist.Textbook2
/-! Control: the kernel of Lean has to refuse the changed statements and to accept the unchanged ones.
Like `XYTwist/Textbook.lean` and `XYTwist/Textbook2.lean`, this file was written by an AI system that had not taken part in the proof. -/
open Lean Elab Command Term
/-- `1/500` becomes `3` (false: `Textbook.too_large`). -/
def three (r : Expr) (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).nat? == some 500 then some r else none
/-- The bound of the sum over closed walks replaced by `k`. -/
def bnd (k : Nat) (e : Expr) : Expr := e.replace fun e => if e == .lit (.natVal 149304972000000000000) then some (.lit (.natVal k)) else none
/-- `x / 5000` becomes `3 * x` (false: `Textbook.D.two_too_large`). -/
def two3 (m : Expr) (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).nat? == some 5000 then some (m.beta #[e.getArg! 4]) else none
/-- `1/400` becomes `3` (false: `Textbook.too_large`). -/
def mil3 (r : Expr) (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).nat? == some 400 then some r else none
/-- The bound of the sum of the `b_n^3` replaced by `k`. -/
def bnd2 (k : Nat) (e : Expr) : Expr := e.replace fun e => if e == .lit (.natVal 137523960740000000000) then some (.lit (.natVal k)) else none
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
  let r ← liftTermElabM <| do let e ← elabTermEnsuringType (← `((3 : ℝ))) none; synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  try1 "twist_cost, unchanged" ``XYT.twist_cost id `Control.c0
  try1 "twist_cost with 3" ``XYT.twist_cost (three r) `Control.c3
  try1 "wgo_le, unchanged" ``Potts.LS.wgo_le id `Control.s0
  -- the exact value of the sum, computed before with another program
  try1 "wgo_le, exact value" ``Potts.LS.wgo_le (bnd 149304971892880304895) `Control.s1
  try1 "wgo_le, exact value minus one" ``Potts.LS.wgo_le (bnd 149304971892880304894) `Control.s2
  let m ← liftTermElabM <| do let e ← elabTerm (← `(fun x : ℝ => (3 : ℝ) * x)) none; synthesizeSyntheticMVarsNoPostponing; instantiateMVars e
  try1 "twist_cost_two, unchanged" ``XYT.twist_cost_two id `Control.d0
  try1 "twist_cost_two with 3 phi^2" ``XYT.twist_cost_two (two3 m) `Control.d1
  try1 "twist_cost_million, unchanged" ``XYT.twist_cost_million id `Control.d2
  try1 "twist_cost_million with 3" ``XYT.twist_cost_million (mil3 r) `Control.d3
  try1 "vgo_le, unchanged" ``XYT.vgo_le id `Control.v0
  try1 "vgo_le, exact value" ``XYT.vgo_le (bnd2 137523960731050530121) `Control.v1
  try1 "vgo_le, exact value minus one" ``XYT.vgo_le (bnd2 137523960731050530120) `Control.v2
