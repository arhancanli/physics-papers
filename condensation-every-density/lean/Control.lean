import HardCore.Textbook
/-! Control: the kernel of Lean has to refuse the changed statements and to accept the unchanged ones.
Like `HardCore/Textbook.lean`, this file was written by an AI system that had not taken part in the proof. -/
open Lean Elab Command Term
/-- `1/100` becomes `3` (false: `Textbook.three_false`). -/
def three (r : Expr) (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``HDiv.hDiv 6 && (e.getArg! 5).nat? == some 100 then some r else none
/-- The bound of the first lattice sum minus one. -/
def less (e : Expr) : Expr := e.replace fun e => if e == .lit (.natVal 2280284235052) then some (.lit (.natVal 2280284235051)) else none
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
  try1 "condensation, unchanged" ``HardCore.condensation id `Control.c0
  try1 "condensation with 3" ``HardCore.condensation (three r) `Control.c3
  try1 "cert_low, unchanged" ``BoseHubbard.cert_low id `Control.s0
  try1 "cert_low, bound minus one" ``BoseHubbard.cert_low less `Control.s1
