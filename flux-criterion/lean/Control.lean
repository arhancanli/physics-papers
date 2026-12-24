import NoFluxExamples
/-! Control: the proofs of the theorems are given to the kernel of Lean once with the original statement and once with a changed statement. The kernel has to accept the first and to refuse the second.
A refusal shows that THIS proof does not prove the changed statement. It does not show that the changed statement is false. For four of the changed statements that is proved in `NoFluxExamples.lean`;
one changed statement is true (`small_true`), and for one we do not know. -/
open Lean Elab Command Term
/-- The proof of `n` as a proof of the statement `ty` (`none`: the original statement). -/
def try1 (what : String) (n : Name) (ty : Option Expr) (nm : Name) : CommandElabM Unit := do
  let env ← getEnv
  let some (.thmInfo t) := env.find? n | throwError "none"
  let r : Option String ← liftCoreM <| do
    try
      addDecl (.thmDecl { name := nm, levelParams := t.levelParams, type := ty.getD t.type, value := t.value })
      return none
    catch ex => return some (← ex.toMessageData.toString)
  match r with
  | none => logInfo m!"{what}: ACCEPTED"
  | some e => logInfo m!"{what}: REFUSED: {(e.take 160).toString}"
set_option Elab.async false in
run_cmd do
  let prop (s : TermElabM Term) : CommandElabM (Option Expr) := liftTermElabM <| do
    let e ← elabTermEnsuringType (← s) (some (mkSort .zero)); synthesizeSyntheticMVarsNoPostponing; return some (← instantiateMVars e)
  try1 "noFluxBelow, unchanged" ``NoFlux.noFluxBelow none `Control.a0
  -- false: `big_false`
  try1 "noFluxBelow with 1/(2 pi) in the place of 1/pi" ``NoFlux.noFluxBelow (← prop `(NoFlux.Examples.Below NoFlux.Examples.Hbig)) `Control.a1
  -- false: `everySize_false`
  try1 "noFluxBelow without the condition on the size" ``NoFlux.noFluxBelow (← prop `(NoFlux.Examples.EverySize)) `Control.a2
  -- true, but it needs one more step: `small_true`
  try1 "noFluxBelow with 2/pi in the place of 1/pi" ``NoFlux.noFluxBelow (← prop `(NoFlux.Examples.Below NoFlux.Examples.Hsmall)) `Control.a3
  -- not decided here
  try1 "noFluxBelow with pi/2 in the second term" ``NoFlux.noFluxBelow (← prop `(NoFlux.Examples.Below NoFlux.Examples.Hopen)) `Control.a4
  try1 "fluxCosts, unchanged" ``NoFlux.fluxCosts none `Control.b0
  -- false: `noConstant_false`
  try1 "fluxCosts without C" ``NoFlux.fluxCosts (← prop `(NoFlux.Examples.NoConstant)) `Control.b1
  try1 "fluxAbove, unchanged" ``NoFlux.fluxAbove none `Control.c0
  -- false: `half_false`
  try1 "fluxAbove with pi q/2 in the place of pi q" ``NoFlux.fluxAbove (← prop `(NoFlux.Examples.AboveWith (Real.pi / 2))) `Control.c1
