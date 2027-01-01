/-
Copyright (c) 2027 Arhan Canli. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import BPSpin

/-! Prints the definitions on which the statements rest, the statements, and the axioms; then goes through all constants of the ten files. -/

namespace Bilayer

#print NoChargedOrder.Conf
#print NoChargedOrder.sg
#print NoChargedOrder.fa
#print NoChargedOrder.par
#print NoChargedOrder.cE
#print NoChargedOrder.CAR
#print Par
#print cc
#print bil
#print dens
#print docc
#print pauli
#print spin
#print Params
#print Params.Good
#print layerHam
#print Ham
#print number
#print Sector
#print SectorTJ
#print quad
#print lowest
#print energy
#print energyTJ
#print spinTot
#print tJ

#check @cc_car
#check @Ham_isHermitian
#check @Ham_number
#check @energy_attained
#check @energyTJ_attained
#check @energy_eigenvalue
#check @state_bound
#check @state_bound_spin
#check @state_boundTJ
#check @pairing
#check @pairing_gap
#check @pairingTJ
#check @pairingTJ_gap
#check @pair_binding_nonneg
#check @pair_binding_pos
#check @tJ_good
#check @tJ_binding
#check @spin_gap
#check @ground_state_spin
#check @pairing_abstract
#check @lowest_state

#print axioms cc_car
#print axioms Ham_isHermitian
#print axioms Ham_number
#print axioms energy_attained
#print axioms energyTJ_attained
#print axioms energy_eigenvalue
#print axioms state_bound
#print axioms state_bound_spin
#print axioms state_boundTJ
#print axioms pairing
#print axioms pairing_gap
#print axioms pairingTJ
#print axioms pairingTJ_gap
#print axioms pair_binding_nonneg
#print axioms pair_binding_pos
#print axioms tJ_good
#print axioms tJ_binding
#print axioms spin_gap
#print axioms ground_state_spin
#print axioms pairing_abstract
#print axioms lowest_state

open Lean in
def deps (ci : ConstantInfo) : Array Name := ci.type.getUsedConstants ++ (match ci with
  | .thmInfo v => v.value.getUsedConstants
  | .defnInfo v => v.value.getUsedConstants
  | .opaqueInfo v => v.value.getUsedConstants
  | .inductInfo v => v.ctors.toArray
  | .recInfo v => v.all.toArray
  | _ => #[])

open Lean in
partial def reach (env : Environment) (todo : Array Name) (seen : Std.HashSet Name) (ax : Array Name) : Std.HashSet Name × Array Name := Id.run do
  let mut todo := todo; let mut seen := seen; let mut ax := ax
  while h : todo.size > 0 do
    let n := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | none => ax := ax.push (`MISSING ++ n)
    | some ci =>
      if ci matches .axiomInfo _ then ax := ax.push n
      for d in deps ci do if !seen.contains d then todo := todo.push d
  return (seen, ax)

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let files : List Name := [`BPTrace, `BPAbstract, `BPMirror, `BPFock, `BPModel, `BPReversal, `BPSectors, `BPMain, `BPEigen, `BPSpin]
  let mut own := 0; let mut odd : Array Name := #[]; let mut thms : Array Name := #[]
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless files.contains env.header.moduleNames[i.toNat]! do continue
    own := own + 1
    if ci matches .thmInfo _ then thms := thms.push n
    if (ci matches .axiomInfo _) || (ci matches .opaqueInfo _) || ci.isUnsafe || ci.isPartial then odd := odd.push n
  let (seen, ax) := reach env thms {} #[]
  logInfo m!"package: {own} constants, {thms.size} theorems among them"
  logInfo m!"package: axioms, opaque, unsafe or partial constants: {odd}; those that a theorem uses: {odd.filter (seen.contains ·)}"
  logInfo m!"package: axioms on which its theorems depend: {ax.qsort Name.lt}"

end Bilayer
