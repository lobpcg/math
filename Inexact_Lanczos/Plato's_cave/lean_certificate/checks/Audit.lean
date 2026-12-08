import PlatosCave
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command

/-!
Transitive kernel axiom audit for every declaration defined under `PlatosCave.*`
(including private auxiliary lemmas and generated definitions).
Fails immediately if any custom `axiom`, `sorryAx`, or non-standard axiom is detected.
-/
run_cmd do
  let env ← getEnv
  let mut names : Array Name := #[]
  let mut theoremCount : Nat := 0
  let mut modules : NameSet := {}
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless (`PlatosCave).isPrefixOf mod do continue
    modules := modules.insert mod
    match ci with
    | .axiomInfo _ => throwError "Forbidden project axiom detected: {n}"
    | .thmInfo _ => theoremCount := theoremCount + 1
    | _ => pure ()
    names := names.push n
  unless theoremCount > 0 do
    throwError "No certificate theorems were found in PlatosCave.*"
  let whitelist : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenAxioms : NameSet := {}
  for n in names do
    let axs ← Lean.collectAxioms n
    for a in axs do
      unless whitelist.contains a do
        throwError "Unexpected transitive axiom in {n}: {a}"
      seenAxioms := seenAxioms.insert a
  let axList := seenAxioms.toArray.qsort Name.lt |>.toList
  logInfo m!"AUDIT PASS. {names.size} declarations in {modules.toList.length} modules; {theoremCount} theorem declarations (including auxiliary lemmas). Transitive axioms: {axList}."
