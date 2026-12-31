import Lean
import Saddle
open Lean Elab Command

-- Ask the environment for each project constant, including private declarations
-- and generated recursors, projections and equation lemmas.
run_cmd do
  let env ← getEnv
  for (name, _) in env.constants.toList do
    let some modIdx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[modIdx.toNat]!
    if `Saddle == mod || (`Saddle).isPrefixOf mod then
      let axioms ← Lean.collectAxioms name
      let deps := String.intercalate "," (axioms.toList.map toString)
      liftIO <| IO.println s!"AUDIT\t{mod}\t{name}\t{privateToUserName name}\t{deps}"
