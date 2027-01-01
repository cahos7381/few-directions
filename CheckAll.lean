import FewDirections
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

set_option maxHeartbeats 0 in
run_elab do
  let env ← getEnv
  let mut all := 0
  let mut theorems := 0
  let mut names := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if [`Directions, `Lift30, `Addenda, `Frontier, `Power31, `Critical31, `Atlas31, `Lehmer31, `Odd31, `Profile31, `Facets31, `Toric31, `Mixed31, `Grid31, `FewDirections].contains mod.getRoot then
      let mut count := 0
      for decl in data.constants do
        let n := decl.name
        let ax ← collectAxioms n
        unless ax.all (fun a => a == `propext || a == `Classical.choice || a == `Quot.sound) do
          throwError "Unexpected axiom dependency in {n} from {mod}, {ax}"
        count := count + 1
        if let .thmInfo _ := decl then
          theorems := theorems + 1
          unless n.isInternal || isPrivateName n do
            names := names + 1
            IO.println s!"Checked {mod} {n} {ax}"
      IO.println s!"Verified {mod} {count}"
      all := all + count
  IO.println s!"Constants {all}, theorem constants {theorems}, public theorem constants {names}"
