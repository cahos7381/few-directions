import LeanExport.Basic
import LeanExport.Parse

/- The same exporter as leanexport, with a file of declaration names so the
   Windows command line does not grow with the project's theorem list. -/
open Lean

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "Expected a file of declaration names")
  let lines ← IO.FS.lines path
  if lines.isEmpty then throw (IO.userError "Empty export list")
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := `Directions }] {}
  let mut names := #[]
  for line in lines do
    let some name := Syntax.decodeNameLit ("`" ++ line)
      | throw (IO.userError s!"Invalid declaration name {line}")
    unless env.contains name do throw (IO.userError s!"Unknown declaration {line}")
    names := names.push name
  LeanExport.dumpEnv env (some names.toList)
