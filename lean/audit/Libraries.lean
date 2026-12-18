import Lean.Environment
import Lean.Util.Path
open Lean

def main (args : List String) : IO Unit := do
  let [file] := args | throw <| IO.userError "Provide library imports"
  initSearchPath (← findSysroot)
  let lines := ((← IO.FS.readFile file).splitOn "\n").filter (fun s => !s.isEmpty)
  let env ← importModules (lines.toArray.map fun s => {module := s.toName}) {} (trustLevel := 0)
  for m in env.header.moduleNames do
    IO.println m
