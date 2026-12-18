import Lean.Replay
import Lean.Util.Path
open Lean

/- Reconstruct the project in a fresh dependency environment.
   The script reads the project objects as data. It never imports them
   into the kernel environment on which Environment.replay operates. -/

def moduleList (path : String) : IO (Array Name) := do
  let text ← IO.FS.readFile path
  let rows := (text.splitOn "\n").filter (fun s => !s.isEmpty)
  return (rows.map String.toName).toArray

def main (args : List String) : IO Unit := do
  let [libFile, projFile] := args
    | throw <| IO.userError "Provide the import and project module lists"
  initSearchPath (← findSysroot)
  let libs ← moduleList libFile
  let mods ← moduleList projFile
  let wanted : Std.HashSet Name := Std.HashSet.ofArray mods
  unless wanted.size == mods.size && mods.size > 0 do
    throw <| IO.userError "Empty or repeated project module"
  let base ← importModules (libs.map fun m => {module := m}) {} (trustLevel := 0)
  for m in base.header.moduleNames do
    if wanted.contains m then
      throw <| IO.userError s!"Unexpected project input in library {m}"
  let data ← importModules (mods.map fun m => {module := m}) {} (trustLevel := 0)
  let mut replayed := base.toKernelEnv
  let mut helpers : NameSet := {}
  let mut loaded := 0
  let mut thms := 0
  let mut repeated := 0
  let mut count := 0
  let mut generated := 0
  let mut entries := 0
  let mut theoremEntries := 0
  for m in data.header.moduleNames, md in data.header.moduleData do
    if wanted.contains m then
      let mut block : Std.HashMap Name ConstantInfo := {}
      for ci in md.constants do
        entries := entries + 1
        if let .thmInfo _ := ci then theoremEntries := theoremEntries + 1
        if ci.isAxiom || ci.isUnsafe then
          throw <| IO.userError s!"Rejected project entry {m} {ci.name}"
        if ci.isPartial then
          unless ci.name.toString.endsWith "._unsafe_rec" do
            throw <| IO.userError s!"Unexpected partial declaration {m} {ci.name}"
          IO.println s!"COMPILER {m} {ci.name}"
          helpers := helpers.insert ci.name
          generated := generated + 1
          continue
        if let some prior := replayed.find? ci.name then
          let .thmInfo a := prior | throw <| IO.userError s!"Repeated non-theorem {ci.name}"
          let .thmInfo b := ci | throw <| IO.userError s!"Name collision {ci.name}"
          unless a.levelParams == b.levelParams && a.type == b.type && a.value == b.value do
            throw <| IO.userError s!"Distinct declarations share the name {ci.name}"
          IO.println s!"REPEATED {m} {ci.name}"
          repeated := repeated + 1
          continue
        if block.contains ci.name then
          throw <| IO.userError s!"Duplicate in module {m} {ci.name}"
        block := block.insert ci.name ci
        if let .thmInfo _ := ci then thms := thms + 1
      for (n, ci) in block do
        for ref in ci.getUsedConstantsAsSet do
          if helpers.contains ref then
            throw <| IO.userError s!"Compiler dependency in checked declaration {n} on {ref}"
      -- The kernel state contains exactly the previous declarations. Start new
      -- per-module elaborator tables so private names keep their proper scope.
      let env := Lean.Environment.ofKernelEnv replayed
      let checked ← Lean.Environment.replay block env
      replayed := checked.toKernelEnv
      for (n, _) in block do
        unless (replayed.find? n).isSome do
          throw <| IO.userError s!"Kernel did not restore {n}"
      loaded := loaded + 1
      count := count + block.size
      if loaded % 100 == 0 then
        IO.println s!"REPLAY {loaded} / {mods.size} {m}"
        (← IO.getStdout).flush
  unless loaded == wanted.size && thms > 0 && count + repeated + generated == entries &&
      thms + repeated == theoremEntries do
    throw <| IO.userError s!"Incomplete project replay with {loaded} modules and {thms} proofs"
  IO.println s!"REPLAY_OK modules={loaded} constants={count} theorem_constants={thms} duplicates={repeated} compiler={generated}"
