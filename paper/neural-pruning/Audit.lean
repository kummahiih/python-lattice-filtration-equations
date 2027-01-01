import Lean
import LatticeFiltration

open Lean in
run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  let mut hidden : Nat := 0
  let mut modules : NameSet := {}
  for (decl, info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless mod.toString.startsWith "LatticeFiltration.Neural" do continue
    if info.isAxiom then throwError "unexpected axiom {decl}"
    unless info.isTheorem do continue
    modules := modules.insert mod
    count := count + 1
    if isPrivateName decl then hidden := hidden + 1
    for a in ← collectAxioms decl do
      unless [`propext, `Classical.choice, `Quot.sound].contains a do
        throwError "theorem {decl} depends on {a}"
  if count == 0 then throwError "no theorems found"
  logInfo m!"Checked {count} theorems ({hidden} private), in {modules.toList.length} modules."
