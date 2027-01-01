import Lean

/-!
ci/check_persistence.sh prepends the chapter imports for each package.
The imported chapter modules are the audit roots. Include their entire repository import closure, even
declarations in unrelated namespaces or marked private.
-/
open Lean Elab Command

private def reviewedAxioms (decl : Name) : CommandElabM (Array Name) := do
  let deps ← collectAxioms decl
  for a in deps do
    unless [`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "unreviewed axiom in {decl} via {a}"
  return deps

/-- Lean generates a partial executable companion for structurally
recursive definitions such as ExtremalPersistence.mass. Check the
corresponding safe definition and require identical types. The kernel
replays the safe body. No compiler evaluation axiom is permitted. -/
private def compilerCompanion (env : Environment) (info : ConstantInfo) : Bool := Id.run do
  let .str parent "_unsafe_rec" := info.name | return false
  let some (.defnInfo d) := env.find? parent | return false
  return d.safety == .safe && d.type == info.type &&
    env.getModuleIdxFor? parent == env.getModuleIdxFor? info.name

run_cmd do
  let env ← getEnv
  let mut roots : NameSet := {}
  for i in env.header.imports do
    unless [`Init, `Lean].contains i.module do
      roots := roots.insert i.module
  if roots.isEmpty then throwError "no persistence audit roots"
  let source := if ← (System.FilePath.mk "lean").isDir then "lean" else "."
  let mut modules : NameSet := {}
  for mod in env.header.moduleNames do
    if ← (modToFilePath source mod "lean").pathExists then
      modules := modules.insert mod
  let mut proved : NameSet := {}
  for (decl, info) in env.constants do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless modules.contains mod do continue
    if info.isAxiom then throwError "local axiom {decl} in {mod}"
    if info.isUnsafe || (info.isPartial && !compilerCompanion env info) then
      throwError "unexpected unsafe or partial declaration {decl} in {mod}"
    let deps ← reviewedAxioms decl
    if info.isTheorem then
      proved := proved.insert mod
      if roots.contains mod && !decl.isInternal then
        logInfo m!"{decl} uses {deps}"
  for root in roots.toList do
    unless proved.contains root do
      throwError "no audited theorems in {root}"
  for mod in modules.toList do
    logInfo m!"Replay {mod}"
