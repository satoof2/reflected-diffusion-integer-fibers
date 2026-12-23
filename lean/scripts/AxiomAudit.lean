import Lean

/-!
Audit every declaration of the given compiled modules, including private and auxiliary ones.

    lake env lean --run scripts/AxiomAudit.lean ReflectedFiber.Core ...

The exit code is nonzero if a declaration depends on an axiom other than `propext`,
`Classical.choice` and `Quot.sound`. In particular `sorry` and `native_decide` are rejected.
-/

open Lean

def allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

unsafe def main (args : List String) : IO UInt32 := do
  if args.isEmpty then
    IO.eprintln "usage: AxiomAudit.lean MODULE..."
    return 2
  enableInitializersExecution
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  -- `importAll` also loads private declarations and proofs of files using the module system.
  let env ← importModules (mods.map fun m => { module := m, importAll := true }) {}
    (loadExts := true) (level := .private)
  let ctx := { fileName := "<audit>", fileMap := default }
  let mut bad := 0
  for m in mods do
    let some idx := env.getModuleIdx? m
      | IO.eprintln s!"{m}: module not found"; return 2
    let names := env.header.moduleData[idx.toNat]!.constNames
    let mut used : NameSet := {}
    for c in names do
      let (axs, _) ← (collectAxioms c : CoreM _).toIO ctx { env }
      for a in axs do
        used := used.insert a
        unless allowed.contains a do
          IO.eprintln s!"{m}: {c} depends on {a}"
          bad := bad + 1
    IO.println s!"{m}: {names.size} declarations, axioms {used.toList}"
  return if bad == 0 then 0 else 1
