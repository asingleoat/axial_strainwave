import Lean

/-! The axiom check. `#assert_standard_axioms P` reads every declaration of
every imported module whose name starts with `P`, and fails with the list of
offenders if one depends on an axiom other than Lean's three: `propext`,
`Classical.choice` and `Quot.sound`. A `sorry` (`sorryAx`), a
`native_decide` (`Lean.ofReduceBool`) or a new `axiom` makes it fail. -/

open Lean Elab Command

namespace AxialAudit

/-- The axioms a proof may depend on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

syntax (name := assertStandardAxioms) "#assert_standard_axioms " ident : command

@[command_elab assertStandardAxioms]
def elabAssertStandardAxioms : CommandElab := fun stx => do
  let pre := stx[1].getId
  let env ← getEnv
  let names := env.constants.map₁.fold (init := #[]) fun acc name _ =>
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if pre.isPrefixOf env.header.moduleNames[idx.toNat]! then acc.push name else acc
  if names.isEmpty then
    throwError m!"no imported declaration is in a module starting with {pre}"
  let mut bad : Array (Name × Array Name) := #[]
  for name in names do
    let axs ← liftCoreM (collectAxioms name)
    let extra := axs.filter (!standardAxioms.contains ·)
    unless extra.isEmpty do bad := bad.push (name, extra)
  unless bad.isEmpty do
    let sorted := bad.qsort fun a b => Name.lt a.1 b.1
    let lines := sorted.toList.map fun (n, axs) => m!"\n  {n}: {axs.toList}"
    throwError m!"declarations depend on nonstandard axioms:{MessageData.joinSep lines ""}"

end AxialAudit
