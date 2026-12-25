import PhysicalCube.Proof
import Lean.Elab.Command

/-!
Audits every constant declared by the project, not only the final theorem.
Elaboration fails, and therefore `lake build` fails, if
* a project module declares an axiom or an opaque, unsafe or partial constant,
* a project constant is overridden by `implemented_by` or `extern`,
* the transitive closure of all project constants contains an axiom other than
  `propext`, `Classical.choice` and `Quot.sound`, or
* the closure of the two final theorems contains an unsafe or partial constant.

Two kinds of compiler output are exempt from the first two rules and are counted in the
log: `f._unsafe_rec`, compiled code for a structurally recursive `f`, and `T.ctorIdx`
(with `T.ctorIdx._impl`) of an enumeration.  They serve evaluation only; the kernel never uses them.

The closure is walked here through types and proof terms.  `#print axioms` in this
Lean version reads axiom lists stored in the `.olean` files, so it is only used below
as a second opinion.
-/

open Lean Elab Command

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def finals : List Name := [``Rubik4x4.lower_bound_SSQTM_38, ``PhysicalCube.lower_bound_38]

/-- `f._unsafe_rec` where the project also declares the safe `f`. -/
def isUnsafeRec (env : Environment) (n : Name) : Bool :=
  match n with
  | .str p "_unsafe_rec" => match env.find? p with
    | some ci => !ci.isUnsafe && !ci.isPartial
    | none => false
  | _ => false

/-- `T.ctorIdx` for an inductive type `T`, or its compiled form `T.ctorIdx._impl`. -/
def isCtorIdx (env : Environment) (n : Name) : Bool :=
  match (if let .str p "_impl" := n then p else n) with
  | .str p "ctorIdx" => match env.find? p with | some (.inductInfo _) => true | _ => false
  | _ => false

def isProjectModule (m : Name) : Bool := m.getRoot == `Rubik4x4 || m.getRoot == `PhysicalCube

/-- Constants mentioned by a declaration: type, value or proof, constructors, recursor rules. -/
def mentions (ci : ConstantInfo) : Array Name :=
  let t := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => t ++ v.value.getUsedConstants
  | .thmInfo v => t ++ v.value.getUsedConstants
  | .opaqueInfo v => t ++ v.value.getUsedConstants
  | .inductInfo v => t ++ v.ctors.toArray
  | .recInfo v => v.rules.foldl (fun a r => a ++ r.rhs.getUsedConstants) t
  | _ => t

partial def closure (env : Environment) (todo : List Name) (seen : NameSet)
    (axs missing : Array Name) : NameSet × Array Name × Array Name :=
  match todo with
  | [] => (seen, axs, missing)
  | n :: rest =>
    if seen.contains n then closure env rest seen axs missing
    else
      let seen := seen.insert n
      match env.find? n with
      | none => closure env rest seen axs (missing.push n)
      | some ci =>
        let axs := match ci with | .axiomInfo _ => axs.push n | _ => axs
        closure env ((mentions ci).toList ++ rest) seen axs missing

run_cmd do
  let env := (← getEnv).setExporting false
  let mods := env.header.moduleNames
  let mut names : Array Name := #[]
  let mut thms : Nat := 0
  let mut perMod : Array (Name × Nat) := #[]
  let mut bad : Array String := #[]
  let mut aux : Array Name := #[]
  for i in [0:mods.size] do
    let m := mods[i]!
    unless isProjectModule m do continue
    let ns := env.header.moduleData[i]!.constNames
    perMod := perMod.push (m, ns.size)
    names := names ++ ns
  for n in names do
    match env.find? n with
    | none => bad := bad.push s!"missing constant {n}"
    | some ci =>
      match ci with
      | .axiomInfo _ => bad := bad.push s!"axiom {n}"
      | .opaqueInfo _ => bad := bad.push s!"opaque {n}"
      | .thmInfo _ => thms := thms + 1
      | _ => pure ()
      if ci.isUnsafe || ci.isPartial then
        if isUnsafeRec env n || isCtorIdx env n then aux := aux.push n else bad := bad.push s!"unsafe or partial {n}"
      if (Compiler.getImplementedBy? env n).isSome then
        if isCtorIdx env n then aux := aux.push n else bad := bad.push s!"implemented_by {n}"
      if isExtern env n then bad := bad.push s!"extern {n}"
  let (seen, axs, missing) := closure env names.toList {} #[] #[]
  for a in axs do unless allowedAxioms.contains a do bad := bad.push s!"axiom in closure: {a}"
  for a in missing do bad := bad.push s!"unresolved constant in closure: {a}"
  let (core, coreAxs, _) := closure env finals {} #[] #[]
  for n in core.toList do
    if let some ci := env.find? n then
      if ci.isUnsafe || ci.isPartial then bad := bad.push s!"final theorem uses unsafe {n}"
  logInfo m!"closure of the final theorems: {core.toList.length} constants, axioms {coreAxs}"
  logInfo m!"exempt compiler auxiliaries ({aux.size}): {aux}"
  logInfo m!"project modules and constants: {perMod}"
  logInfo m!"project constants: {names.size}, of which theorems: {thms}"
  logInfo m!"constants in the transitive closure: {seen.toList.length}"
  logInfo m!"axioms in the transitive closure: {axs}"
  if perMod.size != 14 || thms == 0 then throwError "audit saw {perMod.size} modules, expected 14"
  unless bad.isEmpty do throwError "axiom audit FAILED: {bad}"
  logInfo "axiom audit passed"

#check @Rubik4x4.lower_bound_SSQTM_38
#print axioms Rubik4x4.lower_bound_SSQTM_38
#print PhysicalCube.Statement
#check @PhysicalCube.lower_bound_38
#print axioms PhysicalCube.lower_bound_38
