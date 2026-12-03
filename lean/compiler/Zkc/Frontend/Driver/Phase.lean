module

public import Zkc.Frontend.Driver.SourcePhases
import Zkc.Frontend.Driver.Bodies
import Zkc.Frontend.Driver.ModuleUses
import Zkc.Frontend.Semantics.Instantiate.Roots
import Zkc.Frontend.Semantics.Typing
import Zkc.Frontend.Scheme.Deploy

public section

set_option autoImplicit false

/-!
# The phases as data

A phase is a record: its name, which is also its trace class, the parts of the environment it
reads and the parts it adds to, and its function in the bottom layer. The pipeline is an array
of phases. A command of the tool and a measurement select a prefix of it and run each phase the
same way: with its diagnostics counted, its traces collected, and its duration taken from a
clock that the caller gives, since the library reads no clock.

The pipeline is that of the checker as it stands: assembly (the program, which loading assembled
with the library files it reaches), names (resolution of every written name), instances (the
checks of declarations and the roots), types (the bodies of what the roots reach), defaults
(the default instances of what no root reaches), default bodies (their bodies), packages
(the package of every root, admitted by the core), schemes (every scheme deployed as a
declaration of the core, which the core resolves). From instantiation on, a phase does not compute everything of its kind: it asks for
what the roots need, and the requests compute the rest on the way.
-/

namespace Zkc.Frontend.Driver

/-- The body of every instance of the table is typed, the instances that typing adds included. -/
def types : Phase where
  name := "types"
  reads := #[.lowered, .signatures]
  writes := #[.signatures, .bodies]
  run := do
    Typing.typeProgram
    Typing.checkProgramModules (beforeDefaults := true)
    reportSilentRefusals

/-- The default instances of the public declarations that no root reaches (SP7): formed once
the bodies are typed, since a root reaches a declaration through bodies too. -/
def defaults : Phase where
  name := "defaults"
  reads := #[.lowered, .signatures, .bodies]
  writes := #[.signatures]
  run := do
    Instances.defaultProgram
    reportSilentRefusals

/-- The bodies of the default instances, and of what they reach. -/
def defaultBodies : Phase where
  name := "default bodies"
  reads := #[.lowered, .signatures]
  writes := #[.signatures, .bodies]
  run := do
    Typing.typeBodies
    Typing.checkProgramModules
    reportSilentRefusals

/-- The package of every root that is a function or a protocol is emitted and admitted by the
core. -/
def packages : Phase where
  name := "packages"
  reads := #[.bodies]
  writes := #[.package]
  run := Typing.reportPackages

/-- Every scheme is deployed: the frontend writes its declaration of the core over the package
of its protocol and the members that its lines name, and the core resolves it. -/
def schemes : Phase where
  name := "schemes"
  reads := #[.lowered, .signatures, .bodies]
  writes := #[.signatures, .bodies, .package]
  run := do
    -- the modules that the members of the schemes read are checked as the reads of an item are
    let (_, reads) ← captureModuleReads Scheme.reportSchemes
    endItem (Typing.checkModuleReads reads)
    reportSilentRefusals

/-- The phases of a whole run, in order, for a program that loading assembled. -/
def pipeline (assembly : Assembly) : Array Phase :=
  sourcePhases assembly ++ #[types, defaults, defaultBodies, packages, schemes]

/-- The phases up to and including the one with a name. -/
def upTo (phases : Array Phase) (name : String) : Except String (Array Phase) :=
  match phases.findIdx? (·.name == name) with
  | some index => .ok (phases.extract 0 (index + 1))
  | none => .error s!"unknown frontend phase `{name}`"

end Zkc.Frontend.Driver
