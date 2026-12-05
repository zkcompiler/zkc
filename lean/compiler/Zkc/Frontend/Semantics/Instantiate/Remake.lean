module

public import Zkc.Frontend.Semantics.Instantiate.Roots

public section

set_option autoImplicit false

/-!
# A type found in a state that is discarded

The body of a loop of no iteration is typed apart, for the type of each collected name alone,
and what the typing made is forgotten: the state of the compiler is put back (TY10, TY16). A
type found on the way may name an instance that the typing made, a record at static arguments
that nothing else of the program uses. Putting the state back deletes that instance, and the
number that the type holds is then the number of whatever instance is made next.

`remakeType` makes such a type again in the state that was put back. An instance that the
saved state already had keeps its number. Keep that original prefix length fixed across all
collected types: reconstructing in a different order can reuse a discarded number for another
key. Every instance outside the prefix is requested again by its
key, read from the discarded state: its declaration at its static arguments, which are made
again in the same way where they name instances. The type then names instances that exist,
and nothing else that the body made remains: no body is typed for a function that only the
loop calls.
-/

namespace Zkc.Frontend.Instances

open Syntax
open Static

mutual
  /-- A type of the discarded state, in the present state. -/
  partial def remakeType (discarded : Compile.State) (sharedPrefix : Nat) (place : Span) :
      ClosedType → CompileM ClosedType
    | .nonzero field => .nonzero <$> remakeType discarded sharedPrefix place field
    | .seq element size => (.seq · size) <$> remakeType discarded sharedPrefix place element
    | .tuple components names => (.tuple · names) <$> components.mapM (remakeType discarded sharedPrefix place)
    | .nominal row arguments => .nominal row <$> arguments.mapM (remakeValue discarded sharedPrefix place)
    | .record inst => .record <$> remakeInstance discarded sharedPrefix place inst
    | .«variant» inst => .«variant» <$> remakeInstance discarded sharedPrefix place inst
    | .specification inst => .specification <$> remakeInstance discarded sharedPrefix place inst
    | .«opaque» «module» member arguments sorts => do
      return .«opaque» (← remakeInstance discarded sharedPrefix place «module») member
        (← arguments.mapM (remakeValue discarded sharedPrefix place)) sorts
    | type => pure type

  /-- A static value of the discarded state, in the present state. -/
  partial def remakeValue (discarded : Compile.State) (sharedPrefix : Nat) (place : Span) :
      StaticValue → CompileM StaticValue
    | .type type => .type <$> remakeType discarded sharedPrefix place type
    | .«module» inst => .«module» <$> remakeInstance discarded sharedPrefix place inst
    | value => pure value

  /-- The instance of the present state with the key that an instance of the discarded state
  has. -/
  partial def remakeInstance (discarded : Compile.State) (sharedPrefix : Nat) (place : Span) (inst : InstanceId) :
      CompileM InstanceId := do
    if inst < sharedPrefix && ((← get).table.entryAt? inst).isSome then return inst
    let some key := discarded.table.allocatedKey? inst
      | throw (.defect "a type names an instance that no state holds")
    let arguments ← key.arguments.mapM (remakeValue discarded sharedPrefix place)
    let owner ← key.owner.mapM (remakeInstance discarded sharedPrefix place)
    let description ← describeInstance key.declaration arguments key.specification owner
    match key.opaqueFor with
    | none =>
      let real ← instantiate key.declaration arguments { description, span := place }
        (specification := key.specification) (owner := owner)
      match key.view with
      | some view => protocolViewRecord real view place
      | none => return real
    | some standIn =>
      -- a stand-in is remade from its family: the modules of the instance and what is written
      let some family := discarded.results.families.entries[standIn.family]?
        | throw (.defect "a stand-in of a family that no state holds")
      let parameters ← family.parameters.mapM fun (reference, real) =>
        return (reference, ← remakeInstance discarded sharedPrefix place real)
      let written ← family.written.mapM fun written => do
        let applications ← written.applications.mapM fun (index, path, interface, names) =>
          return (index, path, interface, ← names.mapM (remakeName discarded sharedPrefix place))
        let sorts ← written.sorts.mapM fun (index, path, member, names, sort) =>
          return (index, path, member, ← names.mapM (remakeName discarded sharedPrefix place), sort)
        let opened ← written.opened.mapM fun (index, path, member, names, type) =>
          return (index, path, member, ← names.mapM (remakeName discarded sharedPrefix place),
            ← remakeType discarded sharedPrefix place type)
        return ({ applications, sorts, opened } : Written)
      standInOf (← internFamily { parameters, written }) standIn.index standIn.path place

  /-- A name with the values in it remade. -/
  partial def remakeName (discarded : Compile.State) (sharedPrefix : Nat) (place : Span) :
      FamilyName → CompileM FamilyName
    | .value value => .value <$> remakeValue discarded sharedPrefix place value
    | .own index path => pure (.own index path)
    | .fresh «module» member arguments =>
      return .fresh (← remakeName discarded sharedPrefix place «module») member
        (← arguments.mapM (remakeName discarded sharedPrefix place))
    | .nonzero field => .nonzero <$> remakeName discarded sharedPrefix place field
    | .seq element size => (.seq · size) <$> remakeName discarded sharedPrefix place element
    | .tuple components names =>
      (.tuple · names) <$> components.mapM (remakeName discarded sharedPrefix place)
    | .nominal row arguments =>
      .nominal row <$> arguments.mapM (remakeName discarded sharedPrefix place)
    | .made form declaration arguments specification view =>
      return .made form declaration (← arguments.mapM (remakeName discarded sharedPrefix place))
        specification view
end

end Zkc.Frontend.Instances
