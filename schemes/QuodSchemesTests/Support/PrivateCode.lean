module

public import Demonstrandum.Statement.Scheme
public import Quod.Datum.Equality

/-!
# The published verifier and the private code of the prover

A scheme is changed in the code that the prover alone runs. In the protocol of its claim the prover
has one value more, for itself: it computes the value by a function that nothing else of the scheme
mentions, or performs an operation that nothing else mentions, and the value is of a type that
nothing else mentions. The vocabulary and the header of the protocol declare the three.

The verifier of the changed scheme is the published one, so it has the same bytes and the same
digest, and the prover is another program (`Unmoved`). Each scheme is so, whatever deploys it: by
its transcript, over the line, and over the line with a commitment
(`QuodSchemesTests.<scheme>.PrivateCode`). The control is the same value computed by everyone: the
verifier computes it too, and is another program.

The repeated round and the opened entry are changed elsewhere too: in the round that the protocol
calls, in what a loop carries, in the witness of the prover and in what it asks.
-/

@[expose] public section

namespace QuodSchemesTests

open Quod.Datum Demonstrandum

/-- A type that no scheme mentions. The key is longer than those of the schemes, so in a list in
the order of the keys the declaration is the last. -/
def noteType : TypeDecl := ⟨key% "a.note.that.the.prover.keeps.for.itself", false⟩

/-- A function that no scheme mentions, with a result of that type. -/
def note : FunctionDecl :=
  ⟨key% "a.note.that.the.prover.keeps.for.itself.new", ⟨0, []⟩, [], .primitive noteType.key, false,
    false⟩

/-- An operation that no scheme mentions, with a reply of that type. -/
def ask : OperationDecl :=
  ⟨.declared key% "a.note.that.the.prover.keeps.for.itself.ask", ⟨0, []⟩, [],
    .primitive noteType.key⟩

/-- A vocabulary with the three declarations. -/
def noted (vocabulary : Vocabulary) : Vocabulary :=
  { vocabulary with
    types := vocabulary.types ++ [noteType]
    functions := vocabulary.functions ++ [note]
    operations := vocabulary.operations ++ [ask] }

/-- The value of the function. -/
def newNote : Action := .compute (.primitive noteType.key) (.function note.key ⟨[], []⟩ [])

/-- A signature whose first role performs these operations of its own too. -/
def performing (keys : List OperationKey) (signature : DescriptionSignature) :
    DescriptionSignature :=
  { signature with roles := match signature.roles with
      | first :: others =>
        { first with own := { first.own with keys := first.own.keys ++ keys } } :: others
      | [] => [] }

/-- A protocol with a step before its last one, with the three declarations in its header, and
with these operations in the record of its first role. In the schemes the last step gives the empty
tuple and reads no value, and the protocol yields nothing else, so no position after the new step
names another value. -/
def withStep (step : Step) (keys : List OperationKey) : ResolvedDescription → ResolvedDescription
  | .mk code naturals sizes types slots packages protocols =>
    .mk { code with
      vocabulary := noted code.vocabulary
      signature := performing keys code.signature
      body := match code.body with
        | .mk steps results => .mk (steps.dropLast ++ step :: steps.getLast?.toList) results }
      naturals sizes types slots packages protocols

/-- A scheme with a step more in the protocol of its claim, which is the last of its stages. -/
def changed (scheme : CheckedScheme) (step : Step) (keys : List OperationKey := []) :
    CheckedScheme :=
  { scheme with stages :=
      scheme.stages.dropLast ++ (scheme.stages.getLast?.map (withStep step keys)).toList }

/-- Whether a program is generated and is not `published`. -/
def another (published : Resolved) (program : Option Resolved) : Bool :=
  program.any (decide <| · ≠ published)

/-- What is said of a scheme that is changed in the code of its prover alone, at a vocabulary and a
registry: it is admitted, its verifier is the published one and its prover is not. -/
abbrev OfProver (mine : CheckedScheme) (vocabulary : Vocabulary) (deployments : Deployments)
    (verifier prover : Resolved) : Prop :=
  mine.admitted vocabulary deployments = true ∧
    mine.verifier vocabulary deployments = some verifier ∧
    another prover (mine.prover vocabulary deployments) = true

/-- What is said of a scheme at a vocabulary and a registry, of its published verifier and prover.
Where the prover, which is the role 0, computes the value for itself, and where it performs the
operation, the change is of the prover alone. Where everyone computes the value, the scheme is
admitted too, and its verifier is not the published one. -/
abbrev Unmoved (scheme : CheckedScheme) (vocabulary : Vocabulary) (deployments : Deployments)
    (verifier prover : Resolved) : Prop :=
  (∀ mine ∈ [changed scheme (.own 0 newNote),
      changed scheme (.perform 0 ask.reply ask.key ⟨[], []⟩ []) [ask.key]],
    OfProver mine (noted vocabulary) deployments verifier prover) ∧
    let shared := changed scheme (.shared newNote)
    shared.admitted (noted vocabulary) deployments = true ∧
      another verifier (shared.verifier (noted vocabulary) deployments) = true

end QuodSchemesTests
