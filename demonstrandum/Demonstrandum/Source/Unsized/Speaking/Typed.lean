module

public import Demonstrandum.Source.Unsized.Computed
public import Demonstrandum.Source.Unsized.Speaking.Loop

/-!
# A protocol that speaks, at the types that its values are written at

`Spoken`: what the speaking roles of an exported protocol pass, at a typed claim and at
witnesses without lengths. The claim and the output are what everyone holds, and an author says of
them what a relation of the claims says; a witness and a result are of one role, and of them an
author says what the role computes.

`Spoken.of_nodes`: it follows from what the group is owed at the nodes of the layout.
`Talk.Speaks.called`: what a caller takes of it.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum Demonstrandum.Unsized OracleSpec OracleComp
open Demonstrandum.Source.Round (speakers)

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} [∀ type, SampleableType (CoinOf I type)]

/-- **What the speaking roles of an exported protocol pass**, at a typed claim and at their
witnesses: their run is accepted, with no error, at an output and with results of which `holds`
holds. -/
def Spoken (answers : QueryImpl (Asks I) Id) (exported : Exported v) (sizes : List Nat)
    {claimType outputType : GroundTy} {shapes others : List Shape}
    (witnessTypes resultTypes : List GroundTy) (claim : El I.carrier claimType)
    (witnesses : Shape.Values I.carrier shapes)
    (holds : El I.carrier outputType → Shape.Values I.carrier others → Prop) : Prop :=
  Speaking answers exported sizes (encode I.carrier claimType claim)
    (Shape.writeAll shapes witnessTypes witnesses) fun output results => ∃ next left,
      output = encode I.carrier outputType next ∧
        results = Shape.writeAll others resultTypes left ∧ holds next left

variable {answers : QueryImpl (Asks I) Id} {exported : Exported v} {sizes : List Nat}
  {claimType outputType : GroundTy} {shapes others : List Shape}
  {witnessTypes resultTypes : List GroundTy} {claim : El I.carrier claimType}
  {witnesses : Shape.Values I.carrier shapes}
  {holds : El I.carrier outputType → Shape.Values I.carrier others → Prop}

/-- What holds of the output and the results may be weakened. -/
theorem Spoken.mono {weaker : El I.carrier outputType → Shape.Values I.carrier others → Prop}
    (spoken : Spoken answers exported sizes witnessTypes resultTypes claim witnesses holds)
    (weaken : ∀ next left, holds next left → weaker next left) :
    Spoken answers exported sizes witnessTypes resultTypes claim witnesses weaker :=
  Speaking.mono spoken fun _ _ ⟨next, left, gave, kept, known⟩ =>
    ⟨next, left, gave, kept, weaken next left known⟩

section Call

variable {root : ResolvedDescription} {callees : List (Exported v × List Nat)}
  {answer : QueryImpl (signature I) (OptionT ProbComp)} {own addresses : List Nat}
  {counted : own.length = naturalsOf root} {indices : List Nat} {node : LayoutNode}
  {rest : List LayoutNode} {joint : List (Val I.carrier)} {after : List (Val I.carrier) → Prop}
  {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock}

/-- **A call of a protocol that speaks**, at a claim and at witnesses that stand in scope. What is
asked beside it is closed. What follows is owed at whatever the call gives, of which `holds`
holds. -/
theorem Talk.Speaks.called {protocol : Nat} {naturals : List Size} {players : List Nat}
    {claimAt : Nat} {places : List Nat} {output : Ty} {results : List Ty} {transcript : Ty}
    {given leading : List Nat} (long : addresses.length = root.source.signature.roles.length)
    (shape : node = .node (.invoke protocol naturals players claimAt places output results
      transcript) binds wire blocks)
    (covered : calls (speakers root).contains (.node (.invoke protocol naturals players claimAt
      places output results transcript) binds wire blocks) = true)
    (size : naturals.mapM (sized (benchOf I root own).naturals indices) = .ok given)
    (found : callees[protocol]? = some (exported, leading))
    (filled : (placeOf I root (speakers root) (own ++ addresses)).child protocol players =
      some fun given values => exported.description.run I (speakers exported.description)
        (leading ++ given) values)
    (played : (players.all (· < root.source.signature.roles.length) &&
      decide (players.length = exported.description.source.signature.roles.length) &&
      decide ((players.map (speakers root).contains).count true =
        (speakers exported.description).length)) = true)
    (claims : joint[claimAt]? = some (encode I.carrier claimType claim))
    (names : namedBy (.tuple []) (speakers root).contains players places joint =
      Shape.writeAll shapes witnessTypes witnesses)
    (spoken : Spoken answers exported (leading ++ given) witnessTypes resultTypes claim witnesses
      holds)
    (later : ∀ fields next left, holds next left →
      (talkOf answers root callees answer own addresses counted).Speaks indices rest
        ((spread (.tuple []) (players.map (speakers root).contains)
          (Shape.writeAll others resultTypes left)).reverse ++
            encode I.carrier outputType next :: fields :: joint) after) :
    (talkOf answers root callees answer own addresses counted).Speaks indices (node :: rest)
      joint after :=
  .speaking long shape covered size found filled played claims names spoken
    fun | fields, _, _, ⟨next, left, rfl, rfl, known⟩ => later fields next left known

end Call

section Root

variable {source : Description} {own : Nat} {families : List Ty}
  {bindings : List (List OperationKey)} {slots : List (Resolved × List Size)}
  {packages : List (ResolvedPackage × List Size)}
  {protocols : List (ResolvedDescription × List Size)} {callees : List (Exported v × List Nat)}

/-- **From the nodes to the protocol**, at the types that its values are written at. -/
theorem Spoken.of_nodes (counted : sizes.length = naturalsOf exported.description)
    (root : exported.description = .mk source own families bindings slots packages protocols)
    (linked : Links (sizes.take own) protocols callees)
    (callee : ∀ entry ∈ callees, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
        Callee (I := I) (decode I.carrier) (fixedAnswers (Val I.carrier) answers) entry.1
          (entry.2 ++ sizes) claim)
    (accepted : acceptsLinked callees exported.description = true)
    (viewed : (source.view (speakers exported.description)).isOk = true)
    (witnessed : (Shape.writeAll shapes witnessTypes witnesses).length =
      (speakers exported.description).length)
    (speaks : ∀ (answer : QueryImpl (signature I) (OptionT ProbComp)) (addresses : List Nat),
      addresses.length = exported.description.source.signature.roles.length →
        (talkOf answers exported.description callees answer sizes addresses counted).Speaks []
          source.nodes
          (spokenStart (speakers exported.description).contains source.signature.roles.length
            (encode I.carrier claimType claim) (Shape.writeAll shapes witnessTypes witnesses))
          fun last => ∃ next left,
            last[source.outputAt]? = some (encode I.carrier outputType next) ∧
              namedBy (.tuple []) (speakers exported.description).contains
                (List.range source.signature.roles.length) source.resultsAt last =
                  Shape.writeAll others resultTypes left ∧ holds next left) :
    Spoken answers exported sizes witnessTypes resultTypes claim witnesses holds :=
  Speaking.of_nodes answers counted root linked callee accepted viewed witnessed
    fun answer addresses long => (speaks answer addresses long).mono
      fun _ ⟨next, left, gave, kept, known⟩ => ⟨_, gave, next, left, rfl, kept, known⟩

end Root

/-! ## A typed value that a role has alone -/

omit [∀ type, SampleableType (CoinOf I type)] in
/-- **What gives a typed value gives what is written of it without its lengths.** -/
theorem loosened (missing : (key : Key) → I.carrier key) {shape : Shape} {type : GroundTy}
    (fits : shape.At type) {process : Process I (Val I.carrier)} {value : El I.carrier type}
    (gives : process = pure (encode I.carrier type value)) :
    process = pure (shape.write type (shape.loosen missing type value)) :=
  gives.trans (congrArg pure (Shape.encode_loosen missing fits value))

end

end Demonstrandum.Source.Law
