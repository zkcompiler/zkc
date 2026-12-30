module

public import QuodLibrary.Commitment.Datum
public import QuodLibrary.Transport.Datum

/-!
# The two wrappers of the line with the packages that keep the commitments

The verifier's wrapper (`verifierDef`) checks that the proof is chunks end to end, starts the line
from its root, the tag, the naturals and the claim (`startCode`), reads the setups of the uses
from the claim through its fourth slot (`setupsSlot`, filled by `setupsDef?`), and then runs,
under the line's package and inside it the package that checks the commitments, the hearer and
then the decision; the bytes left are looked at after both (`verifierCode`). The prover's wrapper
(`senderDef`) starts the line in the same way and runs, under the line's sender and inside it the
package that commits, the speaking group's program and then the decision on its transcript; the
proof is what was said (`senderCode`). The hearer's slot asks the receive of each kind and the
decision's slot the query of each kind (`keysOf`). The root is bytes that the wrapper holds, the
same text at every root.

**In hand** (`verifierInHand`, `senderInHand`): each wrapper as an instance with naturals of its
own, which its families are written over and which each filler of a slot is given (`ownNaturals`;
the speaking group's program then the addresses of the roles), with the line's package or the
line's sender first and the package that checks or commits second, in hand over the code of the
uses (`checkingInHand`) or over what a prover runs of them (`committingInHand`).

SKELETON: real.
-/

namespace QuodLibrary.Transport

open Quod.Datum QuodLibrary.Commitment

@[expose] public section

/-- The keys of one operation of each kind. -/
def keysOf (operation : KindOperation) (kinds : List KindDecl) : List OperationKey :=
  kinds.map fun kind => .ofKind kind.key operation

/-- The slot that reads the setups from the claim, for a claim is of a family and a wrapper cannot
look into it. It asks nothing. `setupsDef?` fills it. -/
def setupsSlot (setups : Ty) : Signature := ⟨0, [claim], setups, noKeys⟩

/-- The type of the part of a value at a path of places. -/
def partAt : Ty → List Nat → Option Ty
  | type, [] => some type
  | .tuple items, place :: rest => items[place]?.bind (partAt · rest)
  | _, _ :: _ => none

/-- The part of a value at a path, its type known at each place. -/
def partCode {V : Type} : Ty → V → List Nat → (V → Binders.Code V) → Binders.Code V
  | _, value, [], rest => rest value
  | .tuple items, value, place :: path, rest =>
    .compute (items.getD place Core.unit) (.project value place) fun part =>
      partCode (items.getD place Core.unit) part path rest
  | _, value, _ :: _, rest => rest value

/-- **What fills the slot of the setups**: for each use the path in the claim to its setup, or none
where the use takes the unit. No code where a path does not lead to the type that the use takes. -/
def setupsDef? (vocabulary : Vocabulary) (naturals : Nat) (claim : Ty) (uses : List Use)
    (paths : List (Option (List Nat))) : Option Def :=
  let fits (entry : Use × Option (List Nat)) : Bool := match entry.2 with
    | some path => partAt claim path == some entry.1.code.setup
    | none => entry.1.code.setup == Core.unit
  if uses.length = paths.length ∧ (uses.zip paths).all fits then
    some { vocabulary, families := [], interfaces := [], slots := [], packages := [],
           signature := ⟨naturals, [claim], setupsType uses, noKeys⟩
           body := (Binders.Code.each (V := Nat) (fun path rest => match path with
              | some path => partCode claim 0 path rest
              | none => .compute Core.unit (.tuple []) rest) paths fun parts =>
                .compute (setupsType uses) (.tuple parts) .ret).body 1 }
  else none

/-- The start of the line (`lineStart`), with binders: root, tag, naturals, claim. -/
def startCode (root : ByteArray) (profile naturalsAt : Nat) {V : Type} (tag claimed : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  let written (type : Ty) (value : V) := Binders.Expression.function (V := V)
    Core.formatWrite.key ⟨[.literal profile], [type]⟩ [value]
  let joined (first second : V) := Binders.Expression.function (V := V)
    Core.bytesConcat.key noStatics [first, second]
  .compute .bytes (.bytes root) fun root =>
  .compute .bytes (written .bytes root) fun rootFrame =>
  .compute .bytes (written .bytes tag) fun tagFrame =>
  .call .bytes naturalsAt [] [] fun naturals =>
  .compute .bytes (written .bytes naturals) fun naturalsFrame =>
  .compute .bytes (written claim claimed) fun claimBytes =>
  .compute .bytes (written .bytes claimBytes) fun claimFrame =>
  .compute .bytes (joined tagFrame naturalsFrame) fun first =>
  .compute .bytes (joined first claimFrame) fun input =>
  .compute .bytes (written .bytes input) fun inputFrame =>
  .compute .bytes (joined rootFrame inputFrame) rest

/-- The state of the line's packages, from bytes and a line. -/
def closedState (width capacity : Nat) {V : Type} (bytes line : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (blockType width capacity) (.inject 0 nothing) fun closed =>
  .compute (stateType width capacity) (.tuple [bytes, line, closed]) rest

/-- **The wrapper of a verifier with commitments**: under the line's package and, in it, the package
of the commitments at the setups read from the claim, the hearer and THEN the decision; the bytes
left are looked at after both. -/
def verifierCode (root : ByteArray) (setups : Ty) (profile width capacity : Nat) {V : Type}
    (tag claimed proof : V) : Binders.Code V :=
  .compute .bool (.function chunked.key noStatics [proof]) fun framed =>
  .branch output framed (rejected output)
    (startCode root profile 2 tag claimed fun line =>
      closedState width capacity proof line fun start =>
      .call setups 3 [] [claimed] fun given =>
      .under (.tuple [output, stateType width capacity])
        (.compute Core.unit (.tuple []) fun nothing =>
          .under (.tuple [output, Core.unit])
            (.call transcript 0 [] [claimed] fun heard =>
              .call output 1 [] [claimed, heard] .ret) 1 [] [given] nothing fun ran =>
          .compute output (.project ran 0) .ret)
        0 [.literal profile] [] start fun ran =>
      .compute output (.project ran 0) fun result =>
      .compute (stateType width capacity) (.project ran 1) fun after =>
      .compute .bytes (.project after 0) fun left =>
      .compute .bytes (.bytes ByteArray.empty) fun empty =>
      .compute .bool (.function Core.dataEq.key ⟨[], [.bytes]⟩ [left, empty]) fun whole =>
      .branch output whole (rejected output) (.ret result) .ret) .ret

/-- The verifier as a definition. The commitments' package is its second package; a protocol with no
oracle message has the wrapper with the line's package alone (`lineVerifier`). `setups` is the type
of its parameter. The output is of data. The decision asks queries and nothing else, as the theory's
decision does, so no interface is a parameter. -/
def verifierDef (vocabulary : Vocabulary) (kinds : List KindDecl) (setups : Ty)
    (keeper : PackageSignature) (root : ByteArray) (profile width capacity : Nat) : Def where
  vocabulary
  families := [⟨0, .data⟩, ⟨0, .any⟩, ⟨0, .data⟩]
  interfaces := []
  slots := [⟨0, [claim], transcript, [Core.coin.key, Core.receive.key] ++ keysOf .receive kinds⟩,
    ⟨0, [claim, transcript], output, keysOf .query kinds⟩, naturalsSlot, setupsSlot setups]
  packages := [(linePackage width capacity).signature, keeper]
  signature := ⟨0, [.bytes, claim, .bytes], output,
    ⟨(hash width capacity).key :: keeper.uses.keys.filter (!Core.isInteraction ·), []⟩⟩
  body := (verifierCode root setups profile width capacity (V := Nat) 0 1 2).body 3

/-- The family of the roles' results in the sender, after its claim, witness, transcript and
output. -/
def results : Ty := .parameter 4 []
/-- The family of the transcript in the sender. -/
def senderTranscript : Ty := .parameter 2 []
/-- The family of the output in the sender. -/
def senderOutput : Ty := .parameter 3 []
/-- What the sender's speaking group gives: the transcript, the output and the results. -/
def senderSpoken : Ty := .tuple [senderTranscript, senderOutput, results]

/-- **The wrapper of a prover with commitments**: under the line's sender and, in it, the package
that commits, the speaking group's program and THEN the decision on its transcript. The proof is
what was said. -/
def senderCode (root : ByteArray) (setups : Ty) (profile width capacity : Nat) {V : Type}
    (tag claimed witnessed : V) : Binders.Code V :=
  startCode root profile 2 tag claimed fun line =>
  .compute .bytes (.bytes ByteArray.empty) fun said =>
  closedState width capacity said line fun start =>
  .call setups 3 [] [claimed] fun given =>
  .under (.tuple [Core.unit, stateType width capacity])
    (.compute Core.unit (.tuple []) fun nothing =>
      .under (.tuple [Core.unit, Core.unit])
        (.call senderSpoken 0 [] [claimed, witnessed] fun spoken =>
          .compute senderTranscript (.project spoken 0) fun heard =>
          .call senderOutput 1 [] [claimed, heard] fun _ => .ret nothing) 1 [] [given] nothing
        fun ran =>
      .compute Core.unit (.project ran 0) .ret)
    0 [.literal profile] [] start fun ran =>
  .compute (stateType width capacity) (.project ran 1) fun after =>
  .compute .bytes (.project after 0) .ret

/-- The prover as a definition. The witness is of data, for it is in scope under the package that
commits, and what may hold a handle of a held kind is refused there (`Place.keepsHandles`). -/
def senderDef (vocabulary : Vocabulary) (kinds : List KindDecl) (setups : Ty)
    (local_ : List OperationKey) (keeper : PackageSignature) (root : ByteArray)
    (profile width capacity : Nat) : Def where
  vocabulary
  families := [⟨0, .data⟩, ⟨0, .data⟩, ⟨0, .any⟩, ⟨0, .data⟩, ⟨0, .any⟩]
  interfaces := []
  slots := [⟨0, [claim, witness], senderSpoken,
      ⟨[Core.send.key, Core.getCoin.key] ++ keysOf .send kinds ++ local_, []⟩⟩,
    ⟨0, [claim, senderTranscript], senderOutput, keysOf .query kinds⟩, naturalsSlot,
    setupsSlot setups]
  packages := [(senderPackage width capacity).signature, keeper]
  signature := ⟨0, [.bytes, claim, witness], .bytes,
    ⟨(hash width capacity).key :: keeper.uses.keys.filter (!Core.isInteraction ·) ++ local_, []⟩⟩
  body := (senderCode root setups profile width capacity (V := Nat) 0 1 2).body 3

/-! ## The two wrappers in hand -/

/-- The leading naturals of a filler that is given every natural of the instance, in order. -/
def ownNaturals (count : Nat) : List Size := (List.range count).map Size.parameter

/-- The package that checks the commitments, in hand: the checks of the uses fill its slots. -/
def checkingInHand (vocabulary : Vocabulary) (uses : List Use) : ResolvedPackage :=
  .mk (checkingPackage vocabulary uses) 0 [] [] (uses.map fun use => (use.code.check, [])) []

/-- The package that commits, in hand: the commitment and the presentation that a prover runs of
each use fill its slots. -/
def committingInHand (vocabulary : Vocabulary) (uses : List CommittingUse) : ResolvedPackage :=
  .mk (committingPackage vocabulary uses) 0 [] []
    (uses.flatMap fun use => [(use.committing.commit, []), (use.committing.present, [])]) []

/-- **The verifier in hand**: the verifier's wrapper at the uses, with `naturals` of its own and
the claim's, the transcript's and the output's types over them, the hearer, the decision, the
code of the naturals and the reader of the setups each given those naturals, and the line's
package and the package that checks the commitments in hand. -/
def verifierInHand (vocabulary : Vocabulary) (uses : List Use) (root : ByteArray)
    (profile width capacity : Nat) (hearer decision reader : Resolved) (naturals : Nat)
    (families : List Ty) : Resolved :=
  .mk (verifierDef vocabulary (uses.map (·.kind)) (setupsType uses)
      (checkingPackage vocabulary uses).signature root profile width capacity)
    naturals families []
    [(hearer, ownNaturals naturals), (decision, ownNaturals naturals),
      (.mk (naturalsCode profile width capacity naturals) 0 [] [] [] [], ownNaturals naturals),
      (reader, ownNaturals naturals)]
    [(.mk (linePackage width capacity) 0 [] [] [] [], []), (checkingInHand vocabulary uses, [])]

/-- **The sender in hand**: the sender's wrapper at the uses, with `naturals` of its own and the
claim's, the witness's, the transcript's, the output's and the results' types over them; the
speaking group's program given those naturals and then the addresses `roles` of the roles, the
decision, the code of the naturals and the reader of the setups given those naturals; and the
line's sender and the package that commits in hand. `local_` is what the speaking group performs
that is no interaction. -/
def senderInHand (vocabulary : Vocabulary) (uses : List CommittingUse)
    (local_ : List OperationKey) (root : ByteArray) (profile width capacity : Nat)
    (speaker decision reader : Resolved) (naturals : Nat) (roles : List Nat)
    (families : List Ty) : Resolved :=
  .mk (senderDef vocabulary ((checkedUses uses).map (·.kind)) (setupsType (checkedUses uses))
      local_ (committingPackage vocabulary uses).signature root profile width capacity)
    naturals families []
    [(speaker, ownNaturals naturals ++ roles.map Size.literal), (decision, ownNaturals naturals),
      (.mk (naturalsCode profile width capacity naturals) 0 [] [] [] [], ownNaturals naturals),
      (reader, ownNaturals naturals)]
    [(.mk (senderPackage width capacity) 0 [] [] [] [], []),
      (committingInHand vocabulary uses, [])]

end

end QuodLibrary.Transport
