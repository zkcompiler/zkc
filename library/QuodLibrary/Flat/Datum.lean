module

public import Quod.Datum.Commitment
public import QuodLibrary.Digest.Datum

/-!
# The flat hash as a commitment

The flat hash commits to a payload of any kind with no type parameter by one hash of the bytes
of the whole payload (`payloadHash`). Nothing is kept, and the evidence of an occurrence is the
payload itself: the check asks the hash of the payload in the evidence, compares it with the
commitment, and compares the answer with the kind's own read of the payload at the index
(`checkCode`). `code` is the flat hash as the code of a commitment, and `commitmentUnit` the flat
hash as a unit that a deployment chooses, its argument the bytes of a digest.

The unit declares the hash, and the type of a digest that is said with its two functions (`names`,
`declarations`), all under the key of the use (`Key.within`), as `mask/flat.hash`. The commitment is
the digest packed, and the check packs the digest that it asked before it compares the two.

The record of the unit (`record`) is what a text names and a deployment uses: a use gives the bytes
of a digest, and the function that computes the hash. Its meaning is a function of Lean elsewhere
(`QuodLibrary.Flat.Unit`), and the record has the digest of its term.

SKELETON: real.
-/

namespace QuodLibrary.Flat

open Quod.Datum
open QuodLibrary.Digest (Names digest noStatics)

@[expose] public section

/-- The hash of the bytes of a whole payload, under the key of the use. -/
def payloadHash (use : Key) (width : Nat) : OperationDecl :=
  ⟨.declared (Key.within use key% "flat.hash"), ⟨0, []⟩, [.bytes], digest width⟩

/-- The names of the type of a digest that is said and of its two functions, under the key of the
use. -/
def names (use : Key) : Names :=
  .within use key% "flat.digest" key% "flat.pack" key% "flat.unpack"

/-- The declarations of the unit, in increasing order of keys. -/
def vocabulary (use : Key) (width : Nat) : Vocabulary :=
  ⟨[(names use).declared], (names use).functions width, [payloadHash use width], []⟩

/-- The declarations that the unit owns at the key of a use: the type of a digest that is said, its
two functions and the hash. -/
def declarations (use : Key) (width : Nat) : UnitData :=
  ⟨⟨Key.within use key% "flat", 1⟩, vocabulary use width, vocabulary use width⟩

/-- The vocabulary of the code of the flat hash: the unit's declarations, with the types and the
functions that a payload needs. -/
abbrev space (use : Key) (width : Nat) (types : List TypeDecl) (functions : List FunctionDecl) :
    Vocabulary :=
  Digest.joined (vocabulary use width) types functions

/-- The hash of a payload's bytes in the format of its type at a profile, given to the rest. -/
def hashCode (use : Key) (profile width : Nat) (payloadType : Ty) {V : Type} (payload : V)
    (rest : V → Binders.Code V) : Binders.Code V :=
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal profile], [payloadType]⟩ [payload])
    fun bytes => .op (digest width) (payloadHash use width).key noStatics [bytes] rest

/-- The check: the root is the hash of the payload in the evidence, packed, and the answer is the
kind's own read of it at the index. -/
def checkCode (use : Key) (profile width : Nat) (kind : KindDecl) {V : Type}
    (root index answer payload : V) : Binders.Code V :=
  hashCode use profile width kind.payload payload fun bytes =>
  .compute (names use).said (.function (names use).pack noStatics [bytes]) fun found =>
  .compute .bool (.function Core.dataEq.key ⟨[], [(names use).said]⟩ [found, root]) fun rooted =>
  .compute kind.answer (.function kind.read kind.readArgs [payload, index]) fun held =>
  .compute .bool (.function Core.dataEq.key ⟨[], [kind.answer]⟩ [held, answer]) fun read =>
  .compute .bool (.function Core.boolAnd.key noStatics [rooted, read]) .ret

/-- The commitment of a payload: its hash packed, and nothing kept. -/
def commitCode (use : Key) (profile width : Nat) (kind : KindDecl) {V : Type} (payload : V) :
    Binders.Code V :=
  hashCode use profile width kind.payload payload fun bytes =>
  .compute (names use).said (.function (names use).pack noStatics [bytes]) fun root =>
  .compute Core.unit (.tuple []) fun nothing =>
  .compute (.tuple [(names use).said, Core.unit]) (.tuple [root, nothing]) .ret

/-- **The flat hash as a commitment to any kind with no type parameter.** -/
def code (use : Key) (profile width : Nat) (types : List TypeDecl) (functions : List FunctionDecl)
    (kind : KindDecl) : CommitmentCode :=
  let vocabulary := space use width types functions
  let naturals := kind.statics.naturals
  let asks : Interface := ⟨[(payloadHash use width).key], []⟩
  { vocabulary
    setup := Core.unit
    com := (names use).said
    evidence := kind.payload
    kept := Core.unit
    check := Resolved.closed vocabulary naturals
      [Core.unit, (names use).said, kind.index, kind.answer, kind.payload] .bool asks
      ((checkCode use profile width kind (V := Nat) 1 2 3 4).body 5)
    commit := Resolved.closed vocabulary naturals [Core.unit, kind.payload]
      (.tuple [(names use).said, Core.unit]) asks
      ((commitCode use profile width kind (V := Nat) 1).body 2)
    present := Resolved.closed vocabulary naturals
      [Core.unit, kind.payload, Core.unit, kind.index] kind.payload
      ⟨[], []⟩ ((Binders.Code.ret (V := Nat) 1).body 4) }

/-- The flat hash as a unit of the deployment, its argument the bytes of a digest. -/
def commitmentUnit : CommitmentUnit where
  name := key% "flat"
  code? use profile arguments types functions kind :=
    match arguments with
    | [width] => if kind.statics.types.isEmpty then
        some (code use profile width types functions kind) else none
    | _ => none

/-- The class of the queries of the hash. -/
def hashClass : Key := key% "queries"

/-- **The record of the unit.** It does not take digests of no bytes, which are all the same. -/
def record : UnitRecord where
  name := ⟨commitmentUnit.name, 1⟩
  part := .commitment
  opens := [.bytes]
  settings := [key% "digest"]
  classes := [hashClass]
  declares := fun use arguments _ =>
    match arguments with
    | [width] => if width = 0 then none else some (declarations use width)
    | _ => none
  meaning := 0xee5814617176744570ffe1575aa39756c13c61d205bcdf0d9a2a4186b530ade3

end

end QuodLibrary.Flat
