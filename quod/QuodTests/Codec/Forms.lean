module

public meta import QuodTests.Codec.Words

/-!
# Small programs that hold every form of the language

Each program is code in hand as data: it is not checked and is not meant to run. Together the
programs hold every constructor and every structure of the data, and no list of theirs is empty
in all of them. Two neighbouring parts of one type hold two values, so that a reader that takes
one for the other reads another value. Of the node of a definition and of a package they hold each
list with several items, in an order and with two neighbours that are equal, and each number above a
machine's word (`nodes`); and they hold lists and bytes whose lengths take two digits (`lengths`).
-/

namespace QuodTests.Codec.Forms

open Quod.Datum

public meta section

/-! ## Pieces -/

def emptyHeader : Header := ⟨⟨[], [], [], []⟩, [], [], [], []⟩

def emptyDef : Def := { emptyHeader with signature := ⟨0, [], .bool, ⟨[], []⟩⟩, body := .mk [] 0 }

def emptyPackage : Package :=
  { emptyHeader with
    naturals := 0, parameters := [], state := .bool, uses := ⟨[], []⟩, operations := [] }

/-- Code in hand with nothing bound, whose body is some statements. -/
def holding (statements : List Statement) (result : Nat := 0) : Resolved :=
  .mk { emptyDef with body := .mk statements result } 0 [] [] [] []

/-- Code in hand with nothing bound that computes natural expressions. -/
def computing (values : List NatExpr) : Resolved :=
  holding (values.map fun value => .compute .nat (.natural value))

def two : Size := .mk [.mk 2 [] (.mk [])]

/-- Three times the parameter 1, times two to the index 0; and five. -/
def scaled : Size := .mk [.mk 3 [.parameter 1] (.mk [.mk 1 [.index 0] (.mk [])]), .mk 5 [] (.mk [])]

def table : Size := .mk [.mk 1 [.select [7, 0, 300] scaled] (.mk [])]

def summed : Size := .mk [.mk 1 [.sum table two, .index 1] (.mk [])]

/-- Two naturals and two families. -/
def statics : StaticArgs := ⟨[two, scaled], [.bytes, .nat]⟩

def leaf : Key := key% "tree.leaf"

def node : Key := key% "tree.node"

def body : Body := .mk [.exit .stop, .compute .bool (.boolean false)] 1

/-! ## The programs -/

/-- A definition with nothing in it. -/
def least : Resolved := holding []

/-- The natural expressions. The literals are of one byte, of two, wider than a machine's word, and
as wide as the constants of a field and of a group: 255, 257 and 513 bits. -/
def naturals : Resolved := computing [
  .literal 0, .literal 127, .literal 128, .literal (2 ^ 64), .literal (2 ^ 255 - 19),
  .literal (2 ^ 256), .literal (2 ^ 512 + 12345), .parameter 3, .index 4,
  .add (.literal 1) (.literal 2), .sub (.literal 3) (.literal 4), .mul (.literal 5) (.literal 6),
  .div (.literal 7) (.literal 8), .pow (.literal 9) (.literal 10), .bitLength (.literal 11)]

def types : Resolved := holding ([
  .bool, .nat, .bounded two, .bytes, .primitive leaf, .sequence .bool scaled,
  .tuple [], .tuple [.nat, .bytes], .variant [.bytes, .nat, .bool], .variant [],
  .parameter 1 [two, summed], .handle node [table] [.bool, .bytes]
  ].map fun type => .compute type (.tuple []))

def expressions : Resolved := holding ([
  .function leaf statics [2, 1, 0], .natural (.literal 6), .boolean true, .boolean false,
  .bytes ⟨#[]⟩, .bytes ⟨#[0, 128, 255]⟩, .tuple [3, 4], .project 5 6, .inject 7 8,
  .sequence [9, 10, 11], .handleName 12, .namedHandle node statics 13
  ].map (.compute .bool ·))

def statements : Resolved := holding [
  .compute .nat (.natural (.index 0)),
  .call .bytes 1 [two, scaled] [2, 3],
  .op .bool (.declared leaf) statics [4],
  .op .nat (.ofKind node .send) ⟨[], []⟩ [5],
  .op .nat (.ofKind node .receive) ⟨[], []⟩ [6],
  .op .nat (.ofKind node .query) ⟨[], []⟩ [7, 8],
  .exit .stop,
  .exit .reject,
  .branch .bool .boolean 9 [body, .mk [] 10],
  .branch .nat .natural 11 [.mk [] 12],
  .branch .bytes .variant 13 [],
  .loop (.tuple []) two .nat 14 [15, 16] .bytes body,
  .search (.variant []) scaled .bytes 17 [18] .nat (.mk [] 19),
  .run (.tuple [.nat]) body 20 [two] [21, 22] 23] 24

/-- The least definition with a vocabulary. `guarded` and `statementOnly` differ in each
function. -/
def vocabulary : Resolved :=
  .mk { emptyHeader with
    vocabulary := {
      types := [⟨key% "scalar", true⟩, ⟨key% "point", false⟩]
      functions := [
        ⟨key% "scale", ⟨1, [⟨2, .any⟩, ⟨0, .data⟩, ⟨3, .coin⟩]⟩, [.nat, .bytes], .bool, true,
          false⟩,
        ⟨key% "holds", ⟨0, []⟩, [], .bool, false, true⟩]
      operations := [
        ⟨.declared leaf, ⟨2, [.data, .coin]⟩, [.bytes, .nat], .bool⟩,
        ⟨.ofKind node .query, ⟨0, [.any]⟩, [], .bytes⟩]
      kinds := [⟨node, ⟨1, [.data]⟩, .bytes, .nat, .bool, key% "tree.entry", statics⟩] }
    signature := ⟨0, [], .bool, ⟨[], []⟩⟩, body := .mk [] 0 } 0 [] [] [] []

/-- The least definition with families, interfaces, slots and packages. -/
def interfaces : Resolved :=
  .mk {
    vocabulary := ⟨[], [], [], []⟩
    families := [⟨1, .coin⟩]
    interfaces := [.queries, .localOnly, .sent, .any]
    slots := [⟨1, [.nat], .bytes, ⟨[.declared leaf], [.direct 2, .hear 3]⟩⟩]
    packages := [
      ⟨2, [.bool], .nat, [.ofKind node .send], ⟨[.declared leaf], [.hear 1]⟩, [node, leaf]⟩]
    signature := ⟨3, [.bytes, .bool], .nat, ⟨[.ofKind leaf .receive], []⟩⟩
    body := .mk [] 1 } 0 [] [] [] []

/-- A package in hand with its own slot and package. -/
def package (below : List (ResolvedPackage × List Size)) : ResolvedPackage :=
  .mk { emptyHeader with
    naturals := 1, parameters := [.nat], state := .bytes, uses := ⟨[.declared leaf], []⟩
    operations := [(.declared node, body), (.ofKind leaf .send, .mk [] 2)]
    holds := [(leaf, .nat), (node, .bool)] }
    2 [.bool] [[.declared node]] [(least, [two])] below

/-- Code in hand with a filler in a slot and packages in packages, each at leading naturals. -/
def fillers : Resolved :=
  .mk emptyDef 3 [.nat, .bytes] [[.declared leaf, .ofKind node .query], []]
    [(holding [.exit .reject], [scaled, two]), (least, [])] [(package [(package [], [])], [table])]

/-- Five leading naturals. -/
def leading : List Size := [two, .mk [], .mk [], two, .mk []]

/-- Five families. -/
def families : List Ty := [.nat, .bool, .bool, .nat, .bool]

/-- What the parameters of five interfaces are bound to, the first to five operations. -/
def bindings : List (List OperationKey) :=
  let first : OperationKey := .declared key% "a"
  let second : OperationKey := .declared key% "b"
  [[first, second, second, first, second], [second], [second], [], [first]]

/-- What fills five slots. -/
def definitions : List (Resolved × List Size) :=
  let one := holding [.exit .stop]
  [(least, leading), (one, []), (one, []), (least, []), (one, [two])]

/-- What fills five slots for packages. -/
def packages : List (ResolvedPackage × List Size) :=
  let one (naturals : Nat) : ResolvedPackage := .mk emptyPackage naturals [] [] [] []
  [(one 1, leading), (one 2, []), (one 2, []), (one 1, []), (one 2, [two])]

/-- Code in hand with five of each thing that its node names, and a package with as many. -/
def nodes : Resolved :=
  let below : ResolvedPackage :=
    .mk emptyPackage (2 ^ 64 + 2) families bindings definitions packages
  .mk emptyDef (2 ^ 64 + 1) families bindings definitions ((below, []) :: packages)

/-- Lengths of two digits: of a list and of a sequence of bytes in a body, and of a list in a
node. -/
def lengths : Resolved :=
  let statements := .compute .bytes (.bytes ⟨Array.replicate 300 7⟩) ::
    List.replicate 128 (.exit .stop)
  .mk { emptyDef with body := .mk statements 0 } 0 (List.replicate 130 .nat) [] [] []

/-- The programs by name. -/
def programs : List (String × Resolved) := [
  ("form.least", least), ("form.naturals", naturals), ("form.types", types),
  ("form.expressions", expressions), ("form.statements", statements),
  ("form.vocabulary", vocabulary), ("form.interfaces", interfaces), ("form.fillers", fillers),
  ("form.nodes", nodes), ("form.lengths", lengths)]

/-- The constructors of code that no program holds. -/
def unheld : List String :=
  let held := programs.flatMap (wordsOf ·.2)
  constructors.filter fun form => !held.contains form

#guard unheld == []

/-- Whether code in hand is read back from the bytes that it is stored as. -/
def readsBack (code : Resolved) : Bool :=
  let bytes := Bytes.encode Resolved.write code
  match Bytes.decode Resolved.read bytes with
  | .ok read => Bytes.encode Resolved.write read == bytes && words read == words code
  | .error _ => false

#guard programs.all (readsBack ·.2)

end

end QuodTests.Codec.Forms
