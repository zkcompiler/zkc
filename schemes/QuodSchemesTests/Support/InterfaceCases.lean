module

public meta import Demonstrandum.Statement.Published
public meta import QuodLibrary.Catalogue
public meta import QuodSchemes.OpenedEntry.Spec
public meta import QuodSchemes.RepeatedRound.Spec
public meta import QuodSchemesTests.OpenedEntry.Catalogue
public meta import QuodSchemesTests.Support.ReaderCases

/-!
# What a program may ask, as cases of the native command

`write` writes `interfaces.txt`: small programs with the parameters and the result of a verifier and
of a prover of a Boolean claim, each with another interface, at a deployment that is named as its
record is among the cases of deployments (`QuodSchemesTests.Support.ReleaseCases.closing`), and what
a statement of an instance asks of each (`Demonstrandum.Model.IsProgram`,
`Quod.Datum.Instance.wellFormed`):

* `checked`: that the check of code takes the program;
* `covered`: that the model of the deployment answers every operation that the program may ask
  (`Demonstrandum.Execution.covers`);
* `alone`: that none of them is of an interaction (`Quod.Datum.Resolved.alone`);
* `carried`: that the deployment carries the program, as its verifier
  (`Demonstrandum.Catalogue.carries`). It carries none of these.

Most are at the deployment of the repeated round, whose units declare no kind of messages. No
program but one asks anything, so its interface alone decides of the first three. A program with the
draw of a sample beside each of the same shape with an operation of an interaction shows that it is
the operation which is refused, and not that there is an interface.

One hashes the purpose of the line of that deployment (`purpose`), and accepts whatever proof it is
given, as each verifier here does. So a verifier may be checked code that asks what it may and
hashes the purpose of its line, and accept everything: that a deployment carries its verifier is
asked beside these.

Some are at the deployment of the opened entry, of which a unit declares a kind (`ofEntries`). The
model answers a query of that kind out of the messages that were sent, and a query is not of an
interaction. So a statement may be about a program that may ask one. A program that runs alone sends
nothing, so in the model a run that asks one ends with a fault. The native command has no message
of a kind, and refuses the program.
-/

namespace QuodSchemesTests.Support.InterfaceCases

open Demonstrandum Quod.Datum

public meta section

/-- What a program may ask: some operations, and what fills the parameters of its interface, each at
a bound, of which the interface has some. `first` is what the program does before it gives its
value. -/
structure Asking where
  name : String
  keys : List OperationKey := []
  parameters : List InterfaceUse := []
  bounds : List InterfaceBound := []
  bound : List (List OperationKey) := []
  first : List Statement := []

/-- A kind of messages, each a Boolean that is asked at nothing. -/
def flag : KindDecl :=
  ⟨key% "flag", ⟨0, []⟩, .sequence .bool (.literal 1), .bounded (.literal 1), .bool,
    Core.sequenceItem.key, ⟨[.literal 1], [.bool]⟩⟩

/-- Such a kind under the name of the operation that draws a sample. -/
def sampleKind : KindDecl := { flag with key := key% "sample" }

/-- The hash that draws the coins of the line, which the unit of the transport declares. -/
def hashes : List OperationDecl := (QuodLibrary.Transport.vocabulary 1 1).operations

/-- What hashes a string of bytes. -/
def hashing (string : List UInt8) : List Statement :=
  hashes.flatMap fun hash =>
    [.compute .bytes (.bytes ⟨string.toArray⟩), .op hash.reply hash.key ⟨[], []⟩ [0]]

/-- What a program of the deployment is not to ask: the operations of an interaction, a query of a
kind, of which the deployment has none, and an operation that nobody declares, two of these under
names that are like that of the draw of a sample. -/
def unanswered : List (String × OperationKey) :=
  [("send", Core.send.key), ("receive", Core.receive.key), ("coin", Core.coin.key),
    ("get-coin", Core.getCoin.key), ("send-to", Core.sendTo.key),
    ("receive-from", Core.receiveFrom.key), ("send-kind", .ofKind flag.key .send),
    ("receive-kind", .ofKind flag.key .receive), ("query-kind", .ofKind flag.key .query),
    ("query-sample", .ofKind sampleKind.key .query), ("unknown", .declared key% "unknown"),
    ("samples", .declared key% "samples")]

/-- The interfaces that are tried: nothing, each operation alone, an operation of an interaction at
each place beside others, and parameters. What fills a parameter that the interface does not have is
not asked (`one-of-two`, `not-its-own`), and nothing fills one that the program does not have
(`filled-by-none`). A program is to hear what is sent. What fills such a parameter and is no send
(`hears-a-receive`) is refused by the check, and is not among what the program may ask, as the
reading of an interface has it (`Quod.Datum.Core.hearing`). -/
def interfaces : List Asking :=
  let sample := Core.sample.key
  let hash := hashes.map (·.key)
  let coin := Core.coin.key
  [{ name := "nothing" }, { name := "sample", keys := [sample] }, { name := "hash", keys := hash },
    { name := "both", keys := sample :: hash },
    { name := "purpose", keys := hash, first := hashing QuodSchemes.RepeatedRound.purpose }] ++
  unanswered.map (fun (name, key) => { name, keys := [key] }) ++
  [{ name := "coin-first", keys := coin :: sample :: hash },
    { name := "coin-last", keys := sample :: hash ++ [coin] },
    { name := "filled-by-sample", parameters := [.direct 0], bounds := [.any],
      bound := [[sample]] },
    { name := "filled-by-coin", parameters := [.direct 0], bounds := [.any], bound := [[coin]] },
    { name := "filled-by-more", keys := hash, parameters := [.direct 0], bounds := [.any],
      bound := [sample :: hash ++ [coin]] },
    { name := "second-filled", parameters := [.direct 0, .direct 1], bounds := [.any, .any],
      bound := [[sample], [coin]] },
    { name := "one-of-two", parameters := [.direct 0], bounds := [.any, .any],
      bound := [[sample], [coin]] },
    { name := "other-of-two", parameters := [.direct 1], bounds := [.any, .any],
      bound := [[sample], [coin]] },
    { name := "not-its-own", bounds := [.any], bound := [[coin]] },
    { name := "hears-a-send", parameters := [.hear 0], bounds := [.sent],
      bound := [[Core.send.key]] },
    { name := "hears-a-kind", parameters := [.hear 0], bounds := [.sent],
      bound := [[.ofKind flag.key .send]] },
    { name := "hears-a-receive", parameters := [.hear 0], bounds := [.sent],
      bound := [[Core.receive.key]] },
    { name := "hears-nothing", parameters := [.hear 0], bounds := [.sent], bound := [[]] },
    { name := "filled-by-none", parameters := [.direct 1], bounds := [.any], bound := [[coin]] }]

/-- The kinds that the units of the deployment of the opened entry declare. -/
def entries : List KindDecl := QuodSchemes.OpenedEntry.vocabulary.kinds

/-- The interfaces that are tried at the deployment of the opened entry: each operation of its
kind. -/
def ofEntries : List Asking :=
  entries.flatMap fun kind =>
    [("send", .send), ("receive", .receive), ("query", .query)].map fun (name, operation) =>
      { name := s!"{name}-entries", keys := [.ofKind kind.key operation] }

/-- The program of an interface that takes a tag, a claim and a value beside them, and gives the
value of an expression. It declares the hash and the kinds that its interface names. -/
def Asking.program (asking : Asking) (beside result : Ty) (value : Expression) : Resolved :=
  let named := asking.keys ++ asking.bound.flatten
  .mk {
    vocabulary := {
      types := [], functions := []
      operations := hashes.filter fun one => named.contains one.key
      kinds := (flag :: sampleKind :: entries).filter fun kind => named.any fun
        | .ofKind key _ => key == kind.key
        | .declared _ => false }
    families := []
    interfaces := asking.bounds
    slots := []
    packages := []
    signature := ⟨0, [.bytes, .bool, beside], result, ⟨asking.keys, asking.parameters⟩⟩
    body := .mk (asking.first ++ [.compute result value]) 0 } 0 [] asking.bound [] []

/-- The programs of an interface: a verifier that accepts and a prover that gives no byte. -/
def Asking.programs (asking : Asking) : List (String × Resolved) :=
  [(s!"verifier.{asking.name}", asking.program .bytes Core.unit (.tuple [])),
    (s!"prover.{asking.name}", asking.program .bool .bytes (.bytes ByteArray.empty))]

/-- The lines of the programs of some interfaces at a deployment of a catalogue, by the name of its
record. An error where it has no model. -/
def linesAt (deployment : String) (catalogue : Catalogue) (choices : DeploymentChoices)
    (capacity : Nat) (askings : List Asking) : Except String (List String) := do
  let some ⟨v, a⟩ := catalogue.assembly choices capacity
    | throw s!"{deployment}: the deployment has no model"
  return (askings.flatMap Asking.programs).flatMap fun (name, code) =>
    [s!"program {name}", s!"deployment {deployment}",
      s!"bytes {Bytes.hex ⟨(ReaderCases.stored code).toArray⟩}",
      s!"checked {code.checked v false}",
      s!"covered {Execution.covers v a.model.serviceKeys code}", s!"alone {code.alone}",
      s!"carried {catalogue.carries choices capacity code}"]

/-- The lines of the programs. -/
def lines : Except String (List String) := do
  let rounds ← linesAt "whole" QuodLibrary.catalogue QuodSchemes.RepeatedRound.Rounds.choices 1
    interfaces
  let entry ← linesAt "tree" QuodSchemesTests.OpenedEntry.Catalogue.catalogue
    QuodSchemes.OpenedEntry.choices 3 ofEntries
  return rounds ++ entry

/-- Write the file to a folder. -/
def write (folder : System.FilePath) : IO Unit := do
  ReaderCases.writeLines (folder / "interfaces.txt") (← IO.ofExcept lines)

end

end QuodSchemesTests.Support.InterfaceCases
