module

public import QuodLibraryTests.Transport.Opening.Run
public import QuodLibraryTests.Commitment.Datum
public import QuodLibrary.Transport.Opening.Sender
public import Demonstrandum.Bridge.Opening.Services

/-! Controls of the commitments, the packages that hold kinds and the table of services. Each
control is a statement that fails to build if the property it checks is lost.

The prover's side holds of a prover: at the stage of `Run` one label is served (`only_served`),
there is a prover over the payloads that are committed (`someProver`) and none over all the
payloads of the kind (`no_prover`), and the payload in the clear meets what a commitment owes on
the prover's side (`clear_shares`). A signature shows what its package holds. A use whose kind is
not the kind declared at its key is refused: its code does not serve the kind in the vocabulary,
which every law of the packages and of the wrappers takes as a premise. Under packages that
hold a kind (`outer`, `inner`), a handle of the kind made by another package is refused
(`foreign`), the package's own handle passes (`own`), and a handle in
scope, a handle as the result and a family that may be bound to a handle's type are refused
(`crossing`). A table of services has any number of hashes, none included, and each query is
counted under its own class (`two`). -/

@[expose] public section

namespace QuodLibraryTests.Transport.Opening.Refused

open Quod.Datum Demonstrandum Demonstrandum.Opening OracleSpec OracleComp QuodLibrary
  QuodLibrary.Commitment QuodLibrary.Transport
open QuodLibraryTests.Commitment.Datum (exampleUses lineVocabulary)
open QuodLibraryTests.VectorStage (vectorOf vectorUse jointAt hearerAt decisionAt speakerAt library
  runFixed vectorHandle vectorAt transcriptAt)


/-- The interpretation of the library of the stage. -/
abbrev J := library.interpretation

/-! ## The prover's side holds for something -/

/-- The one label that the stage of `Run` serves. -/
def served : OracleLabel := ⟨key% "vector", [], []⟩

/-- Labels of the kind's key with a natural or a type too many: the kind gives them a payload. -/
def strays : List OracleLabel := [⟨key% "vector", [0], []⟩, ⟨key% "vector", [], [.nat]⟩]

-- No use serves them, so nothing is committed there and no law of the committing side speaks of
-- them.
example : (served :: strays).map (groundsOf Run.uses).serves = [true, false, false] := by
  decide +kernel

/-- Where the uses are one use, of the kind of the key `vector` with no natural, a label that they
serve is `served`. -/
theorem only_served {label : OracleLabel} (uses : List Use)
    (one : uses.map (fun use => (use.kind.key, use.kind.statics.naturals)) = [(key% "vector", 0)])
    (serves : (groundsOf uses).serves label = true) : label = served := by
  obtain ⟨kind, naturals, types⟩ := label
  obtain ⟨use, rfl, same⟩ := List.map_eq_singleton_iff.mp one
  rw [Prod.mk.injEq] at same
  simp only [groundsOf, useAt?, List.find?_isSome, List.mem_singleton, exists_eq_left,
    Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq, same.1, same.2,
    List.length_eq_zero_iff] at serves
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := serves
  rfl

/-- The digest of one byte zero, as a value of code. -/
def zeroDigest : Val J.carrier :=
  .primitive (HashTree.names vectorUse).type (show Digest 1 from fun _ => 0)

/-- **There is a prover of the interface at the stage's own types**, whose commit is total. Over
all the payloads of the kind, in place of those that are committed, there is none (`no_prover`),
and then every law that quantifies over a prover is empty. -/
def someProver : Opening.Prover []ₒ (ComOf J (groundsOf Run.uses)) (SentOf J (groundsOf Run.uses))
    (QueryPosition J) (EvidenceOf J (groundsOf Run.uses)) where
  Kept _ := Unit
  commit label payload := pure (by
    obtain rfl := only_served Run.uses (by decide +kernel) payload.property
    exact (decode J.carrier _ zeroDigest).get (by decide +kernel), ())
  present label payload _ _ := pure (by
    obtain rfl := only_served Run.uses (by decide +kernel) payload.property
    exact (decode J.carrier _ (.sequence #[zeroDigest, zeroDigest])).get (by decide +kernel))

/-- **There is no prover over all the payloads of the kind**: at a label of the kind with one
natural, which no use serves, a commitment has the empty type. -/
theorem no_prover {ι : Type} {prim : OracleSpec.{0, 0} ι} (answers : QueryImpl prim Id)
    (prover : Opening.Prover prim (ComOf J (groundsOf Run.uses)) (PayloadOf J) (QueryPosition J)
      (EvidenceOf J (groundsOf Run.uses))) : False := by
  let payload : PayloadOf J ⟨key% "vector", [0], []⟩ :=
    (decode J.carrier _ (.sequence #[.nat 0, .nat 0, .nat 0])).get (by decide +kernel)
  have com := (simulateQ answers (prover.commit _ payload)).run.1
  have none : (groundsOf Run.uses).com ⟨key% "vector", [0], []⟩ = .variant [] := by decide +kernel
  unfold ComOf at com
  rw [none] at com
  exact nomatch com

/-- The two programs of the payload in the clear, at the stage. -/
def clearPrograms : Programs J (groundsOf Run.clear) (keptOf Run.clear Run.clearRuns) where
  commit label payload := pure (by
    obtain rfl := only_served Run.clear (by decide +kernel) payload.property
    exact (payload.val, ()))
  present label payload _ _ := pure (by
    obtain rfl := only_served Run.clear (by decide +kernel) payload.property
    exact ())

/-- **What a commitment owes on the prover's side is met by one**: the payload in the clear. -/
theorem clear_shares : ∀ entry ∈ withSetups J (uses := Run.clear) ((), ()),
    CommitShare J (groundsOf Run.clear) clearPrograms ⟨entry.1, Run.clearRuns entry.1⟩
      entry.2 := by
  intro entry member
  obtain rfl := List.mem_singleton.mp member
  constructor
  · intro label payload _
    obtain rfl := only_served Run.clear (by decide +kernel) payload.property
    rfl
  · intro label payload kept index _
    obtain rfl := only_served Run.clear (by decide +kernel) payload.property
    rfl

/-! ## A signature shows what its package holds -/

-- A signature shows what its package holds, for the rule sees no more than the signature.
example : (checkingPackage lineVocabulary (checkedUses exampleUses)).signature.holds =
    exampleUses.map (·.kind.key) := by decide +kernel

/-! ## A use's kind is the kind declared at its key -/

/-- A use of a kind that the vocabulary declares with one natural more. -/
def undeclaredUse : Use := ⟨vectorOf 3, Clear.code [] [] (vectorOf 3)⟩

/-- What a prover runs of it. -/
def undeclaredRuns (_ : Use) : CommittingCode := Clear.committing [] [] (vectorOf 3)

/-- A vocabulary that declares the kind of `undeclaredUse` with one natural. -/
def declaring : Vocabulary := ⟨[], [], [], [{ vectorOf 3 with statics := ⟨1, []⟩ }]⟩

-- The package checks. The use is refused: its code does not serve its kind in the vocabulary, the
-- premise of the laws, and the kind declared at its key is another.
example : (checkingPackage declaring [undeclaredUse]).check = .ok () := by decide +kernel
example : undeclaredUse.code.serves declaring undeclaredUse.kind = false := by decide +kernel
example : ¬ ∀ use ∈ [undeclaredUse], declaring.kind? use.kind.key = some use.kind := by
  decide +kernel

-- Control: the vocabulary of the stage does not hold that vocabulary, and neither package of the
-- use is checked under it.
example : (jointAt 3).holds declaring = false := by decide +kernel
example : (checkingInHand declaring [undeclaredUse]).checked (jointAt 3) false = false := by
  decide +kernel
example : (committingInHand declaring (committingUses undeclaredRuns [undeclaredUse])).checked
    (jointAt 3) false = false := by decide +kernel

-- Each of the two laws of the packages takes the premise that the code of a use serves its kind,
-- under this name.
example {v : Vocabulary} (I : Interpretation v) (vocabulary : Vocabulary) (uses : List Use)
    (serves : ∀ use ∈ uses, use.code.serves vocabulary use.kind = true) : True := by
  have := checkingPackage_simulates I (uses := uses) (serves := serves)
  have := committingPackage_simulates I (uses := uses) (serves := serves)
  trivial

/-! ## No handle of a held kind comes from elsewhere -/

/-- A package that holds a vector for each handle and gives what is asked of it. -/
def keeping (operations : List (OperationKey × Body)) : Package where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := []
  packages := []
  naturals := 0
  parameters := []
  state := Core.unit
  uses := ⟨[], []⟩
  operations
  holds := [(key% "vector", vectorAt 3)]

/-- The `query` of the kind: the entry of the vector held at the position asked. -/
def queryOf : OperationKey × Body := (.ofKind (key% "vector") .query, .mk [
  .compute .nat (.function Core.sequenceItem.key ⟨[.literal 3], [.nat]⟩ [1, 0]),
  .compute (.tuple [Core.unit, .nat]) (.tuple [3, 0])] 0)

/-- Hears the vector 7, 7, 7. -/
def outer : Package := keeping [(.ofKind (key% "vector") .receive, .mk [
  .compute .nat (.natural (.literal 7)),
  .compute (vectorAt 3) (.sequence [0, 0, 0]),
  .compute (.tuple [Core.unit, vectorAt 3]) (.tuple [2, 0])] 0), queryOf]

/-- Keeps the vector that is sent. -/
def inner : Package := keeping [(.ofKind (key% "vector") .send, .mk [
  .compute (.tuple [Core.unit, vectorAt 3]) (.tuple [1, 0])] 0), queryOf]

example : [outer, inner].map (fun package => passed package.check) = [true, true] := by
  decide +kernel

/-- Under both packages: some statements, whose last value is a natural. -/
def nesting (statements : List Statement) : Def where
  vocabulary := jointAt 3
  families := []
  interfaces := []
  slots := []
  packages := [outer.signature, inner.signature]
  signature := ⟨0, [vectorAt 3, .bounded (.literal 3), Core.unit], .nat, ⟨[], []⟩⟩
  body := .mk [
    .run (.tuple [.nat, Core.unit]) (.mk [
      .run (.tuple [.nat, Core.unit]) (.mk statements 0) 1 [] [] 0,
      .compute .nat (.project 0 0)] 0) 0 [] [] 0,
    .compute .nat (.project 0 0)] 0

/-- A handle received of the outer package, one sent under the inner, and the first asked. -/
def foreign : Def := nesting [
  .op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
  .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [3],
  .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [1, 3]]

/-- The inner package's own handle asked. -/
def own : Def := nesting [
  .op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [2],
  .op .nat (.ofKind (key% "vector") .query) ⟨[], []⟩ [0, 2]]

/-- The value of code run under `outer` and `inner` at the vector 1, 2, 3 and the position 0,
where it is a natural. -/
def answerOf (code : Def) : Option Nat :=
  match runFixed J 0 (eval J ⟨[], [], [evalPackage J ⟨[], [], []⟩ outer,
      evalPackage J ⟨[], [], []⟩ inner]⟩ code []
      [.sequence #[.nat 1, .nat 2, .nat 3], .nat 0, .tuple []]) with
  | .ok (.nat reply) => some reply
  | _ => none

/-- The same code, read as under packages that hold nothing. -/
def unheld (code : Def) : Def :=
  { code with packages := code.packages.map fun signature => { signature with holds := [] } }

-- Read as under packages that hold nothing both pass, and unrefused the first is answered with
-- the entry of the other vector.
example : [foreign, own].map (fun code => passed (unheld code).check) = [true, true] := by
  decide +kernel
example : [foreign, own].map answerOf = [some 1, some 1] := by decide +kernel
-- With the kinds held the first is refused, at the outer package's maker of a handle of the kind
-- under the inner package, and the second passes.
example : foreign.check = .error (.role "operation") := by decide +kernel
example : (nesting [.op vectorHandle (.ofKind (key% "vector") .receive) ⟨[], []⟩ [],
    .compute .nat (.natural (.literal 0))]).check = .error (.role "operation") := by decide +kernel
example : own.check = .ok () := by decide +kernel

/-- Under the inner package: the given types in scope and the given result. -/
def crossing (context : List Ty) (families : List FamilySignature) (result : Ty) (body : Body) :
    Def where
  vocabulary := jointAt 3
  families
  interfaces := []
  slots := []
  packages := [inner.signature]
  signature := ⟨0, context ++ [Core.unit], .tuple [result, Core.unit], ⟨[], []⟩⟩
  body := .mk [.run (.tuple [result, Core.unit]) body 0 [] [] 0] 0

/-- The body that gives the natural 0. -/
def zero : Body := .mk [.compute .nat (.natural (.literal 0))] 0

/-- The body that sends the vector in scope and gives the handle as its result. -/
def sending : Body := .mk [.op vectorHandle (.ofKind (key% "vector") .send) ⟨[], []⟩ [1]] 0

-- What is in scope of a body under a package that holds the kind, and what the body gives: a
-- handle in scope, a handle as the result and a family that may be bound to a handle's type are
-- refused; a family of data passes. Read as under a package that holds nothing the first two
-- pass.
example : [crossing [transcriptAt 3] [] .nat zero, crossing [vectorAt 3] [] vectorHandle sending,
    crossing [.parameter 0 []] [⟨0, .any⟩] .nat zero,
    crossing [.parameter 0 []] [⟨0, .data⟩] .nat zero].map (·.check) =
    [.error (.role "holds"), .error (.role "holds"), .error (.role "holds"), .ok ()] := by
  decide +kernel
example : [crossing [transcriptAt 3] [] .nat zero,
    crossing [vectorAt 3] [] vectorHandle sending].map
    (fun code => passed (unheld code).check) = [true, true] := by decide +kernel

-- What is allowed under a package that holds the kind: no maker that it does not provide, and of
-- the parameters those of queries alone (a parameter of the speaker's own operations is not
-- kept).
example : (({ nesting [] with interfaces := [.localOnly, .queries] } : Def).place false).under
    inner.signature
    ⟨[Core.coin.key, .ofKind (key% "vector") .receive], [.direct 0, .direct 1, .hear 0]⟩ =
      ⟨[Core.coin.key, .ofKind (key% "vector") .send, .ofKind (key% "vector") .query],
        [.direct 1]⟩ := by decide +kernel

/-! ## Any number of hashes, none included -/

section Services

variable {v : Vocabulary} {X Seed : Type} [DecidableEq X] [SampleableType Seed]

-- With no hash the primitive asks nothing, has no class, and the assembly is that of the line
-- alone.
example (a : ServiceTable v X Seed) (none : a.hashes = []) :
    a.assembly = ⟨a.library, a.sampling, [a.lineService]⟩ ∧ HashService.classes a.hashes = [] ∧
      IsEmpty (HashService.Asked a.hashes) := by
  refine ⟨by rw [ServiceTable.assembly, none]; rfl, by rw [none]; rfl, ?_⟩
  rw [none]
  exact inferInstanceAs (IsEmpty PEmpty)

/-- Two hashes of different inputs and digests. -/
def two (I : Interpretation v) (first second : Key) : List (HashService I) :=
  [⟨Nat, Bool, first, first, first, [], ⟨fun op => absurd op.property Bool.false_ne_true⟩⟩,
    ⟨Bool, Fin 4, second, second, second, [], ⟨fun op => absurd op.property Bool.false_ne_true⟩⟩]

-- Each query has its own type of answer and is counted under its own class and no other.
example (I : Interpretation v) :
    (HashService.spec (two I key% "a" key% "b")).Range (.inl 0) = Bool ∧
    (HashService.spec (two I key% "a" key% "b")).Range (.inr (.inl true)) = Fin 4 :=
  ⟨rfl, rfl⟩
example (I : Interpretation v) : (HashService.classes (two I key% "a" key% "b")).map (fun entry =>
      (entry.1, entry.2 (.inl 0), entry.2 (.inr (.inl true)))) =
    [(key% "a", true, false), (key% "b", false, true)] := rfl
example (a : ServiceTable v X Seed) (budget : Budget) :
    let table := { a with hashes := two _ key% "a" key% "b" }
    [cells, key% "a", key% "b", key% "c"].map (table.counts budget) =
      [budget a.lineCharge, budget key% "a", budget key% "b", 0] := rfl

end Services


end QuodLibraryTests.Transport.Opening.Refused

end
