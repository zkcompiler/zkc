module

public import Quod.Description.Least
public import QuodTests.Description.Role
import Quod.Datum.Equality
import Quod.Description.Check.Least
import QuodTests.Datum.Instance
import QuodTests.Datum.Least
import QuodTests.Description.Check
import QuodTests.Description.Folding
import QuodTests.Description.Over
import QuodTests.Description.Sumcheck
import QuodTests.Support.DescriptionEquality
import QuodTests.Support.KernelRfl

/-!
# The least vocabulary of a description

The three-move protocol, whose header declares a function that only its check calls, and a
protocol that calls it. With the least vocabularies both pass the check, and each gives, at every
request, the program that it gives with the whole vocabulary but for the headers. That the check
passes with the least vocabulary where it passes with the whole one is computed for each of a list
of descriptions; that typing does is a law.
-/

namespace QuodTests.Description.Least

open Quod.Datum
open QuodTests.Datum (Instance.test)
open QuodTests.Datum.Least (keys oneLess)
open QuodTests.Description.Thread (vocabulary field group schnorr check transcript unit)
open QuodTests.Description.Role (plain)

/-! ## A description -/

/-- One call of the three-move protocol by the same two roles. -/
def calling : Description := { schnorr with
  slots := []
  protocols := [schnorr.signature]
  signature := { schnorr.signature with transcript := .tuple [transcript] }
  body := .mk [.invoke 0 [] [0, 1] 2 [1, 0] unit [unit, unit] transcript] [2, 1, 0] }

/-- The product of two elements of the group is computed by the check alone. -/
example : keys schnorr.least.vocabulary =
    ([key% "field", key% "group"],
      [key% "field.add", key% "field.mul", key% "group.exp", key% "group.generator"], [], []) := by
  kernel_rfl

example : passed schnorr.least.check = true := by decide +kernel

/-- It types so by the law. -/
example : schnorr.least.typed = .ok () := Description.least_typed (by decide +kernel)

/-- Without any one declaration of the least vocabulary the check refuses the description. -/
example : ((oneLess schnorr.least.vocabulary).any fun vocabulary =>
    passed ({ schnorr with vocabulary } : Description).check) = false := by decide +kernel

/-- The same by the law, of a function that the prover alone calls. -/
example : ({ schnorr with
    vocabulary := schnorr.least.vocabulary.without (.function key% "field.add") } :
      Description).typed ≠ .ok () :=
  Description.least_erased (by decide +kernel)
    (kept := (.function key% "field.add", Ty.mentionsAll [field, field, field]))
    (by decide +kernel)

/-- **With which vocabularies the description types, by the law.** Over a vocabulary of two
declarations more than it mentions it types, and so it does with one of the two, which holds the
least vocabulary. -/
def wide : Description :=
  { schnorr with vocabulary := { vocabulary with kinds := [Thread.codeword] } }

theorem wide_types : wide.typed = .ok () := by decide +kernel

theorem narrower_types : ({ wide with vocabulary } : Description).typed = .ok () :=
  (Description.typed_iff wide_types (by decide +kernel)).mpr
    ⟨by decide +kernel, by decide +kernel⟩

example : vocabulary.holds wide.least.vocabulary = true ∧ vocabulary ≠ wide.least.vocabulary :=
  ⟨Description.least_held wide_types (by decide +kernel) narrower_types, by decide +kernel⟩

/-- **The least vocabulary has no smaller one**, by the law: with it the description is its own
least form, and with more it is not. -/
example : wide.least.least = wide.least ∧ wide.least ≠ wide :=
  ⟨Description.least_least _,
    fun same => absurd (congrArg (·.vocabulary) same) (by decide +kernel)⟩

/-- With a vocabulary that leaves out what the description mentions it does not. That one does not
hold the least. -/
def lacking : Vocabulary := vocabulary.without (.function key% "group.exp")

example : lacking.holds wide.least.vocabulary = false := by decide +kernel
example : ({ wide with vocabulary := lacking } : Description).typed ≠ .ok () := fun types =>
  absurd ((Description.typed_iff wide_types (by decide +kernel)).mp types).2 (by decide +kernel)

/-- Descriptions that pass the check, with branches, loops, oracle messages, performed operations
and calls among them. -/
def described : List Description :=
  [schnorr, calling, Thread.rounds, Thread.outer, Thread.watched, Thread.alone,
    Thread.delivery false, Thread.gathering false, Calls.child, Calls.parent, Calls.sendBit,
    Check.dealt true, Instance.test, Folding.folding, Folding.verifierSends, Over.reviewed,
    Role.responding, Sumcheck.direct, Sumcheck.sumcheck .queries, Sumcheck.sumcheck .localOnly,
    Sumcheck.terminal false, Sumcheck.terminal true]

/-- **Each passes the check with its least vocabulary too.** -/
example : (described.map fun description =>
      (passed description.check, passed description.least.check)) =
    List.replicate described.length (true, true) := by decide +kernel

/-- Of the twenty-two, fourteen declare more than they mention. -/
example : (described.length, (described.filter fun description =>
      description.least.vocabulary ≠ description.vocabulary).length) = (22, 14) := by
  decide +kernel

/-- What each step mentions is kept: a message of a type that nothing else writes, a coin, an
oracle message, a branch and its arms, and what the rounds of a loop carry. -/
def everyStep : List Step := [
  .send 0 (.primitive key% "said") 0, .sendTo 0 1 (.primitive key% "told") 0,
  .coin 1 (.primitive key% "drawn"), .sendOracle 0 key% "word" ⟨[], [.primitive key% "item"]⟩ 0,
  .perform 0 (.primitive key% "reply") key% "asked" ⟨[], [.primitive key% "static"]⟩ [],
  .branch .everyone .boolean 0 [⟨.everyone, .primitive key% "yielded"⟩]
    [.mk [.shared (.compute .bool (.function key% "inside" ⟨[], []⟩ []))] [0]],
  .loop (.literal 2) [⟨.everyone, .primitive key% "carried", 0⟩] []
    (.mk [.own 0 (.call (.primitive key% "called") 0 [] [])] [0]),
  .invoke 0 [] [0] 0 [0] (.primitive key% "output") [.primitive key% "result"]
    (.primitive key% "transcript"),
  .tell 0 [] []]

example : Step.mentionsAll everyStep =
    [.type key% "said", .type key% "told", .type key% "drawn", .kind key% "word",
      .type key% "item", .operation (.declared key% "asked"), .type key% "reply",
      .type key% "static", .type key% "yielded", .function key% "inside", .type key% "carried",
      .type key% "called", .type key% "output", .type key% "transcript", .type key% "result"] := by
  decide +kernel

/-! ## A linked description and its programs -/

def linked : ResolvedDescription :=
  .mk calling 0 [] [] [] [] [(.mk schnorr 0 [] [] [plain check] [] [], [])]

example : linked.checked vocabulary = true ∧ linked.least.checked vocabulary = true := by
  decide +kernel

/-- The caller mentions the two types and computes nothing. -/
example : keys linked.least.source.vocabulary = ([key% "field", key% "group"], [], [], []) := by
  kernel_rfl

/-- The least vocabulary stands at every item of the tree. -/
example : linked.least = .mk calling.least 0 [] [] [] []
    [(.mk schnorr.least 0 [] [] [plain check.least] [] [], [])] := rfl

/-- The tree and its least differ in the headers alone and are both checked in one vocabulary, so
they have one least. -/
example : linked.least.source.vocabulary ≠ linked.source.vocabulary ∧
    linked.least.least = linked.least :=
  ⟨by decide +kernel, ResolvedDescription.least_eq (whole := vocabulary) _ _ rfl
    (by decide +kernel) (by decide +kernel)⟩

/-- Every role, the two together, an observer and the decision. -/
def requests : List Request := [.live [0], .live [1], .live [0, 1], .live [], .decide]

/-- The programs of the two descriptions at a request, where both have one. -/
def programs (request : Request) : Option (Resolved × Resolved) :=
  return (← linked.program? vocabulary request, ← linked.least.program? vocabulary request)

/-- **At every request both descriptions have a program, and the two are the same but for the
headers.** -/
example : (requests.map fun request => (programs request).map fun (code, least) =>
      (decide (code = least), decide (code.bare = least.bare))) =
    List.replicate 5 (some (false, true)) := by decide +kernel

/-- The same, by the law. -/
example (request : Request) (code least : Resolved)
    (found : linked.emit request = .ok code) (narrowed : linked.least.emit request = .ok least) :
    code.bare = least.bare :=
  linked.bare_emit _ _ _ request code least found narrowed

/-- A program of the least description holds what the description mentions, and may mention less:
the verifier computes nothing with the field. -/
example : ((linked.least.program? vocabulary (.live [1])).map fun code =>
      (keys code.source.vocabulary, code.least.checked vocabulary)) =
    some (([key% "field", key% "group"], [], [], []), true) := by decide +kernel

/-- Another protocol gives other programs, headers or not: here the caller computes its output
claim and does not give that of the call. -/
def restated : ResolvedDescription :=
  .mk { calling with body := .mk [.invoke 0 [] [0, 1] 2 [1, 0] unit [unit, unit] transcript,
      .shared (.compute unit (.tuple []))] [0, 2, 1] } 0 [] [] [] []
    [(.mk schnorr 0 [] [] [plain check] [] [], [])]

example : ((linked.program? vocabulary .decide).bind fun code =>
      (restated.program? vocabulary .decide).map fun other =>
        decide (code.bare = other.bare)) = some false := by decide +kernel

end QuodTests.Description.Least
