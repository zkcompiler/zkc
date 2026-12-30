module

public import Demonstrandum.Source.Law.Owes.Nothing
public import Demonstrandum.Source.Law.Sound.Before
public import Demonstrandum.Source.Unsized.Callees
public import Demonstrandum.Source.Unsized.Larger
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemesTests.Support.RandomMultiple.Datum

/-!
# The rules at the nodes of the protocols of the text `random_multiple`

`just data` writes this module from `random_multiple.quod`, the text beside it, and nothing here is
written by hand.

Each protocol is here as one that is called. Of one that calls others are the rules at its nodes,
with what they leave to an author.
-/

namespace QuodSchemesTests.Support.RandomMultipleRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.RandomMultiple
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} (answers : QueryImpl (Asks I) Id)

/-! ## `Multiple` -/

def Multiple.exported : Exported v :=
    ⟨Multiple.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Multiple.plain : Demonstrandum.Source.Round.isPlain Multiple.linked = true :=
    by decide +kernel

theorem Multiple.heard : opensHeard
    (Demonstrandum.Source.Round.publicView Multiple.linked).body.steps = true := by decide +kernel

/-- What a caller takes of `Multiple`. -/
theorem Multiple.called (sizes : List Nat) (long : sizes.length = 0) (claim : Val I.carrier × Unit)
    :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Multiple.exported sizes claim
        :=
  .of_callableAt (Round.callableAt_of_plain Multiple.exported long Multiple.plain (decode I.carrier)
      _ claim)

/-- `Multiple` starts at no coin. -/
theorem Multiple.hears (sizes : List Nat) (long : sizes.length = 0) (claim : Val I.carrier × Unit) :
    ((Multiple.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Multiple.exported) Multiple.plain Multiple.heard long claim

/-! ## `Multiples` -/

def Multiples.exported : Exported v :=
    ⟨Multiples.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Multiples.nodes : List LayoutNode := Multiples.linked.source.nodes

def Multiples.calls : List (Exported v × List Nat) := [(Multiple.exported, [])]

abbrev Multiples.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Multiples.calls

abbrev Multiples.site (n : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Multiples.linked [n]

/-- What `Multiples` takes of what it calls. -/
theorem Multiples.callees : Callees (decode I.carrier) answers Multiples.calls := .cons
    (Multiple.called answers) .nil

theorem Multiples.accepted : acceptsLinked (Multiples.calls (v := v)) Multiples.linked = true :=
    (acceptsLinked_congr (one := Multiples.calls (v := v))
    (other := Multiples.calls (v := Arithmetic.vocabulary)) rfl Multiples.linked).trans
    (by decide +kernel)

/-- What a caller takes of `Multiples`. -/
theorem Multiples.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit)
    :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Multiples.exported sizes claim
        :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Multiples.exported) long rfl
      (.cons ⟨rfl, rfl⟩ .nil) (Multiples.callees answers) Multiples.accepted claim

/-- The root link of `Multiples`: its interaction is inside the whole of its nodes. -/
theorem Multiples.inside (n : Nat) :
    (Multiples.exported.interaction I (decode I.carrier) answers [n]).Inside
        (Whole.plain (meaningAll (Multiples.site answers n) (Multiples.children answers)
        Multiples.nodes []) 2 0) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Multiples.exported) (given := [n])
      rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (Multiples.callees answers) Multiples.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Multiples` from the rules at its nodes**: what is left to the author are the evidence of what
is called and the steps from one relation to the one before it. -/
theorem Multiples.nodes_sound (n : Nat) {author : Given I Unit} {largest : ENNReal}
    {after : Scope I Unit → Prop}
    (multiple : ∀ (i : Nat), i < n → ∀ scope : Scope I Unit, Export
        (Multiple.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        []) (fun claim (_ : Unit) => author.valid [0, 0] [i, n - i - 1] scope claim)
        (fun output (_ : Unit) => author.holds [0, 0] [i, n - i - 1] scope output))
    (multiple_le : ∀ (i : Nat) (below : i < n), ∀ (scope : Scope I Unit) claim steps,
        (multiple i below scope).error claim steps ≤ largest)
    (multiple_gives : ∀ (outer : Scope I Unit) (i : Nat), i < n → ∀ (scope : Scope I Unit)
        (claim : Val I.carrier) (packet : Val I.carrier × Unit), scope.1[0]? = some claim →
        author.kept [0] [] outer (i + 1)
        ((valuesAt (calledScope [false, true] scope packet).1 [2]).getD [],
        (calledScope [false, true] scope packet).2) → author.holds [0, 0] [i, n - i - 1] scope
        (outputOf packet.1, packet.2))
    (loop_step : ∀ (scope : Scope I Unit) (i : Nat) (state : Scope I Unit), i < n → beforeAll
        (Multiples.site answers n) author [0] 0 (bodyAt Multiples.nodes 0) [i, n - i - 1]
        (fun held => author.kept [0] [] scope (i + 1) ((valuesAt held.1 [2]).getD [], held.2))
        (state.1.reverse ++ scope.1, state.2) → author.kept [0] [] scope i state)
    (loop_gives : ∀ (scope last : Scope I Unit) (fields : List (Val I.carrier)), beforeAll
        (Multiples.site answers n) author [] 1 (Multiples.nodes.drop 1) [] (fun held => after held)
        (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) → author.kept [0] [] scope n
        last)
    :
    NodesSound (Multiples.site answers n) (Multiples.children answers) author largest [] 0
        Multiples.nodes [] after :=
  .cons (.loop rfl (sized_tidy rfl)
      (fun outer i below => .cons (.invoke rfl (sizes := []) (sizes_tidy rfl) rfl (multiple i below)
      (multiple_le i below) (fun claim => (Multiple.called answers _ rfl claim).selects)
      (Multiple.hears answers _ rfl) (multiple_gives outer i below)) (.nil)) loop_step loop_gives)
      (.cons (.tell rfl) (.cons (.shared rfl) (.nil)))

/-- `Multiples` starts at no coin. -/
theorem Multiples.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit)
    :
    ((Multiples.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [n], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers Multiples.exported [n]
      (Multiples.inside answers n) claim.1).trans
    ((Multiples.nodes_sound answers n
        (author := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (largest := 0)
        (after := fun _ => True) (fun _ _ _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial)).2 _)

end

end

end QuodSchemesTests.Support.RandomMultipleRules
