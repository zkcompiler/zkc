module

public import Demonstrandum.Source.Law.Owes.Nothing
public import Demonstrandum.Source.Law.Sound.Before
public import Demonstrandum.Source.Unsized.Callees
public import Demonstrandum.Source.Unsized.Larger
public import QuodLibrary.PrimeGroup.Unsized
public import QuodSchemesTests.Support.TwoRows.Datum

/-!
# The rules at the nodes of the protocols of the text `two_rows`

`just data` writes this module from `two_rows.quod`, the text beside it, and nothing here is written
by hand.

Each protocol is here as one that is called. Of one that calls others are the rules at its nodes,
with what they leave to an author.
-/

namespace QuodSchemesTests.Support.TwoRowsRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemesTests.Support.TwoRows
open QuodLibrary.PrimeGroup hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} (answers : QueryImpl (Asks I) Id)

/-! ## `Folded` -/

def Folded.exported : Exported v := ⟨Folded.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Folded.plain : Demonstrandum.Source.Round.isPlain Folded.linked = true := by decide +kernel

theorem Folded.heard : opensHeard (Demonstrandum.Source.Round.publicView Folded.linked).body.steps =
    true := by decide +kernel

/-- What a caller takes of `Folded`. -/
theorem Folded.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Folded.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Folded.exported long Folded.plain (decode I.carrier) _
      claim)

/-- `Folded` starts at no coin. -/
theorem Folded.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Folded.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Folded.exported) Folded.plain Folded.heard long claim

/-! ## `Sums` -/

def Sums.exported : Exported v := ⟨Sums.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Sums.nodes : List LayoutNode := Sums.linked.source.nodes

def Sums.calls : List (Exported v × List Nat) := [(Folded.exported, [])]

abbrev Sums.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Sums.calls

abbrev Sums.site (n : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Sums.linked [n]

/-- What `Sums` takes of what it calls. -/
theorem Sums.callees : Callees (decode I.carrier) answers Sums.calls := .cons
    (Folded.called answers) .nil

theorem Sums.accepted : acceptsLinked (Sums.calls (v := v)) Sums.linked = true :=
    (acceptsLinked_congr (one := Sums.calls (v := v))
    (other := Sums.calls (v := PrimeGroup.vocabulary)) rfl Sums.linked).trans (by decide +kernel)

/-- What a caller takes of `Sums`. -/
theorem Sums.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Sums.exported sizes claim :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Sums.exported) long rfl
      (.cons ⟨rfl, rfl⟩ .nil) (Sums.callees answers) Sums.accepted claim

/-- The root link of `Sums`: its interaction is inside the whole of its nodes. -/
theorem Sums.inside (n : Nat) :
    (Sums.exported.interaction I (decode I.carrier) answers [n]).Inside
        (Whole.plain (meaningAll (Sums.site answers n) (Sums.children answers) Sums.nodes []) 2 0)
        :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Sums.exported) (given := [n]) rfl
      rfl (.cons ⟨rfl, rfl⟩ .nil) (Sums.callees answers) Sums.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Sums` from the rules at its nodes**: what is left to the author are the evidence of what is
called and the steps from one relation to the one before it. -/
theorem Sums.nodes_sound (n : Nat) {author : Given I Unit} {largest : ENNReal}
    {after : Scope I Unit → Prop}
    (folded : ∀ scope : Scope I Unit, Export
        (Folded.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [n])
        (fun claim (_ : Unit) => author.valid [4] [] scope claim)
        (fun output (_ : Unit) => author.holds [4] [] scope output))
    (folded_le : ∀ (scope : Scope I Unit) claim steps, (folded scope).error claim steps ≤ largest)
    (folded_gives : ∀ (scope : Scope I Unit) (claim : Val I.carrier)
        (packet : Val I.carrier × Unit), scope.1[0]? = some claim → beforeAll (Sums.site answers n)
        author [] 5 (Sums.nodes.drop 5) [] (fun held => after held)
        (calledScope [false, true] scope packet) → author.holds [4] [] scope
        (outputOf packet.1, packet.2))
    :
    NodesSound (Sums.site answers n) (Sums.children answers) author largest [] 0 Sums.nodes [] after
        :=
  .cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.invoke rfl (sizes := [n]) (sizes_tidy rfl) rfl folded folded_le
      (fun claim => (Folded.called answers _ rfl claim).selects) (Folded.hears answers _ rfl)
      folded_gives) (.cons (.tell rfl) (.cons (.shared rfl) (.nil)))))))

/-- `Sums` starts at no coin. -/
theorem Sums.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Sums.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [n], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers Sums.exported [n]
      (Sums.inside answers n) claim.1).trans
    ((Sums.nodes_sound answers n (author :=
        ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (largest := 0)
        (after := fun _ => True) (fun _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => trivial)).2 _)

end

/-! ## `Scalars` -/

def Scalars.exported : Exported v := ⟨Scalars.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Scalars.plain : Demonstrandum.Source.Round.isPlain Scalars.linked = true :=
    by decide +kernel

theorem Scalars.heard : opensHeard (Demonstrandum.Source.Round.publicView Scalars.linked).body.steps
    = true := by decide +kernel

/-- What a caller takes of `Scalars`. -/
theorem Scalars.called (sizes : List Nat) (long : sizes.length = 0) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Scalars.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Scalars.exported long Scalars.plain (decode I.carrier) _
      claim)

/-- `Scalars` starts at no coin. -/
theorem Scalars.hears (sizes : List Nat) (long : sizes.length = 0) (claim : Val I.carrier × Unit) :
    ((Scalars.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Scalars.exported) Scalars.plain Scalars.heard long claim

/-! ## `Moved` -/

def Moved.exported : Exported v := ⟨Moved.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Moved.plain : Demonstrandum.Source.Round.isPlain Moved.linked = true := by decide +kernel

theorem Moved.heard : opensHeard (Demonstrandum.Source.Round.publicView Moved.linked).body.steps =
    true := by decide +kernel

/-- What a caller takes of `Moved`. -/
theorem Moved.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Moved.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Moved.exported long Moved.plain (decode I.carrier) _
      claim)

/-- `Moved` starts at no coin. -/
theorem Moved.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Moved.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Moved.exported) Moved.plain Moved.heard long claim

/-! ## `Repeated` -/

def Repeated.exported : Exported v :=
    ⟨Repeated.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Repeated.nodes : List LayoutNode := Repeated.linked.source.nodes

def Repeated.calls : List (Exported v × List Nat) := [(Scalars.exported, []), (Moved.exported, [])]

abbrev Repeated.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Repeated.calls

abbrev Repeated.site (n rounds' times : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf
    I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Repeated.linked [n, rounds', times]

/-- What `Repeated` takes of what it calls. -/
theorem Repeated.callees : Callees (decode I.carrier) answers Repeated.calls := .cons
    (Scalars.called answers) (.cons (Moved.called answers) .nil)

theorem Repeated.accepted : acceptsLinked (Repeated.calls (v := v)) Repeated.linked = true :=
    (acceptsLinked_congr (one := Repeated.calls (v := v))
    (other := Repeated.calls (v := PrimeGroup.vocabulary)) rfl Repeated.linked).trans
    (by decide +kernel)

/-- What a caller takes of `Repeated`. -/
theorem Repeated.called (sizes : List Nat) (long : sizes.length = 3) (claim : Val I.carrier × Unit)
    :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Repeated.exported sizes claim
        :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Repeated.exported) long rfl
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Repeated.callees answers) Repeated.accepted claim

/-- The root link of `Repeated`: its interaction is inside the whole of its nodes. -/
theorem Repeated.inside (n rounds' times : Nat) :
    (Repeated.exported.interaction I (decode I.carrier) answers [n, rounds', times]).Inside
        (Whole.plain (meaningAll (Repeated.site answers n rounds' times) (Repeated.children answers)
        Repeated.nodes []) 2 1) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Repeated.exported)
      (given := [n, rounds', times]) rfl rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil))
      (Repeated.callees answers) Repeated.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Repeated` from the rules at its nodes**: what is left to the author are the evidence of what
is called and the steps from one relation to the one before it. -/
theorem Repeated.nodes_sound (n rounds' times : Nat) {author : Given I Unit} {largest : ENNReal}
    {after : Scope I Unit → Prop}
    (scalars : ∀ (i : Nat), i < rounds' → ∀ scope : Scope I Unit, Export
        (Scalars.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [])
        (fun claim (_ : Unit) => author.valid [1, 3] [i, rounds' - i - 1] scope claim)
        (fun output (_ : Unit) => author.holds [1, 3] [i, rounds' - i - 1] scope output))
    (scalars_le : ∀ (i : Nat) (below : i < rounds'), ∀ (scope : Scope I Unit) claim steps,
        (scalars i below scope).error claim steps ≤ largest)
    (scalars_gives : ∀ (outer : Scope I Unit) (i : Nat), i < rounds' → ∀ (scope : Scope I Unit)
        (claim : Val I.carrier) (packet : Val I.carrier × Unit), scope.1[0]? = some claim →
        beforeAll (Repeated.site answers n rounds' times) author [3] 2
        ((bodyAt Repeated.nodes 3).drop 2) [i, rounds' - i - 1]
        (fun held => author.kept [3] [] outer (i + 1) ((valuesAt held.1 [2, 1]).getD [], held.2))
        (calledScope [false, true] scope packet) → author.holds [1, 3] [i, rounds' - i - 1] scope
        (outputOf packet.1, packet.2))
    (moved : ∀ (i : Nat), i < rounds' → ∀ (j : Nat), j < times → ∀ scope : Scope I Unit, Export
        (Moved.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [n])
        (fun claim (_ : Unit) => author.valid [1, 2, 3] [j, times - j - 1, i, rounds' - i - 1] scope
        claim) (fun output (_ : Unit) => author.holds [1, 2, 3]
        [j, times - j - 1, i, rounds' - i - 1] scope output))
    (moved_le : ∀ (i : Nat) (below : i < rounds'), ∀ (j : Nat) (below2 : j < times),
        ∀ (scope : Scope I Unit) claim steps, (moved i below j below2 scope).error claim steps ≤
        largest)
    (moved_gives : ∀ (_ : Scope I Unit) (i : Nat), i < rounds' → ∀ (outer2 : Scope I Unit)
        (j : Nat), j < times → ∀ (scope : Scope I Unit) (claim : Val I.carrier)
        (packet : Val I.carrier × Unit), scope.1[0]? = some claim → beforeAll
        (Repeated.site answers n rounds' times) author [2, 3] 2
        ((bodyAt (bodyAt Repeated.nodes 3) 2).drop 2) [j, times - j - 1, i, rounds' - i - 1]
        (fun held => author.kept [2, 3] [i, rounds' - i - 1] outer2 (j + 1)
        ((valuesAt held.1 [1, 0]).getD [], held.2)) (calledScope [false, true] scope packet) →
        author.holds [1, 2, 3] [j, times - j - 1, i, rounds' - i - 1] scope
        (outputOf packet.1, packet.2))
    (loop2_step : ∀ (_ : Scope I Unit) (i : Nat), i < rounds' → ∀ (scope : Scope I Unit) (j : Nat)
        (state : Scope I Unit), j < times → beforeAll (Repeated.site answers n rounds' times) author
        [2, 3] 0 (bodyAt (bodyAt Repeated.nodes 3) 2) [j, times - j - 1, i, rounds' - i - 1]
        (fun held => author.kept [2, 3] [i, rounds' - i - 1] scope (j + 1)
        ((valuesAt held.1 [1, 0]).getD [], held.2)) (state.1.reverse ++ scope.1, state.2) →
        author.kept [2, 3] [i, rounds' - i - 1] scope j state)
    (loop2_gives : ∀ (outer : Scope I Unit) (i : Nat), i < rounds' → ∀ (scope last : Scope I Unit)
        (fields : List (Val I.carrier)), author.kept [3] [] outer (i + 1)
        ((valuesAt (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2).1 [2, 1]).getD
        [], (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2).2) → author.kept [2, 3]
        [i, rounds' - i - 1] scope times last)
    (loop1_step : ∀ (scope : Scope I Unit) (i : Nat) (state : Scope I Unit), i < rounds' → beforeAll
        (Repeated.site answers n rounds' times) author [3] 0 (bodyAt Repeated.nodes 3)
        [i, rounds' - i - 1] (fun held => author.kept [3] [] scope (i + 1)
        ((valuesAt held.1 [2, 1]).getD [], held.2)) (state.1.reverse ++ scope.1, state.2) →
        author.kept [3] [] scope i state)
    (loop1_gives : ∀ (scope last : Scope I Unit) (fields : List (Val I.carrier)), beforeAll
        (Repeated.site answers n rounds' times) author [] 4 (Repeated.nodes.drop 4) []
        (fun held => after held) (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        author.kept [3] [] scope rounds' last)
    :
    NodesSound (Repeated.site answers n rounds' times) (Repeated.children answers) author largest []
        0 Repeated.nodes [] after :=
  .cons (.perform rfl) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.loop rfl (sized_tidy rfl)
      (fun outer i below => .cons (.shared rfl)
      (.cons (.invoke rfl (sizes := []) (sizes_tidy rfl) rfl (scalars i below) (scalars_le i below)
      (fun claim => (Scalars.called answers _ rfl claim).selects) (Scalars.hears answers _ rfl)
      (scalars_gives outer i below)) (.cons
      (.loop rfl (sized_tidy rfl) (fun outer2 j below2 => .cons (.shared rfl)
      (.cons (.invoke rfl (sizes := [n]) (sizes_tidy rfl) rfl (moved i below j below2)
      (moved_le i below j below2) (fun claim => (Moved.called answers _ rfl claim).selects)
      (Moved.hears answers _ rfl) (moved_gives outer i below outer2 j below2))
      (.cons (.shared rfl) (.cons (.shared rfl) (.nil))))) (loop2_step outer i below)
      (loop2_gives outer i below)) (.nil)))) loop1_step loop1_gives)
      (.cons (.shared rfl) (.cons (.shared rfl) (.nil))))))

/-- `Repeated` starts at no coin. -/
theorem Repeated.hears (sizes : List Nat) (long : sizes.length = 3) (claim : Val I.carrier × Unit) :
    ((Repeated.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [n, rounds', times], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers
      Repeated.exported [n, rounds', times] (Repeated.inside answers n rounds' times) claim.1).trans
    ((Repeated.nodes_sound answers n rounds' times
        (author := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (largest := 0)
        (after := fun _ => True) (fun _ _ _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ => exportOfAlways _ _ fun _ => trivial) (fun _ _ _ _ _ _ _ => le_rfl)
        (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
        (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial) (fun _ _ _ _ => trivial)).2 _)

end

end

end QuodSchemesTests.Support.TwoRowsRules
