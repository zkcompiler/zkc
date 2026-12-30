module

public import Demonstrandum.Source.Law.Owes.Nothing
public import Demonstrandum.Source.Law.Sound.Before
public import Demonstrandum.Source.Unsized.Callees
public import Demonstrandum.Source.Unsized.Larger
public import QuodLibrary.Arithmetic.Unsized
public import QuodSchemes.SumCheck.Datum

/-!
# The rules at the nodes of the protocols of the text `sum_check`

`just data` writes this module from `sum_check.quod`, the text beside it, and nothing here is
written by hand.

Each protocol is here as one that is called. Of one that calls others are the rules at its nodes,
with what they leave to an author.
-/

namespace QuodSchemes.SumCheckRules

open Quod.Datum Demonstrandum Demonstrandum.Unsized Demonstrandum.Source QuodLibrary Quod
    Demonstrandum.Source.Law OracleSpec OracleComp QuodSchemes.SumCheck
open QuodLibrary.Arithmetic hiding meaning

@[expose] public section

variable {v : Vocabulary} [Declared v] {I : Interpretation v} (answers : QueryImpl (Asks I) Id)

/-! ## `Round` -/

def Round.exported : Exported v := ⟨Round.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Round.plain : Demonstrandum.Source.Round.isPlain Round.linked = true := by decide +kernel

theorem Round.heard : opensHeard (Demonstrandum.Source.Round.publicView Round.linked).body.steps =
    true := by decide +kernel

/-- What a caller takes of `Round`. -/
theorem Round.called (sizes : List Nat) (long : sizes.length = 3) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Round.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Round.exported long Round.plain (decode I.carrier) _
      claim)

/-- `Round` starts at no coin. -/
theorem Round.hears (sizes : List Nat) (long : sizes.length = 3) (claim : Val I.carrier × Unit) :
    ((Round.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Round.exported) Round.plain Round.heard long claim

/-! ## `SumCheck` -/

def SumCheck.exported : Exported v :=
    ⟨SumCheck.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev SumCheck.nodes : List LayoutNode := SumCheck.linked.source.nodes

def SumCheck.calls : List (Exported v × List Nat) := [(Round.exported, [])]

abbrev SumCheck.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) SumCheck.calls

abbrev SumCheck.site (d n : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) SumCheck.linked [d, n]

/-- What `SumCheck` takes of what it calls. -/
theorem SumCheck.callees : Callees (decode I.carrier) answers SumCheck.calls := .cons
    (Round.called answers) .nil

theorem SumCheck.accepted : acceptsLinked (SumCheck.calls (v := v)) SumCheck.linked = true :=
    (acceptsLinked_congr (one := SumCheck.calls (v := v))
    (other := SumCheck.calls (v := Arithmetic.vocabulary)) rfl SumCheck.linked).trans
    (by decide +kernel)

/-- What a caller takes of `SumCheck`. -/
theorem SumCheck.called (sizes : List Nat) (long : sizes.length = 2) (claim : Val I.carrier × Unit)
    :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) SumCheck.exported sizes claim
        :=
  Whole.callee_quiet (decode I.carrier) answers (exported := SumCheck.exported) long rfl
      (.cons ⟨rfl, rfl⟩ .nil) (SumCheck.callees answers) SumCheck.accepted claim

/-- The root link of `SumCheck`: its interaction is inside the whole of its nodes. -/
theorem SumCheck.inside (d n : Nat) :
    (SumCheck.exported.interaction I (decode I.carrier) answers [d, n]).Inside
        (Whole.plain (meaningAll (SumCheck.site answers d n) (SumCheck.children answers)
        SumCheck.nodes []) 2 3) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := SumCheck.exported) (given := [d, n])
      rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (SumCheck.callees answers) SumCheck.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`SumCheck` from the rules at its nodes**: what is left to the author are the evidence of what
is called and the steps from one relation to the one before it. -/
theorem SumCheck.nodes_sound (d n : Nat) {author : Given I Unit} {largest : ENNReal}
    {after : Scope I Unit → Prop}
    (round : ∀ (i : Nat), i < n → ∀ scope : Scope I Unit, Export
        (Round.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        [d, i, 2 ^ (n - i - 1)]) (fun claim (_ : Unit) => author.valid [1, 2] [i, n - i - 1] scope
        claim) (fun output (_ : Unit) => author.holds [1, 2] [i, n - i - 1] scope output))
    (round_le : ∀ (i : Nat) (below : i < n), ∀ (scope : Scope I Unit) claim steps,
        (round i below scope).error claim steps ≤ largest)
    (round_gives : ∀ (outer : Scope I Unit) (i : Nat), i < n → ∀ (scope : Scope I Unit)
        (claim : Val I.carrier) (packet : Val I.carrier × Unit), scope.1[2]? = some claim →
        author.kept [2] [] outer (i + 1)
        ((valuesAt (calledScope [false, true] scope packet).1 [2, 1]).getD [],
        (calledScope [false, true] scope packet).2) → author.holds [1, 2] [i, n - i - 1] scope
        (outputOf packet.1, packet.2))
    (loop_step : ∀ (scope : Scope I Unit) (i : Nat) (state : Scope I Unit), i < n → beforeAll
        (SumCheck.site answers d n) author [2] 0 (bodyAt SumCheck.nodes 2) [i, n - i - 1]
        (fun held => author.kept [2] [] scope (i + 1) ((valuesAt held.1 [2, 1]).getD [], held.2))
        (state.1.reverse ++ scope.1, state.2) → author.kept [2] [] scope i state)
    (loop_gives : ∀ (scope last : Scope I Unit) (fields : List (Val I.carrier)), beforeAll
        (SumCheck.site answers d n) author [] 3 (SumCheck.nodes.drop 3) [] (fun held => after held)
        (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) → author.kept [2] [] scope n
        last)
    :
    NodesSound (SumCheck.site answers d n) (SumCheck.children answers) author largest [] 0
        SumCheck.nodes [] after :=
  .cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.loop rfl (sized_tidy rfl)
      (fun outer i below => .cons (.own rfl)
      (.cons (.invoke rfl (sizes := [d, i, 2 ^ (n - i - 1)]) (sizes_tidy rfl) rfl (round i below)
      (round_le i below) (fun claim => (Round.called answers _ rfl claim).selects)
      (Round.hears answers _ rfl) (round_gives outer i below)) (.nil))) loop_step loop_gives)
      (.cons (.shared rfl) (.nil))))

/-- `SumCheck` starts at no coin. -/
theorem SumCheck.hears (sizes : List Nat) (long : sizes.length = 2) (claim : Val I.carrier × Unit) :
    ((SumCheck.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [d, n], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers SumCheck.exported [d, n]
      (SumCheck.inside answers d n) claim.1).trans
    ((SumCheck.nodes_sound answers d n
        (author := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (largest := 0)
        (after := fun _ => True) (fun _ _ _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial)).2 _)

end

/-! ## `Sum` -/

def Sum.exported : Exported v := ⟨Sum.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Sum.nodes : List LayoutNode := Sum.linked.source.nodes

def Sum.calls : List (Exported v × List Nat) := [(SumCheck.exported, [])]

abbrev Sum.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Sum.calls

abbrev Sum.site (d n : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Sum.linked [d, n]

/-- What `Sum` takes of what it calls. -/
theorem Sum.callees : Callees (decode I.carrier) answers Sum.calls := .cons
    (SumCheck.called answers) .nil

theorem Sum.accepted : acceptsLinked (Sum.calls (v := v)) Sum.linked = true :=
    (acceptsLinked_congr (one := Sum.calls (v := v))
    (other := Sum.calls (v := Arithmetic.vocabulary)) rfl Sum.linked).trans (by decide +kernel)

/-- What a caller takes of `Sum`. -/
theorem Sum.called (sizes : List Nat) (long : sizes.length = 2) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Sum.exported sizes claim :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Sum.exported) long rfl
      (.cons ⟨rfl, rfl⟩ .nil) (Sum.callees answers) Sum.accepted claim

/-- The root link of `Sum`: its interaction is inside the whole of its nodes. -/
theorem Sum.inside (d n : Nat) :
    (Sum.exported.interaction I (decode I.carrier) answers [d, n]).Inside
        (Whole.plain (meaningAll (Sum.site answers d n) (Sum.children answers) Sum.nodes []) 2 0) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Sum.exported) (given := [d, n]) rfl
      rfl (.cons ⟨rfl, rfl⟩ .nil) (Sum.callees answers) Sum.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Sum` from the rules at its nodes**: what is left to the author are the evidence of what is
called and the steps from one relation to the one before it. -/
theorem Sum.nodes_sound (d n : Nat) {author : Given I Unit} {largest : ENNReal}
    {after : Scope I Unit → Prop}
    (sumCheck : ∀ scope : Scope I Unit, Export
        (SumCheck.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        [d, n]) (fun claim (_ : Unit) => author.valid [2] [] scope claim)
        (fun output (_ : Unit) => author.holds [2] [] scope output))
    (sumCheck_le : ∀ (scope : Scope I Unit) claim steps, (sumCheck scope).error claim steps ≤
        largest)
    (sumCheck_gives : ∀ (scope : Scope I Unit) (claim : Val I.carrier)
        (packet : Val I.carrier × Unit), scope.1[1]? = some claim → beforeAll (Sum.site answers d n)
        author [] 3 (Sum.nodes.drop 3) [] (fun held => after held)
        (calledScope [false, true] scope packet) → author.holds [2] [] scope
        (outputOf packet.1, packet.2))
    :
    NodesSound (Sum.site answers d n) (Sum.children answers) author largest [] 0 Sum.nodes [] after
        :=
  .cons (.shared rfl) (.cons (.own rfl)
      (.cons (.invoke rfl (sizes := [d, n]) (sizes_tidy rfl) rfl sumCheck sumCheck_le
      (fun claim => (SumCheck.called answers _ rfl claim).selects) (SumCheck.hears answers _ rfl)
      sumCheck_gives) (.cons (.tell rfl) (.cons (.shared rfl) (.nil)))))

/-- `Sum` starts at no coin. -/
theorem Sum.hears (sizes : List Nat) (long : sizes.length = 2) (claim : Val I.carrier × Unit) :
    ((Sum.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [d, n], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers Sum.exported [d, n]
      (Sum.inside answers d n) claim.1).trans
    ((Sum.nodes_sound answers d n (author :=
        ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (largest := 0)
        (after := fun _ => True) (fun _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => trivial)).2 _)

end

/-! ## `Join` -/

def Join.exported : Exported v := ⟨Join.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Join.plain : Demonstrandum.Source.Round.isPlain Join.linked = true := by decide +kernel

theorem Join.heard : opensHeard (Demonstrandum.Source.Round.publicView Join.linked).body.steps =
    true := by decide +kernel

/-- What a caller takes of `Join`. -/
theorem Join.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Join.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Join.exported long Join.plain (decode I.carrier) _
      claim)

/-- `Join` starts at no coin. -/
theorem Join.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Join.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Join.exported) Join.plain Join.heard long claim

/-! ## `Layer` -/

def Layer.exported : Exported v := ⟨Layer.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Layer.nodes : List LayoutNode := Layer.linked.source.nodes

def Layer.calls : List (Exported v × List Nat) := [(SumCheck.exported, []), (Join.exported, [])]

abbrev Layer.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Layer.calls

abbrev Layer.site (i : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Layer.linked [i]

/-- What `Layer` takes of what it calls. -/
theorem Layer.callees : Callees (decode I.carrier) answers Layer.calls := .cons
    (SumCheck.called answers) (.cons (Join.called answers) .nil)

theorem Layer.accepted : acceptsLinked (Layer.calls (v := v)) Layer.linked = true :=
    (acceptsLinked_congr (one := Layer.calls (v := v))
    (other := Layer.calls (v := Arithmetic.vocabulary)) rfl Layer.linked).trans (by decide +kernel)

/-- What a caller takes of `Layer`. -/
theorem Layer.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Layer.exported sizes claim :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Layer.exported) long rfl
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Layer.callees answers) Layer.accepted claim

/-- The root link of `Layer`: its interaction is inside the whole of its nodes. -/
theorem Layer.inside (i : Nat) :
    (Layer.exported.interaction I (decode I.carrier) answers [i]).Inside
        (Whole.plain (meaningAll (Layer.site answers i) (Layer.children answers) Layer.nodes []) 2
        3) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Layer.exported) (given := [i]) rfl
      rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Layer.callees answers) Layer.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Layer` from the rules at its nodes**: what is left to the author are the evidence of what is
called and the steps from one relation to the one before it. -/
theorem Layer.nodes_sound (i : Nat) {author : Given I Unit} {largest : ENNReal}
    {after : Scope I Unit → Prop}
    (sumCheck : ∀ scope : Scope I Unit, Export
        (SumCheck.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        [3, i]) (fun claim (_ : Unit) => author.valid [5] [] scope claim)
        (fun output (_ : Unit) => author.holds [5] [] scope output))
    (sumCheck_le : ∀ (scope : Scope I Unit) claim steps, (sumCheck scope).error claim steps ≤
        largest)
    (sumCheck_gives : ∀ (scope : Scope I Unit) (claim : Val I.carrier)
        (packet : Val I.carrier × Unit), scope.1[3]? = some claim → beforeAll (Layer.site answers i)
        author [] 6 (Layer.nodes.drop 6) [] (fun held => after held)
        (calledScope [false, true] scope packet) → author.holds [5] [] scope
        (outputOf packet.1, packet.2))
    (join : ∀ scope : Scope I Unit, Export
        (Join.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [i])
        (fun claim (_ : Unit) => author.valid [8] [] scope claim)
        (fun output (_ : Unit) => author.holds [8] [] scope output))
    (join_le : ∀ (scope : Scope I Unit) claim steps, (join scope).error claim steps ≤ largest)
    (join_gives : ∀ (scope : Scope I Unit) (claim : Val I.carrier) (packet : Val I.carrier × Unit),
        scope.1[0]? = some claim → beforeAll (Layer.site answers i) author [] 9 (Layer.nodes.drop 9)
        [] (fun held => after held) (calledScope [false, true] scope packet) → author.holds [8] []
        scope (outputOf packet.1, packet.2))
    :
    NodesSound (Layer.site answers i) (Layer.children answers) author largest [] 0 Layer.nodes []
        after :=
  .cons (.own rfl) (.cons (.shared rfl)
      (.cons (.own rfl) (.cons (.own rfl)
      (.cons (.own rfl) (.cons (.invoke rfl (sizes := [3, i]) (sizes_tidy rfl) rfl sumCheck
      sumCheck_le (fun claim => (SumCheck.called answers _ rfl claim).selects)
      (SumCheck.hears answers _ rfl) sumCheck_gives)
      (.cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.invoke rfl (sizes := [i]) (sizes_tidy rfl) rfl join join_le
      (fun claim => (Join.called answers _ rfl claim).selects) (Join.hears answers _ rfl)
      join_gives) (.cons (.shared rfl) (.nil))))))))))

/-- `Layer` starts at no coin. -/
theorem Layer.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Layer.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [i], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers Layer.exported [i]
      (Layer.inside answers i) claim.1).trans
    ((Layer.nodes_sound answers i (author :=
        ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (largest := 0)
        (after := fun _ => True) (fun _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => trivial)
        (fun _ => exportOfAlways _ _ fun _ => trivial) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ => trivial)).2 _)

end

/-! ## `Product` -/

def Product.exported : Exported v := ⟨Product.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Product.nodes : List LayoutNode := Product.linked.source.nodes

def Product.calls : List (Exported v × List Nat) := [(Layer.exported, [])]

abbrev Product.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Product.calls

abbrev Product.site (n : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Product.linked [n]

/-- What `Product` takes of what it calls. -/
theorem Product.callees : Callees (decode I.carrier) answers Product.calls := .cons
    (Layer.called answers) .nil

theorem Product.accepted : acceptsLinked (Product.calls (v := v)) Product.linked = true :=
    (acceptsLinked_congr (one := Product.calls (v := v))
    (other := Product.calls (v := Arithmetic.vocabulary)) rfl Product.linked).trans
    (by decide +kernel)

/-- What a caller takes of `Product`. -/
theorem Product.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Product.exported sizes claim :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Product.exported) long rfl
      (.cons ⟨rfl, rfl⟩ .nil) (Product.callees answers) Product.accepted claim

/-- The root link of `Product`: its interaction is inside the whole of its nodes. -/
theorem Product.inside (n : Nat) :
    (Product.exported.interaction I (decode I.carrier) answers [n]).Inside
        (Whole.plain (meaningAll (Product.site answers n) (Product.children answers) Product.nodes
        []) 2 0) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Product.exported) (given := [n]) rfl
      rfl (.cons ⟨rfl, rfl⟩ .nil) (Product.callees answers) Product.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Product` from the rules at its nodes**: what is left to the author are the evidence of what
is called and the steps from one relation to the one before it. -/
theorem Product.nodes_sound (n : Nat) {author : Given I Unit} {within : Scope I Unit → Given I Unit}
    {largest : ENNReal} {after : Scope I Unit → Prop}
    (layer : ∀ (outer : Scope I Unit) (i : Nat), i < n → ∀ scope : Scope I Unit, Export
        (Layer.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [i])
        (fun claim (_ : Unit) => (within outer).valid [0, 6] [i, n - i - 1] scope claim)
        (fun output (_ : Unit) => (within outer).holds [0, 6] [i, n - i - 1] scope output))
    (layer_le : ∀ (outer : Scope I Unit) (i : Nat) (below : i < n), ∀ (scope : Scope I Unit) claim
        steps, (layer outer i below scope).error claim steps ≤ largest)
    (layer_gives : ∀ (outer : Scope I Unit) (i : Nat), i < n → ∀ (scope : Scope I Unit)
        (claim : Val I.carrier) (packet : Val I.carrier × Unit), scope.1[0]? = some claim →
        author.kept [6] [] outer (i + 1)
        ((valuesAt (calledScope [false, true] scope packet).1 [2]).getD [],
        (calledScope [false, true] scope packet).2) → (within outer).holds [0, 6] [i, n - i - 1]
        scope (outputOf packet.1, packet.2))
    (loop_step : ∀ (scope : Scope I Unit) (i : Nat) (state : Scope I Unit), i < n → beforeAll
        (Product.site answers n) (within scope) [6] 0 (bodyAt Product.nodes 6) [i, n - i - 1]
        (fun held => author.kept [6] [] scope (i + 1) ((valuesAt held.1 [2]).getD [], held.2))
        (state.1.reverse ++ ((itemsOf scope.1 [0] i).reverse ++ scope.1), state.2) → author.kept [6]
        [] scope i state)
    (loop_gives : ∀ (scope last : Scope I Unit) (fields : List (Val I.carrier)), beforeAll
        (Product.site answers n) author [] 7 (Product.nodes.drop 7) [] (fun held => after held)
        (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) → author.kept [6] [] scope n
        last)
    :
    NodesSound (Product.site answers n) (Product.children answers) author largest [] 0 Product.nodes
        [] after :=
  .cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.own rfl) (.cons (.own rfl)
      (.cons (.loopWithin within rfl (sized_tidy rfl)
      (fun outer i below => .cons (.invoke rfl (sizes := [i]) (sizes_tidy rfl) rfl
      (layer outer i below) (layer_le outer i below)
      (fun claim => (Layer.called answers _ rfl claim).selects) (Layer.hears answers _ rfl)
      (layer_gives outer i below)) (.nil)) loop_step loop_gives)
      (.cons (.tell rfl) (.cons (.shared rfl) (.nil)))))))))

/-- `Product` starts at no coin. -/
theorem Product.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Product.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [n], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers Product.exported [n]
      (Product.inside answers n) claim.1).trans
    ((Product.nodes_sound answers n
        (author := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩)
        (within := fun _ => ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩)
        (largest := 0) (after := fun _ => True) (fun _ _ _ _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial)).2 _)

end

/-! ## `Below` -/

def Below.exported : Exported v := ⟨Below.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Below.plain : Demonstrandum.Source.Round.isPlain Below.linked = true := by decide +kernel

theorem Below.heard : opensHeard (Demonstrandum.Source.Round.publicView Below.linked).body.steps =
    true := by decide +kernel

/-- What a caller takes of `Below`. -/
theorem Below.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Below.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Below.exported long Below.plain (decode I.carrier) _
      claim)

/-- `Below` starts at no coin. -/
theorem Below.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Below.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  hears_of_plain (exported := Below.exported) Below.plain Below.heard long claim

/-! ## `Gates` -/

def Gates.exported : Exported v := ⟨Gates.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Gates.nodes : List LayoutNode := Gates.linked.source.nodes

def Gates.calls : List (Exported v × List Nat) := [(SumCheck.exported, []), (Below.exported, [])]

abbrev Gates.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Gates.calls

abbrev Gates.site (w : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Gates.linked [w]

/-- What `Gates` takes of what it calls. -/
theorem Gates.callees : Callees (decode I.carrier) answers Gates.calls := .cons
    (SumCheck.called answers) (.cons (Below.called answers) .nil)

theorem Gates.accepted : acceptsLinked (Gates.calls (v := v)) Gates.linked = true :=
    (acceptsLinked_congr (one := Gates.calls (v := v))
    (other := Gates.calls (v := Arithmetic.vocabulary)) rfl Gates.linked).trans (by decide +kernel)

/-- What a caller takes of `Gates`. -/
theorem Gates.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Gates.exported sizes claim :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Gates.exported) long rfl
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Gates.callees answers) Gates.accepted claim

/-- The root link of `Gates`: its interaction is inside the whole of its nodes. -/
theorem Gates.inside (w : Nat) :
    (Gates.exported.interaction I (decode I.carrier) answers [w]).Inside
        (Whole.plain (meaningAll (Gates.site answers w) (Gates.children answers) Gates.nodes []) 2
        3) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Gates.exported) (given := [w]) rfl
      rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Gates.callees answers) Gates.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Gates` from the rules at its nodes**: what is left to the author are the evidence of what is
called and the steps from one relation to the one before it. -/
theorem Gates.nodes_sound (w : Nat) {author : Given I Unit} {largest : ENNReal}
    {after : Scope I Unit → Prop}
    (sumCheck : ∀ scope : Scope I Unit, Export
        (SumCheck.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        [3, 2 * w + 1]) (fun claim (_ : Unit) => author.valid [6] [] scope claim)
        (fun output (_ : Unit) => author.holds [6] [] scope output))
    (sumCheck_le : ∀ (scope : Scope I Unit) claim steps, (sumCheck scope).error claim steps ≤
        largest)
    (sumCheck_gives : ∀ (scope : Scope I Unit) (claim : Val I.carrier)
        (packet : Val I.carrier × Unit), scope.1[4]? = some claim → beforeAll (Gates.site answers w)
        author [] 7 (Gates.nodes.drop 7) [] (fun held => after held)
        (calledScope [false, true] scope packet) → author.holds [6] [] scope
        (outputOf packet.1, packet.2))
    (below2 : ∀ scope : Scope I Unit, Export
        (Below.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [w])
        (fun claim (_ : Unit) => author.valid [11] [] scope claim)
        (fun output (_ : Unit) => author.holds [11] [] scope output))
    (below2_le : ∀ (scope : Scope I Unit) claim steps, (below2 scope).error claim steps ≤ largest)
    (below2_gives : ∀ (scope : Scope I Unit) (claim : Val I.carrier)
        (packet : Val I.carrier × Unit), scope.1[0]? = some claim → beforeAll (Gates.site answers w)
        author [] 12 (Gates.nodes.drop 12) [] (fun held => after held)
        (calledScope [false, true] scope packet) → author.holds [11] [] scope
        (outputOf packet.1, packet.2))
    :
    NodesSound (Gates.site answers w) (Gates.children answers) author largest [] 0 Gates.nodes []
        after :=
  .cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.own rfl) (.cons (.own rfl)
      (.cons (.own rfl) (.cons (.own rfl)
      (.cons (.invoke rfl (sizes := [3, 2 * w + 1]) (sizes_tidy rfl) rfl sumCheck sumCheck_le
      (fun claim => (SumCheck.called answers _ rfl claim).selects) (SumCheck.hears answers _ rfl)
      sumCheck_gives) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.invoke rfl (sizes := [w]) (sizes_tidy rfl) rfl below2 below2_le
      (fun claim => (Below.called answers _ rfl claim).selects) (Below.hears answers _ rfl)
      below2_gives) (.cons (.shared rfl) (.nil)))))))))))))

/-- `Gates` starts at no coin. -/
theorem Gates.hears (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    ((Gates.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [w], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers Gates.exported [w]
      (Gates.inside answers w) claim.1).trans
    ((Gates.nodes_sound answers w (author :=
        ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩) (largest := 0)
        (after := fun _ => True) (fun _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ => le_rfl) (fun _ _ _ _ _ => trivial)
        (fun _ => exportOfAlways _ _ fun _ => trivial) (fun _ _ _ => le_rfl)
        (fun _ _ _ _ _ => trivial)).2 _)

end

/-! ## `OutputAt` -/

def OutputAt.exported : Exported v :=
    ⟨OutputAt.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev OutputAt.nodes : List LayoutNode := OutputAt.linked.source.nodes

def OutputAt.calls : List (Exported v × List Nat) := [(Gates.exported, [])]

abbrev OutputAt.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) OutputAt.calls

abbrev OutputAt.site (w n : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) OutputAt.linked [w, n]

/-- What `OutputAt` takes of what it calls. -/
theorem OutputAt.callees : Callees (decode I.carrier) answers OutputAt.calls := .cons
    (Gates.called answers) .nil

theorem OutputAt.accepted : acceptsLinked (OutputAt.calls (v := v)) OutputAt.linked = true :=
    (acceptsLinked_congr (one := OutputAt.calls (v := v))
    (other := OutputAt.calls (v := Arithmetic.vocabulary)) rfl OutputAt.linked).trans
    (by decide +kernel)

/-- What a caller takes of `OutputAt`. -/
theorem OutputAt.called (sizes : List Nat) (long : sizes.length = 2) (claim : Val I.carrier × Unit)
    :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) OutputAt.exported sizes claim
        :=
  Whole.callee_quiet (decode I.carrier) answers (exported := OutputAt.exported) long rfl
      (.cons ⟨rfl, rfl⟩ .nil) (OutputAt.callees answers) OutputAt.accepted claim

/-- The root link of `OutputAt`: its interaction is inside the whole of its nodes. -/
theorem OutputAt.inside (w n : Nat) :
    (OutputAt.exported.interaction I (decode I.carrier) answers [w, n]).Inside
        (Whole.plain (meaningAll (OutputAt.site answers w n) (OutputAt.children answers)
        OutputAt.nodes []) 2 0) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := OutputAt.exported) (given := [w, n])
      rfl rfl (.cons ⟨rfl, rfl⟩ .nil) (OutputAt.callees answers) OutputAt.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`OutputAt` from the rules at its nodes**: what is left to the author are the evidence of what
is called and the steps from one relation to the one before it. -/
theorem OutputAt.nodes_sound (w n : Nat) {author : Given I Unit}
    {within : Scope I Unit → Given I Unit} {largest : ENNReal} {after : Scope I Unit → Prop}
    (gates : ∀ (outer : Scope I Unit) (i : Nat), i < n → ∀ scope : Scope I Unit, Export
        (Gates.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [w])
        (fun claim (_ : Unit) => (within outer).valid [2, 8] [i, n - i - 1] scope claim)
        (fun output (_ : Unit) => (within outer).holds [2, 8] [i, n - i - 1] scope output))
    (gates_le : ∀ (outer : Scope I Unit) (i : Nat) (below : i < n), ∀ (scope : Scope I Unit) claim
        steps, (gates outer i below scope).error claim steps ≤ largest)
    (gates_gives : ∀ (outer : Scope I Unit) (i : Nat), i < n → ∀ (scope : Scope I Unit)
        (claim : Val I.carrier) (packet : Val I.carrier × Unit), scope.1[0]? = some claim →
        beforeAll (OutputAt.site answers w n) (within outer) [8] 3
        ((bodyAt OutputAt.nodes 8).drop 3) [i, n - i - 1]
        (fun held => author.kept [8] [] outer (i + 1) ((valuesAt held.1 [3, 0]).getD [], held.2))
        (calledScope [false, true] scope packet) → (within outer).holds [2, 8] [i, n - i - 1] scope
        (outputOf packet.1, packet.2))
    (loop_step : ∀ (scope : Scope I Unit) (i : Nat) (state : Scope I Unit), i < n → beforeAll
        (OutputAt.site answers w n) (within scope) [8] 0 (bodyAt OutputAt.nodes 8) [i, n - i - 1]
        (fun held => author.kept [8] [] scope (i + 1) ((valuesAt held.1 [3, 0]).getD [], held.2))
        (state.1.reverse ++ ((itemsOf scope.1 [1] i).reverse ++ scope.1), state.2) → author.kept [8]
        [] scope i state)
    (loop_gives : ∀ (scope last : Scope I Unit) (fields : List (Val I.carrier)), beforeAll
        (OutputAt.site answers w n) author [] 9 (OutputAt.nodes.drop 9) [] (fun held => after held)
        (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) → author.kept [8] [] scope n
        last)
    :
    NodesSound (OutputAt.site answers w n) (OutputAt.children answers) author largest [] 0
        OutputAt.nodes [] after :=
  .cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.own rfl) (.cons (.own rfl)
      (.cons (.own rfl) (.cons (.shared rfl)
      (.cons (.loopWithin within rfl (sized_tidy rfl)
      (fun outer i below => .cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.invoke rfl (sizes := [w]) (sizes_tidy rfl) rfl
      (gates outer i below) (gates_le outer i below)
      (fun claim => (Gates.called answers _ rfl claim).selects) (Gates.hears answers _ rfl)
      (gates_gives outer i below)) (.cons (.shared rfl) (.nil))))) loop_step loop_gives)
      (.cons (.tell rfl) (.cons (.shared rfl) (.nil)))))))))))

/-- `OutputAt` starts at no coin. -/
theorem OutputAt.hears (sizes : List Nat) (long : sizes.length = 2) (claim : Val I.carrier × Unit) :
    ((OutputAt.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        sizes).hearing claim).atCoin = false :=
  match sizes, long with
  | [w, n], _ => (Exported.detailedAt_atCoin (decode I.carrier) answers OutputAt.exported [w, n]
      (OutputAt.inside answers w n) claim.1).trans
    ((OutputAt.nodes_sound answers w n
        (author := ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩)
        (within := fun _ => ⟨fun _ _ _ _ _ => True, fun _ _ _ _ => True, fun _ _ _ _ => True⟩)
        (largest := 0) (after := fun _ => True) (fun _ _ _ _ => exportOfAlways _ _ fun _ => trivial)
        (fun _ _ _ _ _ _ => le_rfl) (fun _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ => trivial)
        (fun _ _ _ _ => trivial)).2 _)

end

/-! ## `Pick` -/

def Pick.exported : Exported v := ⟨Pick.linked, .of_holds Declared.holds (by decide +kernel)⟩

theorem Pick.plain : Demonstrandum.Source.Round.isPlain Pick.linked = true := by decide +kernel

/-- What a caller takes of `Pick`. -/
theorem Pick.called (sizes : List Nat) (long : sizes.length = 1) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Pick.exported sizes claim :=
  .of_callableAt (Round.callableAt_of_plain Pick.exported long Pick.plain (decode I.carrier) _
      claim)

/-! ## `Output` -/

def Output.exported : Exported v := ⟨Output.linked, .of_holds Declared.holds (by decide +kernel)⟩

abbrev Output.nodes : List LayoutNode := Output.linked.source.nodes

def Output.calls : List (Exported v × List Nat) := [(Pick.exported, []), (OutputAt.exported, [])]

abbrev Output.children : Children I (Val I.carrier) Unit := childrenOf (decode I.carrier)
    (fixedAnswers (Val I.carrier) answers) Output.calls

abbrev Output.site (w n : Nat) : Site I (Val I.carrier) (Val I.carrier) Unit := siteOf I
    (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Output.linked [w, n]

/-- What `Output` takes of what it calls. -/
theorem Output.callees : Callees (decode I.carrier) answers Output.calls := .cons
    (Pick.called answers) (.cons (OutputAt.called answers) .nil)

theorem Output.accepted : acceptsLinked (Output.calls (v := v)) Output.linked = true :=
    (acceptsLinked_congr (one := Output.calls (v := v))
    (other := Output.calls (v := Arithmetic.vocabulary)) rfl Output.linked).trans
    (by decide +kernel)

/-- What a caller takes of `Output`. -/
theorem Output.called (sizes : List Nat) (long : sizes.length = 2) (claim : Val I.carrier × Unit) :
    Callee (decode I.carrier) (fixedAnswers (Val I.carrier) answers) Output.exported sizes claim :=
  Whole.callee_quiet (decode I.carrier) answers (exported := Output.exported) long rfl
      (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Output.callees answers) Output.accepted claim

/-- The root link of `Output`: its interaction is inside the whole of its nodes. -/
theorem Output.inside (w n : Nat) :
    (Output.exported.interaction I (decode I.carrier) answers [w, n]).Inside
        (Whole.plain (meaningAll (Output.site answers w n) (Output.children answers) Output.nodes
        []) 2 0) :=
  Whole.inside_accepted (decode I.carrier) answers (exported := Output.exported) (given := [w, n])
      rfl rfl (.cons ⟨rfl, rfl⟩ (.cons ⟨rfl, rfl⟩ .nil)) (Output.callees answers) Output.accepted

section

variable [∀ type, SampleableType (CoinOf I type)]

/-- **`Output` from the rules at its nodes**: what is left to the author are the evidence of what is
called and the steps from one relation to the one before it. -/
theorem Output.nodes_sound (w n : Nat) {author : Given I Unit}
    {within : Scope I Unit → Given I Unit} {each largest : ENNReal} {after : Scope I Unit → Prop}
    (pick : ∀ (outer : Scope I Unit) (i : Nat), i < w → ∀ scope : Scope I Unit, Export
        (Pick.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers) [i])
        (fun claim (_ : Unit) => (within outer).valid [0, 3] [i, w - i - 1] scope claim)
        (fun output (_ : Unit) => (within outer).holds [0, 3] [i, w - i - 1] scope output))
    (pick_le : ∀ (outer : Scope I Unit) (i : Nat) (below : i < w), ∀ (scope : Scope I Unit) claim
        steps, (pick outer i below scope).error claim steps ≤ each)
    (pick_gives : ∀ (outer : Scope I Unit) (i : Nat), i < w → ∀ (scope : Scope I Unit)
        (claim : Val I.carrier) (packet : Val I.carrier × Unit), scope.1[0]? = some claim →
        author.kept [3] [] outer (i + 1)
        ((valuesAt (calledScope [false, true] scope packet).1 [2]).getD [],
        (calledScope [false, true] scope packet).2) → (within outer).holds [0, 3] [i, w - i - 1]
        scope (outputOf packet.1, packet.2))
    (loop_step : ∀ (scope : Scope I Unit) (i : Nat) (state : Scope I Unit), i < w → beforeAll
        (Output.site answers w n) (within scope) [3] 0 (bodyAt Output.nodes 3) [i, w - i - 1]
        (fun held => author.kept [3] [] scope (i + 1) ((valuesAt held.1 [2]).getD [], held.2))
        (state.1.reverse ++ scope.1, state.2) → author.kept [3] [] scope i state)
    (loop_gives : ∀ (scope last : Scope I Unit) (fields : List (Val I.carrier)), beforeAll
        (Output.site answers w n) author [] 4 (Output.nodes.drop 4) [] (fun held => after held)
        (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) → author.kept [3] [] scope w
        last)
    (outputAt : ∀ scope : Scope I Unit, Export
        (OutputAt.exported.detailedAt I (decode I.carrier) (fixedAnswers (Val I.carrier) answers)
        [w, n]) (fun claim (_ : Unit) => author.valid [9] [] scope claim)
        (fun output (_ : Unit) => author.holds [9] [] scope output))
    (outputAt_le : ∀ (scope : Scope I Unit) claim steps, (outputAt scope).error claim steps ≤
        largest)
    (outputAt_gives : ∀ (scope : Scope I Unit) (claim : Val I.carrier)
        (packet : Val I.carrier × Unit), scope.1[0]? = some claim → beforeAll
        (Output.site answers w n) author [] 10 (Output.nodes.drop 10) [] (fun held => after held)
        (calledScope [false, true] scope packet) → author.holds [9] [] scope
        (outputOf packet.1, packet.2))
    (rounds : (w : ENNReal) * each ≤ largest)
    :
    NodesOwed (Output.site answers w n) (Output.children answers) author largest [] 0 Output.nodes
        [] after :=
  .consFree (NodeSound.shared rfl).owed
      (.consFree (NodeSound.shared rfl).owed
      (.consFree (NodeSound.shared rfl).owed
      (.cons (NodeOwed.within (NodeOwed.loopAdded within rfl (sized_tidy rfl)
      (fun outer i below => .cons (NodeOwed.invoke rfl (sizes := [i]) (sizes_tidy rfl) rfl
      (pick outer i below) (pick_le outer i below)
      (fun claim => (Pick.called answers _ rfl claim).selects) (pick_gives outer i below)) (.nil))
      loop_step loop_gives) rounds) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.shared rfl) (.cons (.shared rfl)
      (.cons (.invoke rfl (sizes := [w, n]) (sizes_tidy rfl) rfl outputAt outputAt_le
      (fun claim => (OutputAt.called answers _ rfl claim).selects) (OutputAt.hears answers _ rfl)
      outputAt_gives) (.cons (.shared rfl) (.nil)))))))))))

end

end

end QuodSchemes.SumCheckRules
