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

end

end QuodSchemes.SumCheckRules
