module

public import Demonstrandum.Source.Program.Scoped

/-!
# The steps of a typed view are written over the description's naturals

Typing checks every step of a description at the description's own place: its naturals, its
families and its slots. The projection of a group only renames positions. So every local step
of the view of a group is written over the naturals and the families of that place, and calls a
slot of it where it calls one of the description's own (`view_scoped`): what the tie of the
live code asks of a view (`StepsScoped`). A shared step calls only a slot with no operation, and a
call of a child gives as many naturals as the child has (`view_reads`): what a fold of a view asks
of it (`StepsRead`). Both are read off one induction over the typed steps (`view_typed`).
-/

namespace Demonstrandum.Source

open Quod.Datum

public section

/-! ## What a rule of the place gives -/

theorem TypeScoped.of_scopes {source : Place} {indices : Nat} {type : Ty}
    (formed : source.scopes indices type = true) : TypeScoped source type := by
  simp only [Place.scopes, Vocabulary.forms, Bool.and_eq_true] at formed
  exact ⟨indices, formed.1.1⟩

/-- Static arguments that pass the rules of a use are written in scope. -/
theorem StaticsScoped.of_rules {source : Place} {indices : Nat} {signature : StaticSignature}
    {statics : StaticArgs}
    (passed : ∀ rule ∈ source.staticRules indices signature statics, rule.1 = true) :
    StaticsScoped source indices statics := by
  have sized := passed (statics.naturals.all (source.sizes indices), .scope "static natural")
    (by simp [Place.staticRules])
  have counted := passed
    (statics.families.length == signature.families.length, .scope "static families")
    (by simp [Place.staticRules])
  have formed := passed
    ((signature.families.zip statics.families).all fun entry =>
      source.scopes (indices + entry.1.arity) entry.2 &&
        entry.1.bound.admitsWritten source.vocabulary.coinType source.classes entry.2,
      source.vocabulary.refusal statics.mentions "static family" (.type "static family"))
    (by simp [Place.staticRules])
  refine ⟨Place.wellScoped_of_sizesAll sized, fun type member => ?_⟩
  obtain ⟨position, within, rfl⟩ := List.mem_iff_getElem.mp member
  have inside : position < signature.families.length := by
    have same := beq_iff_eq.mp counted
    omega
  have paired : (signature.families[position], statics.families[position]) ∈
      signature.families.zip statics.families :=
    List.mem_iff_getElem.mpr ⟨position, by simp [inside, within], by simp⟩
  have here := List.all_eq_true.mp formed _ paired
  simp only [Bool.and_eq_true] at here
  exact TypeScoped.of_scopes here.1

/-- The static arguments of a handle type that is formed are written in scope. -/
theorem StaticsScoped.of_handle {source : Place} {indices : Nat} {kind : Key}
    {statics : StaticArgs}
    (formed : source.scopes indices (.handle kind statics.naturals statics.families) = true) :
    StaticsScoped source indices statics := by
  simp only [Place.scopes, Vocabulary.forms, Bool.and_eq_true] at formed
  have written := formed.1.1
  rw [Ty.wellScoped, Bool.and_eq_true, Ty.wellScopedAll_eq_all] at written
  exact ⟨written.1, fun type member => ⟨indices, List.all_eq_true.mp written.2 type member⟩⟩

/-- The static arguments of an operation that passes its check are written in scope. -/
theorem op_scoped {source : Place} {allowed : Interface} {indices : Nat} {context : List Ty}
    {type : Ty} {key : OperationKey} {statics : StaticArgs} {arguments : List Nat} {nothing : Unit}
    (passed : source.checkStatement allowed indices context (.op type key statics arguments) =
      .ok nothing) : StaticsScoped source indices statics := by
  simp only [Place.checkStatement] at passed
  split at passed
  · cases passed
  · exact StaticsScoped.of_rules fun rule member => holds_of_firstRefused _ passed rule
      (List.mem_append_left _ (List.mem_append_right _ member))

/-- A call that passes its check names a slot of the place at naturals in scope. -/
theorem call_scoped {source : Place} {allowed : Interface} {indices : Nat} {context : List Ty}
    {type : Ty} {slot : Nat} {sizes : List Size} {arguments : List Nat} {nothing : Unit}
    (passed : source.checkStatement allowed indices context (.call type slot sizes arguments) =
      .ok nothing) :
    slot < source.slots.length ∧ sizes.all (·.wellScoped source.naturals indices) = true := by
  simp only [Place.checkStatement] at passed
  split at passed
  · cases passed
  · rename_i signature found
    exact ⟨(List.getElem?_eq_some_iff.mp found).1,
      Place.wellScoped_of_sizesAll (holds_of_firstRefused _ passed
        (sizes.all (source.sizes indices), .scope "natural") (by simp [Place.naturalRules]))⟩

/-- An expression that passes its check is written in scope. -/
theorem expression_scoped {source : Place} {indices : Nat} {context : List Ty} {type : Ty}
    {nothing : Unit} : (value : Expression) →
    source.checkExpression indices context type value = .ok nothing →
    ExpressionScoped source indices value
  | .function key statics arguments, passed => by
    simp only [Place.checkExpression] at passed
    split at passed
    · cases passed
    · exact StaticsScoped.of_rules fun rule member => holds_of_firstRefused _ passed rule
        (List.mem_append_left _ (List.mem_append_right _ member))
  | .natural value, passed => by
    simp only [Place.checkExpression] at passed
    exact holds_of_firstRefused _ passed
      (value.wellScoped source.naturals indices, .scope "natural") (by simp)
  | .namedHandle kind statics name, passed => by
    simp only [Place.checkExpression] at passed
    exact StaticsScoped.of_handle (holds_of_rule passed
      (holds := source.scopes indices (.handle kind statics.naturals statics.families)) (by simp))
  | .boolean _, _ | .bytes _, _ | .tuple _, _ | .project _ _, _ | .inject _ _, _
  | .sequence _, _ | .handleName _, _ => trivial

/-- Renaming the positions of an expression changes nothing that is written over naturals. -/
theorem ExpressionScoped.rename {source : Place} {indices : Nat} {ε : Type}
    {rename : Nat → Except ε Nat} : (value : Expression) → {renamed : Expression} →
    value.rename rename = .ok renamed → ExpressionScoped source indices value →
    ExpressionScoped source indices renamed
  | .function key statics arguments, _, done, written => by
    obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp done
    exact written
  | .natural value, _, done, written => by
    cases done
    exact written
  | .namedHandle kind statics name, _, done, written => by
    obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp done
    exact written
  | .boolean _, _, done, _ => by cases done; trivial
  | .bytes _, _, done, _ => by cases done; trivial
  | .tuple _, _, done, _ => by obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp done; trivial
  | .project _ _, _, done, _ => by obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp done; trivial
  | .inject _ _, _, done, _ => by obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp done; trivial
  | .sequence _, _, done, _ => by obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp done; trivial
  | .handleName _, _, done, _ => by obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp done; trivial

/-! ## What typing demands -/

theorem demand_ok {holds : Bool} {why : CheckError} {nothing : Unit}
    (passed : Joint.demand holds why = .ok nothing) : holds = true := by
  unfold Joint.demand at passed
  split at passed
  · assumption
  · cases passed

/-- A typed action, in the positions of a group, is written in scope. -/
theorem action_scoped {d : Description} {indices : Nat} {context after : List Bound}
    {readers : Holders} {effects : Interface} : (task : Action) →
    Joint.action d indices context readers effects task = .ok after →
    ∀ {names : GroupLevels} {mine : Action}, task.local names = .ok mine →
      ActionScoped d.place indices mine
  | .compute type value, typed, names, mine, viewed => by
    simp only [Joint.action] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, _⟩ := Check.of_bind typed
    obtain ⟨renamed, renamedBy, rfl⟩ := Except.map_eq_ok.mp viewed
    exact (expression_scoped value checked).rename value renamedBy
  | .call type slot naturals arguments, typed, names, mine, viewed => by
    simp only [Joint.action] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, _⟩ := Check.of_bind typed
    obtain ⟨renamed, _, rfl⟩ := Except.map_eq_ok.mp viewed
    exact call_scoped checked

/-- The naturals of a typed call of a child are in scope. -/
theorem invoke_scoped {d : Description} {indices : Nat} {context after : List Bound}
    {protocol claim : Nat} {naturals : List Size} {players witnesses : List Nat}
    {output transcript : Ty} {results : List Ty}
    (typed : Joint.invoke d indices context protocol naturals players claim witnesses output
      results transcript = .ok after) :
    naturals.all (·.wellScoped d.place.naturals indices) = true := by
  unfold Joint.invoke at typed
  split at typed
  · obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, ruled, _⟩ := Check.of_bind typed
    exact Place.wellScoped_of_sizesAll (holds_of_firstRefused _ ruled
      (naturals.all (d.place.sizes indices), .scope "natural") (by simp [Place.naturalRules]))
  · cases typed

/-- The bound of a typed loop is in scope. -/
theorem enterLoop_scoped {d : Description} {indices : Nat} {context inner : List Bound}
    {bound : Size} {carried : List Carried} {over : List Nat}
    (typed : Joint.enterLoop d indices context bound carried over = .ok inner) :
    bound.wellScoped d.place.naturals indices = true := by
  unfold Joint.enterLoop at typed
  obtain ⟨_, sized, _⟩ := Check.of_bind typed
  have formed := demand_ok sized
  simp only [Place.sizes, Bool.and_eq_true] at formed
  exact formed.1

/-! ## Lists of local steps -/

theorem stepsScoped_nil {source : Place} {indices : Nat} : StepsScoped source [] indices := by
  rw [StepsScoped]
  trivial

theorem stepsScoped_single {source : Place} {indices : Nat} {step : Local}
    (written : StepScoped source step indices) : StepsScoped source [step] indices := by
  rw [StepsScoped, StepsScoped]
  exact ⟨written, trivial⟩

theorem stepsScoped_append {source : Place} {indices : Nat} : (first second : List Local) →
    StepsScoped source first indices → StepsScoped source second indices →
    StepsScoped source (first ++ second) indices
  | [], _, _, written => written
  | step :: rest, second, here, written => by
    rw [StepsScoped] at here
    rw [List.cons_append, StepsScoped]
    exact ⟨here.1, stepsScoped_append rest second here.2 written⟩

/-! ## What the check says of the calls of a view -/

theorem stepsRead_single {d : Description} {has : Nat → Bool} {step : Local}
    (read : StepReads d has step) : StepsRead d has [step] :=
  ⟨read, trivial⟩

theorem stepsRead_append {d : Description} {has : Nat → Bool} : (first second : List Local) →
    StepsRead d has first → StepsRead d has second → StepsRead d has (first ++ second)
  | [], _, _, read => read
  | _ :: rest, second, here, read => ⟨here.1, stepsRead_append rest second here.2 read⟩

/-- An interface inside the empty one is empty. -/
theorem inside_empty {interface : Interface} (inside : interface.inside ⟨[], []⟩ = true) :
    interface = ⟨[], []⟩ := by
  obtain ⟨keys, parameters⟩ := interface
  cases keys <;> cases parameters <;> simp_all [Interface.inside]

/-- A shared action that is typed calls only a slot with no operation. -/
theorem shared_reads {d : Description} {has : Nat → Bool} {indices : Nat}
    {context after : List Bound} {readers : Holders} :
    (task : Action) → Joint.action d indices context readers ⟨[], []⟩ task = .ok after →
    ∀ {names : GroupLevels} {mine : Action}, task.local names = .ok mine →
      StepReads d has (.shared mine)
  | .compute _ _, _, _, _, viewed => by
    obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp viewed
    trivial
  | .call _ slot _ _, typed, _, _, viewed => by
    simp only [Joint.action] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, _⟩ := Check.of_bind typed
    obtain ⟨_, _, rfl⟩ := Except.map_eq_ok.mp viewed
    simp only [Place.checkStatement] at checked
    split at checked
    · cases checked
    · rename_i declared found
      exact ⟨declared, found, inside_empty (holds_of_firstRefused _ checked
        (declared.interface.inside ⟨[], []⟩, .role "interface") (by simp))⟩

/-- A typed call of a child gives as many naturals as the child has. -/
theorem invoke_reads {d : Description} {indices : Nat} {context after : List Bound}
    {protocol claim : Nat} {naturals : List Size} {players witnesses : List Nat}
    {output transcript : Ty} {results : List Ty}
    (typed : Joint.invoke d indices context protocol naturals players claim
      witnesses output results transcript = .ok after) :
    ∃ callee, d.protocols[protocol]? = some callee ∧ naturals.length = callee.naturals := by
  unfold Joint.invoke at typed
  split at typed
  · rename_i callee found
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, ruled, _⟩ := Check.of_bind typed
    exact ⟨callee, found, beq_iff_eq.mp (holds_of_firstRefused _ ruled
      (naturals.length == callee.naturals, .scope "naturals") (by simp [Place.naturalRules]))⟩
  · cases typed

/-! ## Both of the local steps of a typed step -/

theorem stepsTyped_nil {d : Description} {has : Nat → Bool} {indices : Nat} :
    StepsTyped d has [] indices :=
  ⟨stepsScoped_nil, trivial⟩

theorem stepsTyped_single {d : Description} {has : Nat → Bool} {indices : Nat} {step : Local}
    (written : StepScoped d.place step indices) (read : StepReads d has step) :
    StepsTyped d has [step] indices :=
  ⟨stepsScoped_single written, stepsRead_single read⟩

theorem stepsTyped_append {d : Description} {has : Nat → Bool} {indices : Nat}
    {first second : List Local} (here : StepsTyped d has first indices)
    (later : StepsTyped d has second indices) : StepsTyped d has (first ++ second) indices :=
  ⟨stepsScoped_append _ _ here.1 later.1, stepsRead_append _ _ here.2 later.2⟩

/-- The view of a block is the views of its nodes and the positions of what it yields. -/
theorem blockView_ok {has : Nat → Bool} {marks : List Bool} {nodes : List LayoutNode}
    {positions : List Nat} {names : GroupLevels} {block : LocalBlock}
    (viewed : LayoutBlock.view has marks (.mk nodes positions) names = .ok block) :
    ∃ steps last results, LayoutNode.views has nodes names = .ok (steps, last) ∧
      block = .mk steps results := by
  rw [LayoutBlock.view] at viewed
  obtain ⟨⟨steps, last⟩, stepsViewed, viewed⟩ := Check.of_bind viewed
  obtain ⟨results, _, final⟩ := Check.of_bind viewed
  cases final
  exact ⟨steps, last, results, stepsViewed, rfl⟩

/-! ## The steps of a typed description, in the view of a group -/

mutual

/-- **The local steps of a typed step are written in scope, and their calls are so.** -/
theorem checkStep_typed (d : Description) (has : Nat → Bool) : (step : Step) →
    ∀ (allowed : Holders) (indices : Nat) (context : List Bound) (node : LayoutNode),
      Joint.checkStep d allowed indices step context = .ok node →
      ∀ (names : GroupLevels) (steps : List Local) (after : GroupLevels),
        node.view has names = .ok (steps, after) → StepsTyped d has steps indices
  | .own role task, allowed, indices, context, node, typed, names, steps, after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, acted, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    split at viewed
    · obtain ⟨mine, localized, final⟩ := Check.of_bind viewed
      cases final
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact action_scoped task acted localized
    · cases viewed
      exact stepsTyped_nil
  | .perform role type key statics arguments, allowed, indices, context, node, typed, names,
      steps, after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    split at viewed
    · obtain ⟨_, _, final⟩ := Check.of_bind viewed
      cases final
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact op_scoped checked
    · cases viewed
      exact stepsTyped_nil
  | .shared task, allowed, indices, context, node, typed, names, steps, after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, acted, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    obtain ⟨mine, localized, final⟩ := Check.of_bind viewed
    cases final
    refine stepsTyped_single ?_ (shared_reads task acted localized)
    rw [StepScoped]
    exact action_scoped task acted localized
  | .send sender type value, allowed, indices, context, node, typed, names, steps, after,
      viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, final⟩ := Check.of_bind typed
    cases final
    have written : TypeScoped d.place type := (op_scoped checked).2 type List.mem_cons_self
    simp only [LayoutNode.view] at viewed
    split at viewed
    · obtain ⟨_, _, final⟩ := Check.of_bind viewed
      cases final
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact written
    · cases viewed
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact written
  | .sendTo sender receiver type value, allowed, indices, context, node, typed, names, steps,
      after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, final⟩ := Check.of_bind typed
    cases final
    have written : TypeScoped d.place type := (op_scoped checked).2 type List.mem_cons_self
    simp only [LayoutNode.view] at viewed
    split at viewed
    · obtain ⟨_, _, final⟩ := Check.of_bind viewed
      cases final
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      trivial
    · obtain ⟨_, _, final⟩ := Check.of_bind viewed
      cases final
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact written
    · cases viewed
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact written
    · cases viewed
      exact stepsTyped_nil
  | .sendOracle sender kind statics payload, allowed, indices, context, node, typed, names,
      steps, after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    split at viewed
    · obtain ⟨_, _, final⟩ := Check.of_bind viewed
      cases final
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact op_scoped checked
    · cases viewed
      refine stepsTyped_single ?_ trivial
      rw [StepScoped]
      exact op_scoped checked
  | .coin verifier type, allowed, indices, context, node, typed, names, steps, after,
      viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, formed, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    cases viewed
    refine stepsTyped_single ?_ (by split <;> trivial)
    split <;> (rw [StepScoped]; exact TypeScoped.of_scopes (demand_ok formed))
  | .tell check naturals arguments, allowed, indices, context, node, typed, names, steps,
      after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, called, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    obtain ⟨_, _, final⟩ := Check.of_bind viewed
    cases final
    refine stepsTyped_single ?_ trivial
    rw [StepScoped]
    exact call_scoped called
  | .branch roles form subject results arms, allowed, indices, context, node, typed, names,
      steps, after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    split at typed
    · obtain ⟨payloads, _, typed⟩ := Check.of_bind typed
      obtain ⟨blocks, armsTyped, final⟩ := Check.of_bind typed
      cases final
      simp only [LayoutNode.view] at viewed
      split at viewed
      · obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
        obtain ⟨mine, armsViewed, final⟩ := Check.of_bind viewed
        cases final
        have below := checkArms_typed d has arms payloads roles indices results context blocks
          armsTyped _ _ mine armsViewed
        refine stepsTyped_single ?_ below.2
        rw [StepScoped]
        exact below.1
      · cases viewed
        exact stepsTyped_nil
    · obtain ⟨_, wrong, _⟩ := Check.of_bind typed
      cases wrong
  | .loop bound carried over (.mk body positions), allowed, indices, context, node, typed,
      names, steps, after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨inner, entered, typed⟩ := Check.of_bind typed
    obtain ⟨⟨nodes, last⟩, bodyTyped, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
    obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
    obtain ⟨block, blockViewed, final⟩ := Check.of_bind viewed
    cases final
    obtain ⟨mine, _, _, bodyViewed, rfl⟩ := blockView_ok blockViewed
    have below := checkSteps_typed d has body .everyone (indices + 2) inner nodes last bodyTyped
      _ mine _ bodyViewed
    refine stepsTyped_single ?_ below.2
    rw [StepScoped]
    exact ⟨enterLoop_scoped entered, below.1⟩
  | .invoke protocol naturals roles claim witnesses output results transcript, allowed,
      indices, context, node, typed, names, steps, after, viewed => by
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, invoked, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutNode.view] at viewed
    obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
    obtain ⟨_, _, final⟩ := Check.of_bind viewed
    cases final
    refine stepsTyped_single ?_ ⟨rfl, invoke_reads invoked⟩
    rw [StepScoped]
    exact invoke_scoped invoked
termination_by structural step => step

/-- The same of the local steps of typed steps. -/
theorem checkSteps_typed (d : Description) (has : Nat → Bool) : (steps : List Step) →
    ∀ (allowed : Holders) (indices : Nat) (context : List Bound) (nodes : List LayoutNode)
      (last : List Bound),
      Joint.checkSteps d allowed indices steps context = .ok (nodes, last) →
      ∀ (names : GroupLevels) (mine : List Local) (after : GroupLevels),
        LayoutNode.views has nodes names = .ok (mine, after) → StepsTyped d has mine indices
  | [], allowed, indices, context, nodes, last, typed, names, mine, after, viewed => by
    simp only [Joint.checkSteps, pure, Except.pure] at typed
    cases typed
    simp only [LayoutNode.views, pure, Except.pure] at viewed
    cases viewed
    exact stepsTyped_nil
  | step :: rest, allowed, indices, context, nodes, last, typed, names, mine, after, viewed => by
    simp only [Joint.checkSteps] at typed
    obtain ⟨node, stepTyped, typed⟩ := Check.of_bind typed
    obtain ⟨⟨others, final⟩, restTyped, done⟩ := Check.of_bind typed
    cases done
    simp only [LayoutNode.views] at viewed
    obtain ⟨⟨first, middle⟩, firstViewed, viewed⟩ := Check.of_bind viewed
    obtain ⟨⟨later, stand⟩, restViewed, done⟩ := Check.of_bind viewed
    cases done
    exact stepsTyped_append
      (checkStep_typed d has step allowed indices context node stepTyped names first middle
        firstViewed)
      (checkSteps_typed d has rest allowed indices _ others final restTyped middle later stand
        restViewed)
termination_by structural steps => steps

/-- The same of the local arms of typed arms. -/
theorem checkArms_typed (d : Description) (has : Nat → Bool) : (arms : List Protocol) →
    ∀ (payloads : List (Option Ty)) (roles : Holders) (indices : Nat) (results : List Bound)
      (context : List Bound) (blocks : List LayoutBlock),
      Joint.checkArms d roles indices results context arms payloads = .ok blocks →
      ∀ (marks : List Bool) (names : GroupLevels) (mine : List LocalBlock),
        LayoutBlock.views has marks names blocks = .ok mine →
          ArmsScoped d.place mine indices ∧ ArmsRead d has mine
  | [], [], roles, indices, results, context, blocks, typed, marks, names, mine, viewed => by
    simp only [Joint.checkArms, pure, Except.pure] at typed
    cases typed
    simp only [LayoutBlock.views, pure, Except.pure] at viewed
    cases viewed
    rw [ArmsScoped]
    exact ⟨trivial, trivial⟩
  | [], _ :: _, roles, indices, results, context, blocks, typed, _, _, _, _ => by
    simp only [Joint.checkArms] at typed
    cases typed
  | .mk _ _ :: _, [], roles, indices, results, context, blocks, typed, _, _, _, _ => by
    simp only [Joint.checkArms] at typed
    cases typed
  | .mk body positions :: rest, payload :: payloads, roles, indices, results, context, blocks,
      typed, marks, names, mine, viewed => by
    simp only [Joint.checkArms] at typed
    obtain ⟨⟨nodes, last⟩, bodyTyped, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨others, restTyped, final⟩ := Check.of_bind typed
    cases final
    simp only [LayoutBlock.views] at viewed
    obtain ⟨block, blockViewed, viewed⟩ := Check.of_bind viewed
    obtain ⟨later, restViewed, final⟩ := Check.of_bind viewed
    cases final
    obtain ⟨steps, _, _, bodyViewed, rfl⟩ := blockView_ok blockViewed
    have here := checkSteps_typed d has body roles indices _ nodes last bodyTyped names steps _
      bodyViewed
    have later := checkArms_typed d has rest payloads roles indices results context others
      restTyped marks names later restViewed
    rw [ArmsScoped]
    exact ⟨⟨here.1, later.1⟩, here.2, later.2⟩
termination_by structural arms => arms

end

/-- The body of the layout of a typed description: the nodes of its typed steps. -/
theorem layout_body {d : Description} {layout : Layout} (typed : d.layout = .ok layout) :
    ∃ steps start nodes last positions,
      Joint.checkSteps d .everyone 0 steps start = .ok (nodes, last) ∧
        layout.body = .mk nodes positions := by
  unfold Description.layout at typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  dsimp only at typed
  split at typed
  obtain ⟨⟨nodes, last⟩, stepsTyped, typed⟩ := Check.of_bind typed
  dsimp only at typed
  split at typed
  · cases typed
  · obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, final⟩ := Check.of_bind typed
    cases final
    exact ⟨_, _, nodes, last, _, stepsTyped, rfl⟩

/-- The view of a group of a typed description is so. -/
theorem view_typed {d : Description} {group : List Nat} {view : View}
    (viewed : d.view group = .ok view) :
    StepsTyped d group.contains view.body.steps 0 := by
  unfold Description.view at viewed
  obtain ⟨layout, typed, viewed⟩ := Check.of_bind viewed
  cases laidOut : d.layout with
  | error _ => rw [laidOut] at typed; cases typed
  | ok found =>
    rw [laidOut] at typed
    cases typed
    obtain ⟨steps, start, nodes, last, positions, stepsTyped, body⟩ := layout_body laidOut
    unfold Layout.view at viewed
    obtain ⟨block, blockViewed, rfl⟩ := Except.map_eq_ok.mp viewed
    rw [body] at blockViewed
    obtain ⟨mine, _, _, bodyViewed, rfl⟩ := blockView_ok blockViewed
    exact checkSteps_typed d group.contains steps .everyone 0 start nodes last stepsTyped _ mine
      _ bodyViewed

/-- **The view of a group of a typed description is written over the description's naturals
and slots.** -/
theorem view_scoped {d : Description} {group : List Nat} {view : View}
    (viewed : d.view group = .ok view) : StepsScoped d.place view.body.steps 0 :=
  (view_typed viewed).1

/-- **The view of a group of a typed description** calls no slot with an operation in a shared
step, and gives each child that it calls as many naturals as the child has. -/
theorem view_reads {d : Description} {group : List Nat} {view : View}
    (viewed : d.view group = .ok view) : StepsRead d group.contains view.body.steps :=
  (view_typed viewed).2

end

end Demonstrandum.Source
