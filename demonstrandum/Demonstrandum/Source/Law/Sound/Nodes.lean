module

public import Demonstrandum.Source.Law.Sound
import Demonstrandum.Semantics.Types.Size

/-!
# What the joint meaning of nodes owes, node by node

The rules of `Whole.Sound` are about wholes. These are the same rules at the nodes of a typed
layout: for a list of nodes, a told check, a shared computation, a loop and a call. Each asks the
shape of the node and what the node's meaning computes at the site as equations, which hold by `rfl`
at a description. What is left are the relations between the nodes and the implications among them.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}
  [∀ type, SampleableType (CoinOf I type)]

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A whole that ends at once reaches that end alone. -/
theorem done_of_advance {Transcript : Type} {told reached : Transcript}
    {path : Path Message (CoinTypeOf vocabulary) (CoinOf I)}
    (ends : (Hearing.done told : Hearing Message (CoinTypeOf vocabulary) (CoinOf I)
      Transcript).advance path = some (.done reached)) : reached = told := by
  cases path with
  | nil => cases ends; rfl
  | cons step rest => cases step <;> simp [Hearing.advance] at ends

/-- **Nothing more**: what holds after is owed before. -/
theorem Whole.Sound.none (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (indices : List Nat) (after : Scope I Kept → Prop) :
    (meaningAll site children [] indices).Sound after after 0 :=
  Whole.Sound.ofEnds fun scope path told reached _ held => by
    have same := done_of_advance (show (Hearing.done (⟨scope, True, []⟩ : Told I Kept)).advance
      path = some (.done told) from reached)
    rw [same] at held
    exact held

/-- **A node and the nodes after it**: the errors add. -/
theorem Whole.Sound.cons {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {node : LayoutNode} {rest : List LayoutNode} {indices : List Nat}
    {before middle after : Scope I Kept → Prop} {former latter : ENNReal}
    (first : (meaning site children node indices).Sound before middle former)
    (others : (meaningAll site children rest indices).Sound middle after latter) :
    (meaningAll site children (node :: rest) indices).Sound before after (former + latter) :=
  Whole.Sound.andThen first others

/-- **The same with one bound**, where the nodes after never start at a coin. -/
theorem Whole.Sound.consSame {site : Site I Inner Message Kept}
    {children : Children I Message Kept} {node : LayoutNode} {rest : List LayoutNode}
    {indices : List Nat} {before middle after : Scope I Kept → Prop} {largest : ENNReal}
    (first : (meaning site children node indices).Sound before middle largest)
    (others : (meaningAll site children rest indices).Sound middle after largest)
    (start : ∀ scope, (meaningAll site children rest indices scope).atCoin = false) :
    (meaningAll site children (node :: rest) indices).Sound before after largest :=
  Whole.Sound.andThenSame first others start

/-- A larger bound. -/
theorem Whole.Sound.within {whole : Whole I Message Kept} {before after : Scope I Kept → Prop}
    {largest larger : ENNReal} (sound : whole.Sound before after largest)
    (above : largest ≤ larger) : whole.Sound before after larger :=
  fun scope => (sound scope).weaken id (fun _ won => won) above

/-- **A told check**: what holds after, with the check, gives what is owed before. -/
theorem Whole.Sound.tell {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {node : LayoutNode} {indices : List Nat} {check : Nat} {naturals : List Size}
    {arguments : List Nat} {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock}
    (shape : node = .node (.tell check naturals arguments) binds wire blocks)
    {before after : Scope I Kept → Prop}
    (settles : ∀ scope : Scope I Kept, judgedBy I (site.keeping.answers scope.2)
        (callMeaning site.bench.environment site.bench.naturals indices scope.1 check naturals
          arguments >>= checked) = pure () → after scope → before scope) :
    (meaning site children node indices).Sound before after 0 := by
  subst shape
  refine Whole.Sound.ofEnds fun scope path told reached holds held => ?_
  have same := done_of_advance (show (Hearing.done (⟨scope, _, []⟩ : Told I Kept)).advance path =
    some (.done told) from reached)
  subst same
  exact settles scope holds held

/-- **A shared computation**: what holds after, at the value computed, is owed before. -/
theorem Whole.Sound.shared {site : Site I Inner Message Kept}
    {children : Children I Message Kept} {node : LayoutNode} {indices : List Nat}
    {action : Action} {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock}
    (shape : node = .node (.shared action) binds wire blocks)
    {before after : Scope I Kept → Prop}
    (settles : ∀ (scope : Scope I Kept) (value : Val I.carrier),
      (judgedBy I (site.keeping.answers scope.2)
        (actionMeaning site.bench indices scope.1 action)).run.join = some value →
        after (value :: scope.1, scope.2) → before scope) :
    (meaning site children node indices).Sound before after 0 := by
  subst shape
  refine Whole.Sound.ofEnds fun scope path told reached _ held => ?_
  have reached : (sharedWhole (fun scope : Scope I Kept =>
      (judgedBy I (site.keeping.answers scope.2)
        (actionMeaning site.bench indices scope.1 action)).run.join) scope).advance path =
      some (.done told) := reached
  unfold sharedWhole at reached
  beta_reduce at reached
  cases computed : (judgedBy I (site.keeping.answers scope.2)
      (actionMeaning site.bench indices scope.1 action)).run.join with
  | none =>
    rw [computed] at reached
    cases path with
    | nil => cases reached
    | cons step rest => cases step <;> simp [givenHearing, Hearing.advance] at reached
  | some value =>
    rw [computed] at reached
    have same := done_of_advance (show (Hearing.done (⟨(value :: scope.1, scope.2), True, []⟩ :
      Told I Kept)).advance path = some (.done told) from reached)
    subst same
    exact settles scope value computed held

/-- **A loop**: one relation kept through the rounds below the count, at the bound of one round
where no round starts at a coin. -/
theorem Whole.Sound.loop {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {node : LayoutNode} {indices : List Nat} {bound : Size} {carried : List Carried}
    {over : List Nat} {inner : Protocol} {binds : List Bound} {wire : List Ty}
    {body : LayoutBlock} {count : Nat}
    (shape : node = .node (.loop bound carried over inner) binds wire [body])
    (counted : sized site.bench.naturals indices bound = .ok count)
    {before after : Scope I Kept → Prop} {largest : ENNReal}
    (kept : Scope I Kept → Nat → Scope I Kept → Prop)
    (each : ∀ scope round state, round < count →
      Owes (meaningBlock site children body (round :: (count - round - 1) :: indices)
          (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2))
        (fun told => told.holds ∧
          kept scope (round + 1) ((valuesAt told.scope.1 (yields body)).getD [], told.scope.2))
        (kept scope round state) largest)
    (start : ∀ round scope, round < count →
      (meaningBlock site children body (round :: (count - round - 1) :: indices) scope).atCoin =
        false)
    (enters : ∀ scope : Scope I Kept,
      kept scope 0 ((valuesAt scope.1 (carried.map (·.initial))).getD [], scope.2) → before scope)
    (leaves : ∀ scope (last : Scope I Kept) (fields : List (Val I.carrier)),
      after (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        kept scope count last) :
    (meaning site children node indices).Sound before after largest := by
  subst shape
  rw [meaning]
  · exact Whole.Sound.rounds kept each start enters leaves
  · exact counted

/-- **A call**, from an export of what is called that may be chosen at the scope. -/
theorem Whole.Sound.invoke {site : Site I Inner Message Kept}
    {children : Children I Message Kept} {node : LayoutNode} {indices : List Nat}
    {protocol : Nat} {naturals : List Size} {players : List Nat} {claimAt : Nat}
    {witnesses : List Nat} {output : Ty} {results : List Ty} {transcript : Ty}
    {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock} {given : List Nat}
    {child : Child I Message Kept} {played : List Bool}
    (shape : node = .node (.invoke protocol naturals players claimAt witnesses output results
      transcript) binds wire blocks)
    (sizes : naturals.mapM (sized site.bench.naturals indices) = .ok given)
    (found : children protocol given = some (child, played))
    {before after : Scope I Kept → Prop} {largest : ENNReal}
    {valid holds : Scope I Kept → Val I.carrier × Kept → Prop}
    (evidence : ∀ scope : Scope I Kept, Export child (fun claim (_ : Unit) => valid scope claim)
      (fun output (_ : Unit) => holds scope output))
    (below : ∀ scope claim path, (evidence scope).error claim path ≤ largest)
    (selected : ∀ claim, Selecting child (fun packet => (outputOf packet.1, packet.2)) claim)
    (enters : ∀ scope claim, scope.1[claimAt]? = some claim → valid scope (claim, scope.2) →
      before scope)
    (leaves : ∀ scope claim packet, scope.1[claimAt]? = some claim →
      after (calledScope played scope packet) → holds scope (outputOf packet.1, packet.2)) :
    (meaning site children node indices).Sound before after largest := by
  subst shape
  simp only [meaning, sizes, found]
  exact Whole.Sound.calledExport evidence below selected enters leaves

/-! ## Sizes at the public naturals -/

/-- A size that is a public natural has its value. -/
theorem sized_parameter {naturals indices : List Nat} {position value : Nat}
    (found : naturals[position]? = some value) :
    sized naturals indices (Size.parameter position) = .ok value := by
  obtain ⟨within, same⟩ := List.getElem?_eq_some_iff.mp found
  simp [sized_eq, Size.wellScoped_parameter, Size.eval_parameter, within, same]

/-- One size. -/
theorem sizes_one {naturals indices : List Nat} {size : Size} {value : Nat}
    (found : sized naturals indices size = .ok value) :
    [size].mapM (sized naturals indices) = .ok [value] := by
  simp [found]

/-! ## Where the meaning of nodes starts

A bound of one part serves a sequence where the parts after the first start at no coin. -/

omit [∀ type, SampleableType (CoinOf I type)] in
/-- One whole after another starts at no coin where neither does. -/
theorem atCoin_andThen {first second : Whole I Message Kept}
    (former : ∀ scope, (first scope).atCoin = false)
    (latter : ∀ scope, (second scope).atCoin = false) :
    ∀ scope, ((first.andThen second) scope).atCoin = false := fun scope => by
  have starts := former scope
  unfold Whole.andThen
  generalize first scope = hearing at starts ⊢
  cases hearing with
  | done told => exact (Hearing.atCoin_map _ _).trans (latter _)
  | reject => rfl
  | hear next => rfl
  | coin type next => cases starts

omit [∀ type, SampleableType (CoinOf I type)] in
theorem atCoin_none (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (indices : List Nat) : ∀ scope, (meaningAll site children [] indices scope).atCoin = false :=
  fun _ => rfl

omit [∀ type, SampleableType (CoinOf I type)] in
theorem atCoin_cons {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {node : LayoutNode} {rest : List LayoutNode} {indices : List Nat}
    (first : ∀ scope, (meaning site children node indices scope).atCoin = false)
    (others : ∀ scope, (meaningAll site children rest indices scope).atCoin = false) :
    ∀ scope, (meaningAll site children (node :: rest) indices scope).atCoin = false :=
  atCoin_andThen first others

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A told check starts at no coin. -/
theorem atCoin_tell {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {node : LayoutNode} {indices : List Nat} {check : Nat} {naturals : List Size}
    {arguments : List Nat} {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock}
    (shape : node = .node (.tell check naturals arguments) binds wire blocks) :
    ∀ scope, (meaning site children node indices scope).atCoin = false := by
  subst shape
  exact fun _ => rfl

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A shared computation starts at no coin. -/
theorem atCoin_shared {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {node : LayoutNode} {indices : List Nat} {action : Action} {binds : List Bound}
    {wire : List Ty} {blocks : List LayoutBlock}
    (shape : node = .node (.shared action) binds wire blocks) :
    ∀ scope, (meaning site children node indices scope).atCoin = false := by
  subst shape
  intro scope
  have same : meaning site children (.node (.shared action) binds wire blocks) indices scope =
      givenHearing (((judgedBy I (site.keeping.answers scope.2)
        (actionMeaning site.bench indices scope.1 action)).run.join).map
          fun value => (⟨(value :: scope.1, scope.2), True, []⟩ : Told I Kept)) := rfl
  rw [same]
  cases (judgedBy I (site.keeping.answers scope.2)
    (actionMeaning site.bench indices scope.1 action)).run.join <;> rfl

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A call starts at no coin where what is called does not. -/
theorem atCoin_invoke {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {node : LayoutNode} {indices : List Nat} {protocol : Nat} {naturals : List Size}
    {players : List Nat} {claimAt : Nat} {witnesses : List Nat} {output : Ty}
    {results : List Ty} {transcript : Ty} {binds : List Bound} {wire : List Ty}
    {blocks : List LayoutBlock} {given : List Nat} {child : Child I Message Kept}
    {played : List Bool}
    (shape : node = .node (.invoke protocol naturals players claimAt witnesses output results
      transcript) binds wire blocks)
    (sizes : naturals.mapM (sized site.bench.naturals indices) = .ok given)
    (found : children protocol given = some (child, played))
    (hears : ∀ claim, (child.hearing claim).atCoin = false) :
    ∀ scope, (meaning site children node indices scope).atCoin = false := by
  subst shape
  simp only [meaning, sizes, found]
  intro scope
  unfold Whole.called
  split
  · rfl
  · rw [Hearing.atCoin_map]
    exact hears _

/-- **The nodes of a block.** -/
theorem Whole.Sound.block {site : Site I Inner Message Kept}
    {children : Children I Message Kept} {body : LayoutBlock} {nodes : List LayoutNode}
    {results indices : List Nat} (shape : body = .mk nodes results)
    {before after : Scope I Kept → Prop} {largest : ENNReal}
    (sound : (meaningAll site children nodes indices).Sound before after largest) :
    (meaningBlock site children body indices).Sound before after largest := by
  subst shape
  rw [meaningBlock]
  exact sound

omit [∀ type, SampleableType (CoinOf I type)] in
theorem atCoin_block {site : Site I Inner Message Kept} {children : Children I Message Kept}
    {body : LayoutBlock} {nodes : List LayoutNode} {results indices : List Nat}
    (shape : body = .mk nodes results)
    (starts : ∀ scope, (meaningAll site children nodes indices scope).atCoin = false) :
    ∀ scope, (meaningBlock site children body indices scope).atCoin = false := by
  subst shape
  rw [meaningBlock]
  exact starts

end

end Demonstrandum.Source.Law
