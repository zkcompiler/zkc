module

public import Demonstrandum.Source.Follows.Root
public import Demonstrandum.Source.Program.Typed
public import Demonstrandum.Bridge.Program.Instance
public import Demonstrandum.Bridge.Program.Queries

/-!
# The steps of a checked description stand

A step of a run that hears a value or draws a coin stands at a node of its type, or the run ends
there with a fault (`nodeAt`). This module reads from the check of a description that each such
step stands, at every size.

The joint check never sees the operation that a hearer performs. It checks a value where the
role that says it does (`send`), and the hearer's code receives it (`receive`): another key, with
no argument. What a node asks is only that the type is of the class of the operation's type
parameter, which is what the static rules of a use say, and the two operations have the same
type parameter. So the rules that the check asked of the one are the rules of the other
(`StepGrounded`, `view_grounded`), as they are for a coin drawn and the coin that a role outside
the draw is given.

Those rules are on the written type. At an environment that fits the place of the description
they give the node at every size (`nodeAt_of_grounded`), and the place of a run and the bench of
a decision of a checked description are such environments (`fits_root`).

A committed message is the same with a kind in the place of the core. The check saw the operation
that sends it, and the hearer performs the one that receives it, at the same static arguments. The
operations of a kind are admitted together, so the one stands where the other does
(`nodeAt_of_sent`), and its reply is a handle of the label of the message.

The same reading gives what a told check may perform: the check of a description asked that the
interface of its slot is inside the interface of the decision, and the view of every group has the
check at that slot. What a step reads of a description says the same of a computation of everyone
(`Demonstrandum.Source.StepReads`).
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

/-- **A type is one that an operation takes**, by the rules that the check of a use asks of its
static arguments, for an operation with one type parameter and no natural. -/
def TypeGrounded (source : Place) (indices : Nat) (statics : OperationStatics) (type : Ty) :
    Prop :=
  ∀ rule ∈ source.staticRules indices statics.signature ⟨[], [type]⟩, rule.1 = true

/-- **A step that hears a value or draws a coin is of a type that its operation takes, and a told
check is of a slot that performs no more than the decision may.** The count of a loop is in scope,
and the coins that a group is given in its rounds are of such types too, under the two public
naturals of a round. Of the other steps it says nothing. -/
def StepGrounded (d : Description) (indices : Nat) : Local → Prop
  | .hear type => TypeGrounded d.place indices Core.receive.statics type
  | .draw type | .given type => TypeGrounded d.place indices Core.coin.statics type
  | .check slot _ _ => ∃ declared, d.slots[slot]? = some declared ∧
      declared.interface.inside d.signature.decisionInterface = true
  | .loop count _ _ (.mk round _) => d.place.sizes indices count = true ∧
      ∀ type, .given type ∈ round → TypeGrounded d.place (indices + 2) Core.coin.statics type
  | _ => True

/-- The node of an operation of the core with one type parameter and no argument, at a ground
type that it admits. -/
def coreNode {v : Vocabulary} {I : Interpretation v} (declaration : OperationDecl)
    (bare : declaration.parameters = []) (type : GroundTy)
    (admitted : admits v declaration [] [type] = true) : Operation I :=
  ⟨declaration, [], [type], admitted, by rw [bare]; exact ()⟩

end

public section

/-! ## What the check says of a step -/

/-- What a rule asks holds where the rules hold, whatever it would refuse with. -/
theorem holds_of_rules {rules : List (Bool × CheckError)} (all : ∀ rule ∈ rules, rule.1 = true)
    {asked : Bool} (member : asked ∈ rules.map Prod.fst) : asked = true := by
  obtain ⟨rule, inside, rfl⟩ := List.mem_map.mp member
  exact all rule inside

/-- The static rules of an operation that passes its check hold. -/
theorem rules_of_op {source : Place} {allowed : Interface} {indices : Nat} {context : List Ty}
    {type : Ty} {key : OperationKey} {statics : StaticArgs} {arguments : List Nat}
    {declaration : OperationDecl}
    (found : source.vocabulary.operationInScope? key = some declaration)
    (passed : source.checkStatement allowed indices context (.op type key statics arguments) =
      .ok ()) :
    ∀ rule ∈ source.staticRules indices declaration.statics.signature statics, rule.1 = true := by
  simp only [Place.checkStatement, found] at passed
  exact fun rule member => holds_of_firstRefused _ passed rule
    (List.mem_append_left _ (List.mem_append_right _ member))

/-- The static naturals of an operation that passes its check are in scope. -/
theorem sizes_of_op {source : Place} {allowed : Interface} {indices : Nat} {context : List Ty}
    {type : Ty} {key : OperationKey} {statics : StaticArgs} {arguments : List Nat}
    (passed : source.checkStatement allowed indices context (.op type key statics arguments) =
      .ok ()) : statics.naturals.all (source.sizes indices) = true := by
  have rules := passed
  simp only [Place.checkStatement] at rules
  split at rules
  · exact nomatch rules
  rename_i declaration found
  exact holds_of_rules (rules_of_op found passed) (by simp [Place.staticRules])

/-- The local steps of a node hear a value only where the step of the node says it, draw a
coin, or are given one, only where the step draws it, check only where the step tells the
check, and loop only where the step does. -/
theorem nodeView_origin (has : Nat → Bool) (step : Step) (binds : List Bound) (wire : List Ty)
    (blocks : List LayoutBlock) (names : GroupLevels) (steps : List Local) (after : GroupLevels)
    (viewed : (LayoutNode.node step binds wire blocks).view has names = .ok (steps, after)) :
    ∀ mine ∈ steps,
      (∀ type, mine = .hear type → ∃ sender value, step = .send sender type value) ∧
      (∀ type, mine = .draw type ∨ mine = .given type → ∃ verifier, step = .coin verifier type) ∧
      (∀ slot naturals arguments, mine = .check slot naturals arguments →
        ∃ joint, step = .tell slot naturals joint) ∧
      ∀ count held read round, mine = .loop count held read round →
        ∃ bound carried over body, step = .loop bound carried over body := by
  cases step
  case loop =>
    rcases blocks with _ | ⟨_, _ | _⟩ <;> simp only [LayoutNode.view] at viewed <;>
      repeat (obtain ⟨_, _, viewed⟩ := Check.of_bind viewed)
    all_goals cases viewed
    simp
  all_goals
    simp only [LayoutNode.view] at viewed
    (repeat' split at viewed) <;>
      (repeat (obtain ⟨_, _, viewed⟩ := Check.of_bind viewed)) <;> cases viewed <;> simp

/-- The node of a checked step is a node of that step. -/
theorem checkStep_step {d : Description} {allowed : Holders} {indices : Nat} {step : Step}
    {context : List Bound} {node : LayoutNode}
    (typed : Joint.checkStep d allowed indices step context = .ok node) :
    ∃ binds wire blocks, node = .node step binds wire blocks := by
  cases step
  case loop bound carried over body =>
    cases body
    simp only [Joint.checkStep] at typed
    repeat (obtain ⟨_, _, typed⟩ := Check.of_bind typed)
    cases typed
    exact ⟨_, _, _, rfl⟩
  case branch =>
    simp only [Joint.checkStep] at typed
    repeat (obtain ⟨_, _, typed⟩ := Check.of_bind typed)
    split at typed <;>
      · repeat (obtain ⟨_, _, typed⟩ := Check.of_bind typed)
        cases typed
        exact ⟨_, _, _, rfl⟩
  all_goals
    simp only [Joint.checkStep] at typed
    repeat (obtain ⟨_, _, typed⟩ := Check.of_bind typed)
    cases typed
    exact ⟨_, _, _, rfl⟩

/-- **The coins of a checked step are of types that a coin takes**, those that a group draws and
those that it is given. -/
theorem checkStep_coins {d : Description} {has : Nat → Bool} {step : Step} {allowed : Holders}
    {indices : Nat} {context : List Bound} {node : LayoutNode}
    (typed : Joint.checkStep d allowed indices step context = .ok node)
    {names : GroupLevels} {steps : List Local} {after : GroupLevels}
    (viewed : node.view has names = .ok (steps, after)) {mine : Local} (member : mine ∈ steps)
    {type : Ty} (isCoin : mine = .draw type ∨ mine = .given type) :
    TypeGrounded d.place indices Core.coin.statics type := by
  obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
  obtain ⟨verifier, rfl⟩ := (nodeView_origin has step binds wire blocks names steps after viewed
    mine member).2.1 type isCoin
  simp only [Joint.checkStep] at typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨_, _, typed⟩ := Check.of_bind typed
  obtain ⟨_, checked, _⟩ := Check.of_bind typed
  exact rules_of_op (declaration := Core.coin) rfl checked

/-- The coins of checked steps are of types that a coin takes. -/
theorem checkSteps_coins {d : Description} {has : Nat → Bool} {allowed : Holders}
    {indices : Nat} : (joint : List Step) → ∀ {context : List Bound} {nodes : List LayoutNode}
      {last : List Bound}, Joint.checkSteps d allowed indices joint context = .ok (nodes, last) →
      ∀ {names : GroupLevels} {steps : List Local} {after : GroupLevels},
        LayoutNode.views has nodes names = .ok (steps, after) →
        ∀ mine ∈ steps, ∀ type, mine = .draw type ∨ mine = .given type →
          TypeGrounded d.place indices Core.coin.statics type
  | [], _, _, _, typed, _, _, _, viewed => by
    cases typed
    cases viewed
    exact fun _ absent => nomatch absent
  | step :: rest, _, _, _, typed, _, _, _, viewed => by
    simp only [Joint.checkSteps] at typed
    obtain ⟨node, here, typed⟩ := Check.of_bind typed
    obtain ⟨⟨others, final⟩, later, typed⟩ := Check.of_bind typed
    cases typed
    simp only [LayoutNode.views] at viewed
    obtain ⟨⟨first, middle⟩, viewedHere, viewed⟩ := Check.of_bind viewed
    obtain ⟨⟨second, lastNames⟩, viewedLater, viewed⟩ := Check.of_bind viewed
    cases viewed
    intro mine member type isCoin
    rcases List.mem_append.mp member with inside | inside
    · exact checkStep_coins here viewedHere inside isCoin
    · exact checkSteps_coins rest later viewedLater mine inside type isCoin

/-- **The local steps of a checked step are grounded**, in the view of every group. A value said
is checked where it is sent, and the rules of what receives it are the same. -/
theorem checkStep_grounded (d : Description) (has : Nat → Bool) (step : Step)
    (allowed : Holders) (indices : Nat) (context : List Bound) (node : LayoutNode)
    (typed : Joint.checkStep d allowed indices step context = .ok node)
    (names : GroupLevels) (steps : List Local) (after : GroupLevels)
    (viewed : node.view has names = .ok (steps, after)) :
    ∀ mine ∈ steps, StepGrounded d indices mine := by
  intro mine member
  have coins {type : Ty} := checkStep_coins (type := type) typed viewed member
  obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
  obtain ⟨heard, -, told, looped⟩ := nodeView_origin has step binds wire blocks names steps after
    viewed mine member
  cases mine with
  | hear type =>
    obtain ⟨sender, value, rfl⟩ := heard type rfl
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, _⟩ := Check.of_bind typed
    exact rules_of_op (declaration := Core.send) rfl checked
  | draw type => exact coins (.inl rfl)
  | given type => exact coins (.inr rfl)
  | check slot naturals arguments =>
    obtain ⟨joint, rfl⟩ := told slot naturals arguments rfl
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, checked, _⟩ := Check.of_bind typed
    exact Effects.slot checked
  | loop count held read round =>
    obtain ⟨bound, carried, over, ⟨body, positions⟩, rfl⟩ := looped count held read round rfl
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨inner, entered, typed⟩ := Check.of_bind typed
    obtain ⟨⟨nodes, last⟩, bodyTyped, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    obtain ⟨_, _, typed⟩ := Check.of_bind typed
    cases typed
    simp only [LayoutNode.view] at viewed
    obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
    obtain ⟨_, _, viewed⟩ := Check.of_bind viewed
    obtain ⟨block, blockViewed, viewed⟩ := Check.of_bind viewed
    cases viewed
    cases List.mem_singleton.mp member
    obtain ⟨round, _, _, bodyViewed, rfl⟩ := blockView_ok blockViewed
    refine ⟨?_, fun type given =>
      checkSteps_coins body bodyTyped bodyViewed _ given type (.inr rfl)⟩
    unfold Joint.enterLoop at entered
    obtain ⟨_, counted, _⟩ := Check.of_bind entered
    exact demand_ok counted
  | _ => trivial

/-- The local steps of checked steps are grounded, in the view of every group. -/
theorem checkSteps_grounded (d : Description) (has : Nat → Bool) (allowed : Holders)
    (indices : Nat) : (joint : List Step) → ∀ (context : List Bound) (nodes : List LayoutNode)
      (last : List Bound), Joint.checkSteps d allowed indices joint context = .ok (nodes, last) →
      ∀ (names : GroupLevels) (steps : List Local) (after : GroupLevels),
        LayoutNode.views has nodes names = .ok (steps, after) →
        ∀ mine ∈ steps, StepGrounded d indices mine
  | [], context, nodes, last, typed, names, steps, after, viewed => by
    cases typed
    cases viewed
    exact fun _ absent => nomatch absent
  | step :: rest, context, nodes, last, typed, names, steps, after, viewed => by
    simp only [Joint.checkSteps] at typed
    obtain ⟨node, here, typed⟩ := Check.of_bind typed
    obtain ⟨⟨others, final⟩, later, typed⟩ := Check.of_bind typed
    cases typed
    simp only [LayoutNode.views] at viewed
    obtain ⟨⟨first, middle⟩, viewedHere, viewed⟩ := Check.of_bind viewed
    obtain ⟨⟨second, lastNames⟩, viewedLater, viewed⟩ := Check.of_bind viewed
    cases viewed
    intro mine member
    rcases List.mem_append.mp member with inside | inside
    · exact checkStep_grounded d has step allowed indices context node here names _ _ viewedHere
        mine inside
    · exact checkSteps_grounded d has allowed indices rest _ _ _ later _ _ _ viewedLater mine inside

/-- **The steps of the view of a checked description are grounded**, whatever the group: the
verifiers' and that of no role alike. -/
theorem view_grounded {d : Description} {group : List Nat} {view : View}
    (viewed : d.view group = .ok view) :
    ∀ mine ∈ view.body.steps, StepGrounded d 0 mine := by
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
    exact checkSteps_grounded d group.contains .everyone 0 steps start nodes last stepsTyped _
      mine _ bodyViewed

/-! ## The node of a grounded step -/

variable {v : Vocabulary} {I : Interpretation v}

/-- **A grounded type gives the node at every size.** In an environment that fits a place, an
operation of the core with one type parameter and no argument stands at the value of a type that
the rules of the place let it take. -/
theorem nodeAt_of_grounded {source : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I source bindings environment naturals) (indices : List Nat)
    {declaration : OperationDecl} {type : Ty} {class_ : TypeClass}
    (found : v.operationInScope? declaration.key = some declaration)
    (single : declaration.statics = ⟨0, [class_]⟩) (bare : declaration.parameters = [])
    (grounded : TypeGrounded source indices.length declaration.statics type) :
    ∃ admitted, nodeAt (I := I) environment.families naturals indices declaration.key
      ⟨[], [type]⟩ =
        some (coreNode declaration bare (type.eval naturals environment.families indices)
          admitted) := by
  obtain ⟨key, statics, parameters, reply⟩ := declaration
  dsimp only at found single bare grounded ⊢
  subst single bare
  have typesAdmitted : admitsTypes v.coinType [class_]
      [type.eval naturals environment.families indices] = true := by
    have rule : (((OperationStatics.mk 0 [class_]).signature.families.zip [type]).all fun entry =>
        source.scopes (indices.length + entry.1.arity) entry.2 &&
          entry.1.bound.admitsWritten source.vocabulary.coinType source.classes entry.2) = true :=
      holds_of_rules grounded (by simp [Place.staticRules])
    exact admitsTypes_of_check I fits indices [class_] [type] rfl rule
  have admitted : admits v ⟨key, ⟨0, [class_]⟩, [], reply⟩ []
      [type.eval naturals environment.families indices] = true := by
    simp only [admits, Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨found, rfl⟩, typesAdmitted⟩,
      hasValue_reply _ (operationInScope?_inhabited I.checked found) typesAdmitted⟩
  refine ⟨admitted, ?_⟩
  obtain ⟨arguments, built⟩ := ofValues_of_admits I (values := []) found admitted rfl
  unfold nodeAt
  simp only [List.mapM_nil, List.map_cons, List.map_nil, pure_bind, built]
  rfl

/-- **The step that hears a committed message stands, at every size.** Where the check passed the
statement that sends a message of a kind, the receipt of the kind at the same static arguments is a
node: the operations of a kind are admitted together, and the receipt takes no argument. Its reply
is a handle of the kind at what the static arguments are there. -/
theorem nodeAt_of_sent {source : Place} {bindings : List (List OperationKey)}
    {environment : Environment I} {naturals : List Nat}
    (fits : Fits I source bindings environment naturals) (indices : List Nat)
    {allowed : Interface} {context : List Ty} {type : Ty} {kind : Key} {statics : StaticArgs}
    {arguments : List Nat}
    (sent : source.checkStatement allowed indices.length context
      (.op type (.ofKind kind .send) statics arguments) = .ok ()) :
    ∃ operation : Operation I,
      nodeAt (I := I) environment.families naturals indices (.ofKind kind .receive) statics =
        some operation ∧
      operation.declaration.key = .ofKind kind .receive ∧
      operation.reply = .handle kind (statics.naturals.map (·.eval naturals indices))
        (Ty.evalAll naturals environment.families indices statics.families) := by
  obtain ⟨declaration, whole, admitted⟩ := admits_of_check I fits sent
  have core (action : KindOperation) : v.operationInScope? (.ofKind kind action) =
      (v.kind? kind).map (·.operation action) := by
    have none : Core.vocabulary.operation? (.ofKind kind action) = none := rfl
    rw [Vocabulary.operationInScope?, none, Option.none_or]
    rfl
  rw [core, Option.map_eq_some_iff] at whole
  obtain ⟨found, here, rfl⟩ := whole
  have name := (find?_key KindDecl.key _ _ _ here).2
  have received := admits_kind I.checked (by rw [name]; exact here) admitted .receive
  obtain ⟨noArguments, built⟩ := ofValues_of_admits I (key := .ofKind kind .receive) (values := [])
    (by rw [core, here]; rfl) received rfl
  have sizes : statics.naturals.mapM (sized naturals indices) =
      .ok (statics.naturals.map (·.eval naturals indices)) := by
    refine mapM_sized_of_wellScoped _ _ _ ?_
    rw [fits.naturals]
    exact Place.wellScoped_of_sizesAll (sizes_of_op sent)
  have key : (found.operation .receive).key = .ofKind kind .receive := by rw [← name]; rfl
  refine ⟨⟨found.operation .receive, _, _, received, noArguments⟩, ?_, key, ?_⟩
  · unfold nodeAt
    simp only [sizes, bind, Except.bind, built]
  · rw [Ty.evalAll_eq_map]
    exact Operation.receive_shape (I := I) ⟨_, _, _, received, noArguments⟩ key

/-! ## The place of a run of a checked description -/

/-- The header of a typed description has the rules of a header, and installs no package. -/
theorem header_of_typed {d : Description} (typed : passed d.typed = true) :
    (∀ rule ∈ d.toHeader.rules, rule.1 = true) ∧ d.packages = [] := by
  have laidOut : d.typed = .ok () := ok_of_passed typed
  unfold Description.typed at laidOut
  obtain ⟨layout, laidOut, -⟩ := Except.map_eq_ok.mp laidOut
  unfold Description.layout at laidOut
  obtain ⟨_, _, laidOut⟩ := Check.of_bind laidOut
  obtain ⟨_, ruled, _⟩ := Check.of_bind laidOut
  have rules := holds_of_firstRefused _ ruled
  have none : d.packages = [] := List.isEmpty_iff.mp
    (holds_of_rules rules (by simp [Description.headerRules]))
  refine ⟨fun rule member => ?_, none⟩
  simp only [Header.rules, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl
  · exact holds_of_rules rules (by simp [Description.headerRules])
  · simp [none]

/-- **The environment of a run of a checked description fits its place**, at every size: what
the check asks of a step of the description holds where the step runs. -/
theorem fits_root {root : ResolvedDescription} (typed : typedTree v root = true)
    {sizes : List Nat} (sized : sizes.length = naturalsOf root) :
    ∃ bindings, Fits I root.source.place bindings (benchOf I root sizes).environment
      (benchOf I root sizes).naturals := by
  obtain ⟨d, own, families, bindings, slots, packages, protocols⟩ := root
  have counted : sizes.length = own + d.signature.naturals := sized
  simp only [typedTree, Bool.and_eq_true] at typed
  obtain ⟨⟨⟨⟨⟨⟨⟨holds, passes⟩, fitted⟩, slotsChecked⟩, packagesChecked⟩, -⟩, -⟩, -⟩ := typed
  obtain ⟨rules, none⟩ := header_of_typed passes
  simp only [Description.fits, Bool.and_eq_true] at fitted
  have taken : (sizes.take own).length = own := by simp [counted]
  have fits := fits_checked_instance (I := I) (header := d.toHeader) rules holds
    (own := sizes.take own) (by rw [taken]; exact fitted.1.1) slotsChecked packagesChecked
    (naturals := sizes.drop own) (count := d.signature.naturals) (by simp [counted])
  refine ⟨bindings, ?_⟩
  rw [none] at fits
  exact fits

/-- The place of a run of a group of a description and the bench of its decision have the same
environment and naturals, at sizes as many as it has. -/
theorem place_bench {root : ResolvedDescription} {sizes : List Nat}
    (sized : sizes.length = naturalsOf root) (group addresses : List Nat) :
    (placeOf I root group (sizes ++ addresses)).environment = (benchOf I root sizes).environment ∧
      (placeOf I root group (sizes ++ addresses)).naturals = (benchOf I root sizes).naturals := by
  obtain ⟨d, own, families, bindings, slots, packages, protocols⟩ := root
  have counted : sizes.length = own + d.signature.naturals := sized
  have taken : (sizes ++ addresses).take own = sizes.take own :=
    List.take_append_of_le_length (by omega)
  have dropped : ((sizes ++ addresses).drop own).take d.signature.naturals = sizes.drop own := by
    rw [List.drop_append_of_le_length (by omega)]
    exact List.take_left' (by simp [counted])
  exact ⟨by simp only [placeOf, benchOf, taken], dropped⟩

/-- **Every step of a checked description that hears a value or draws a coin stands, at every
size**: the step of the view of any group, at the place of a run of any group, is at the node of
its type there. For a value heard the check never saw this operation. It saw the value sent. -/
theorem steps_stand {root : ResolvedDescription} (typed : typedTree v root = true)
    {group : List Nat} {view : View} (viewed : root.source.view group = .ok view)
    {sizes : List Nat} (sized : sizes.length = naturalsOf root) :
    (∀ type, .hear type ∈ view.body.steps → ∃ admitted,
      nodeAt (I := I) (benchOf I root sizes).environment.families (benchOf I root sizes).naturals []
          Core.receive.key ⟨[], [type]⟩ =
        some (coreNode Core.receive rfl (type.eval (benchOf I root sizes).naturals
          (benchOf I root sizes).environment.families []) admitted)) ∧
    ∀ type, .draw type ∈ view.body.steps ∨ .given type ∈ view.body.steps → ∃ admitted,
      nodeAt (I := I) (benchOf I root sizes).environment.families (benchOf I root sizes).naturals []
          Core.coin.key ⟨[], [type]⟩ =
        some (coreNode Core.coin rfl (type.eval (benchOf I root sizes).naturals
          (benchOf I root sizes).environment.families []) admitted) := by
  obtain ⟨_, fits⟩ := fits_root (I := I) typed sized
  have grounded := view_grounded viewed
  refine ⟨fun type member => ?_, fun type member => ?_⟩
  · exact nodeAt_of_grounded fits [] (declaration := Core.receive) rfl rfl rfl
      (grounded _ member)
  · refine nodeAt_of_grounded fits [] (declaration := Core.coin) rfl rfl rfl ?_
    rcases member with member | member <;> exact grounded _ member

/-- **A loop of a checked description stands, at every size**: its count is in scope, and each coin
that a group is given in a round, whatever the two public naturals of the round are, is of a type
that a coin takes. -/
theorem loops_stand {root : ResolvedDescription} (typed : typedTree v root = true)
    {group : List Nat} {view : View} (viewed : root.source.view group = .ok view)
    {sizes : List Nat} (counted : sizes.length = naturalsOf root) {count : Size}
    {held : List (Ty × Nat)} {read : List Nat} {round : List Local} {yields : List Nat}
    (member : .loop count held read (.mk round yields) ∈ view.body.steps) :
    sized (benchOf I root sizes).naturals [] count =
        .ok (count.eval (benchOf I root sizes).naturals []) ∧
      ∀ type, .given type ∈ round → ∀ before after, admits v Core.coin []
        [type.eval (benchOf I root sizes).naturals (benchOf I root sizes).environment.families
          [before, after]] = true := by
  obtain ⟨_, fits⟩ := fits_root (I := I) typed counted
  obtain ⟨sizes, grounded⟩ := view_grounded viewed _ member
  refine ⟨sized_of_wellScoped _ _ _ ?_, fun type given before after => ?_⟩
  · rw [fits.naturals]
    exact Place.wellScoped_of_sizes sizes
  · exact (nodeAt_of_grounded fits [before, after] (declaration := Core.coin) rfl rfl rfl
      (grounded type given)).1

end

end Demonstrandum.Source
