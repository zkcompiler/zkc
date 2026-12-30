module

public import Demonstrandum.Source.Law.Inside.Linked
import Demonstrandum.Source.Round.Quiet
import Demonstrandum.Source.Round.Steps

/-!
# A description that also calls functions is inside its whole

The public steps of the description also have calls of functions: a computation of everyone that
calls a slot, beside the straight nodes, the calls of protocols and the loops that
`Whole.inside_linked` takes.

`callsQuiet`: the check of such a node, read off what fills the slots of the linked description: the
filler's interface has no key.
`follows_quiet_call`: such a node is followed at every list of indices and every scope, where the
fillers are checked code.
`checkStep_shared`: the check refuses no shared node that typing makes in a description of the
class.
`follows_body`: the body of a description whose nodes pass, from the scope that a claim starts, as
`Whole.inside_start` asks it.
`Whole.inside_quiet`: the interaction is inside the whole, with the hypotheses of
`Whole.inside_linked` and no other, and the wider check of the nodes. That the fillers are checked
code is a part of the class that an export is in.
`Whole.inside_accepted`: the same from one Boolean of the linked description (`acceptsLinked`),
which has the layout and the two views in it, so that the kernel can compute all of it at once.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum
open Demonstrandum.Source.Round (startOf)

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-! ## The check -/

/-- **A shared call of a function that performs nothing**: a computation of everyone, bound by
everyone, that calls a slot whose filler leaves no operation unbound. -/
def callsQuiet (slots : List (Resolved × List Size)) : LayoutNode → Bool
  | .node (.shared (.call _ slot _ _)) [⟨.everyone, _⟩] _ _ =>
    (slots.map (·.1.signature.interface.keys.isEmpty))[slot]? == some true
  | _ => false

/-- What a description that calls linked protocols and functions is built of, at `depth` values in
scope: what `coveredBy` takes, and shared calls of functions that perform nothing. -/
def coveredWith (slots : List (Resolved × List Size)) (signature : DescriptionSignature)
    (exports : List (Exported vocabulary × List Nat)) (depth : Nat) (node : LayoutNode) : Bool :=
  coveredBy signature exports depth node || callsQuiet slots node

/-! ## The node -/

/-- What fills the slots of a description of the class is checked code. -/
theorem slots_checked {source : Description} {own : Nat} {families : List Ty}
    {bindings : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)}
    (supported : Supported vocabulary
      (.mk source own families bindings slots packages protocols)) :
    checkedAll vocabulary false slots = true := by
  have typed := supported.1
  simp only [typedTree, Bool.and_eq_true] at typed
  exact typed.1.1.1.1.2

/-- **A shared call of a function that performs nothing is followed** at every list of indices and
every scope, at a site whose place and bench have one environment and the same naturals, and whose
slots are filled by checked code. -/
theorem follows_quiet_call (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (has : Nat → Bool) (indices : List Nat)
    (environment : site.place.environment = site.bench.environment)
    (naturals : site.place.naturals = site.bench.naturals)
    {slots : List (Resolved × List Size)} {given : List Nat}
    (filled : site.bench.environment.slots = meanings I given slots)
    (code : checkedAll vocabulary false slots = true)
    (node : LayoutNode) (accepted : callsQuiet slots node = true) (scope : Scope I Kept) :
    NodeFollows site children has indices node scope := by
  intro names reader after readerAfter steps readerSteps mine theirs fits
  unfold callsQuiet at accepted
  split at accepted
  next type slot sizes arguments bound wire blocks =>
    refine follows_shared_quiet site children has (.call type slot sizes arguments) bound wire
      blocks indices names reader after readerAfter steps readerSteps mine theirs environment
      naturals scope fits ?_
    exact Round.quiet_call (fun filler stands =>
      quiet_slots code slot (beq_iff_eq.mp accepted) filler (filled ▸ stands)) _ _ _ _ _
  next => cases accepted

/-- **The check refuses no computation of everyone in the class**: the node that typing makes of a
shared step, at any depth of loops, is a straight one or a shared call of a function that performs
nothing. Typing asks that the declared slot has no operation, and the link that its filler has no
more. -/
theorem checkStep_shared {source : Description} {own : Nat} {families : List Ty}
    {bindings : List (List OperationKey)} {slots : List (Resolved × List Size)}
    {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)}
    (supported : Supported vocabulary
      (.mk source own families bindings slots packages protocols))
    {allowed : Holders} {indices : Nat} {action : Action} {context : List Bound}
    {node : LayoutNode}
    (typed : Joint.checkStep source allowed indices (.shared action) context = .ok node)
    (has : Nat → Bool) : (straight has node || callsQuiet slots node) = true := by
  have fitted := supported.1
  simp only [typedTree, Bool.and_eq_true] at fitted
  have fitted := fitted.1.1.1.1.1.2
  simp only [Description.fits, Header.fits, Bool.and_eq_true, beq_iff_eq] at fitted
  have fills := fitted.1.1.1.1
  simp only [Joint.checkStep] at typed
  obtain ⟨_, _, typed⟩ := ok_of_bind typed
  obtain ⟨_, acted, typed⟩ := ok_of_bind typed
  cases typed
  cases action with
  | compute type value =>
    simp only [Joint.action] at acted
    obtain ⟨_, _, acted⟩ := ok_of_bind acted
    obtain ⟨_, _, acted⟩ := ok_of_bind acted
    obtain ⟨_, _, acted⟩ := ok_of_bind acted
    cases acted
    rfl
  | call type slot naturals arguments =>
    simp only [Joint.action] at acted
    obtain ⟨_, _, acted⟩ := ok_of_bind acted
    obtain ⟨_, _, acted⟩ := ok_of_bind acted
    obtain ⟨_, checked, acted⟩ := ok_of_bind acted
    cases acted
    simp only [Place.checkStatement] at checked
    split at checked
    · cases checked
    next declared found =>
      have silent := inside_empty (holds_of_firstRefused _ checked
        (declared.interface.inside ⟨[], []⟩, .role "interface") (by simp))
      have quiet := quiet_of_fits source.slots slots fills.1.2 fills.2 slot declared found silent
      exact Bool.or_eq_true_iff.mpr (.inr (beq_iff_eq.mpr quiet))

/-! ## The root -/

section Root

variable (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
  {source : Description} {own : Nat} {families : List Ty} {bindings : List (List OperationKey)}
  {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
  {protocols : List (ResolvedDescription × List Size)} {given : List Nat}
  {exports : List (Exported vocabulary × List Nat)}

/-- **The body of a linked description is followed from the scope that a claim starts**, with
answers fixed beforehand, where its nodes pass `coveredWith` and the two groups hold at the start
what the signature says (`Holding.start`). It is what `Whole.inside_start` asks of a body. -/
theorem follows_body
    (supported : Supported vocabulary
      (.mk source own families bindings slots packages protocols))
    (counted : given.length = own + source.signature.naturals)
    (linked : Links (given.take own) protocols exports)
    (callee : ∀ entry ∈ exports, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
        Callee (I := I) read (fixedAnswers Message answers) entry.1 (entry.2 ++ sizes) claim)
    {nodes : List LayoutNode}
    (accepted : builtAll (coveredWith slots source.signature exports)
      source.signature.verifiers.contains ((startOf source.signature).map (·.holders)) nodes = true)
    (names reader last readerLast : GroupLevels) (steps readerSteps : List Local)
    (holding : Holding source.signature.verifiers.contains
      ((startOf source.signature).map (·.holders)) names reader)
    (mine : LayoutNode.views source.signature.verifiers.contains nodes names = .ok (steps, last))
    (theirs : LayoutNode.views (fun _ => false) nodes reader = .ok (readerSteps, readerLast))
    (claim : Val I.carrier) :
    let site := siteOf I read (fixedAnswers Message answers)
      (.mk source own families bindings slots packages protocols) given
    let whole := meaningAll site (childrenOf read (fixedAnswers Message answers) exports) nodes []
    let scope : Scope I Unit := (startScope source.signature.roles.length claim, ())
    Fits names reader scope →
      Follows site names.levels reader.levels last.levels readerLast.levels steps readerSteps
          whole scope ∧
        ∀ path told, (whole scope).advance path = some (.done told) →
          Fits last readerLast told.scope := by
  intro site whole scope fits
  obtain ⟨environment, naturals⟩ := place_bench (I := I)
    (root := .mk source own families bindings slots packages protocols) (sizes := given) counted
    source.signature.verifiers (List.range source.signature.roles.length)
  refine follows_built _ (childrenOf read (fixedAnswers Message answers) exports)
    source.signature.verifiers.contains (Started source.signature.roles.length)
    (coveredWith slots source.signature exports) Started.grows
    (fun depth node known indices scope deep started => ?_) naturals nodes [] _ _ _ _ accepted
    holding ⟨[], claim, rfl⟩ last readerLast steps readerSteps mine theirs fits
  · subst deep
    rcases Bool.or_eq_true_iff.mp known with before | function
    · rcases Bool.or_eq_true_iff.mp before with plain | call
      · exact follows_straight _ _ _ indices environment naturals (fun kept process => by
          show Settled (judgedBy I ((fixedAnswers Message answers).answers kept) process)
          rw [judgedBy_fixedAnswers]
          exact Option.some_ne_none _) node plain scope
      · exact follows_linked read (fixedAnswers Message answers) source own families bindings slots
          packages protocols given counted exports linked callee node indices scope
          (Bool.and_eq_true_iff.mp call).1 (Bool.and_eq_true_iff.mp call).2 started
    · exact follows_quiet_call _ _ _ indices environment naturals (given := given.take own) rfl
        (slots_checked supported) node function scope

/-- **The root link of a description that calls linked protocols and functions**, with answers
fixed beforehand. It is `Whole.inside_linked` with the check `coveredWith` in the place of
`coveredBy`, and the same hypotheses otherwise. -/
theorem Whole.inside_quiet {exported : Exported vocabulary}
    (counted : given.length = naturalsOf exported.description)
    (root : exported.description = .mk source own families bindings slots packages protocols)
    (linked : Links (given.take own) protocols exports)
    (callee : ∀ entry ∈ exports, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
        Callee (I := I) read (fixedAnswers Message answers) entry.1 (entry.2 ++ sizes) claim)
    {layout : Layout} (laid : source.layout = .ok layout) {nodes : List LayoutNode}
    {position : Nat} {others : List Nat} (shape : layout.body = .mk nodes (position :: others))
    {group reader : View} (grouped : layout.view source.signature.verifiers = .ok group)
    (decided : layout.view [] = .ok reader)
    (accepted : builtAll (coveredWith slots source.signature exports)
      source.signature.verifiers.contains ((startOf source.signature).map (·.holders)) nodes =
        true) :
    (exported.interaction I read answers given).Inside
      (Whole.plain (meaningAll
        (siteOf I read (fixedAnswers Message answers) exported.description given)
        (childrenOf read (fixedAnswers Message answers) exports) nodes [])
        source.signature.roles.length position) := by
  obtain ⟨description, supported⟩ := exported
  dsimp only at root
  subst root
  exact Whole.inside_start (exported := ⟨_, supported⟩) (sizes := given) read answers laid
    (by simpa only [List.length_append, List.length_range, List.length_cons, List.length_map]
      using Demonstrandum.Source.Round.runsAt_verifiers (I := I) supported.1 counted (.tuple []))
    shape grouped decided _ fun steps readerSteps last readerLast mine theirs claim =>
      follows_body read answers supported counted linked callee accepted _ _ last readerLast steps
        readerSteps (start_of_layout laid ▸ .start _ _) mine theirs claim

end Root

/-! ## The root, from one Boolean -/

/-- The nodes of the typed layout of a description; none where it has no type. -/
def layoutNodes (source : Description) : List LayoutNode :=
  match source.layout with
  | .ok ⟨_, .mk nodes _⟩ => nodes
  | .error _ => []

/-- The position of the output among the values at the end of a description. -/
def layoutOutput (source : Description) : Nat :=
  match source.layout with
  | .ok ⟨_, .mk _ (position :: _)⟩ => position
  | _ => 0

/-- **What the root link asks of a linked description, as one Boolean**: it has a typed layout, the
layout has a view for the public verifiers and one for no role, and its nodes pass `coveredWith`. -/
def acceptsLinked (exports : List (Exported vocabulary × List Nat)) : ResolvedDescription → Bool
  | .mk source _ _ _ slots _ _ =>
    match source.layout with
    | .ok ⟨start, .mk nodes (position :: others)⟩ =>
      (Layout.view ⟨start, .mk nodes (position :: others)⟩ source.signature.verifiers).isOk &&
        (Layout.view ⟨start, .mk nodes (position :: others)⟩ []).isOk &&
        builtAll (coveredWith slots source.signature exports)
          source.signature.verifiers.contains ((startOf source.signature).map (·.holders)) nodes
    | _ => false

/-- What the Boolean says: a layout with its two views, and nodes that pass, which are those of
`layoutNodes`, with their output at `layoutOutput`. -/
theorem of_acceptsLinked {exports : List (Exported vocabulary × List Nat)}
    {source : Description} {own : Nat} {families : List Ty} {bindings : List (List OperationKey)}
    {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)}
    (accepted : acceptsLinked exports
      (.mk source own families bindings slots packages protocols) = true) :
    ∃ layout others group reader, source.layout = .ok layout ∧
      layout.body = .mk (layoutNodes source) (layoutOutput source :: others) ∧
      layout.view source.signature.verifiers = .ok group ∧ layout.view [] = .ok reader ∧
      builtAll (coveredWith slots source.signature exports)
        source.signature.verifiers.contains ((startOf source.signature).map (·.holders))
        (layoutNodes source) = true := by
  unfold acceptsLinked at accepted
  dsimp only at accepted
  split at accepted
  next start nodes position others laid =>
    simp only [Bool.and_eq_true] at accepted
    obtain ⟨⟨grouped, decided⟩, built⟩ := accepted
    cases mine : Layout.view ⟨start, .mk nodes (position :: others)⟩
        source.signature.verifiers with
    | error _ => rw [mine] at grouped; cases grouped
    | ok group =>
      cases theirs : Layout.view ⟨start, .mk nodes (position :: others)⟩ [] with
      | error _ => rw [theirs] at decided; cases decided
      | ok reader =>
        exact ⟨_, others, group, reader, laid, by simp only [layoutNodes, layoutOutput, laid],
          mine, theirs, by simpa only [layoutNodes, laid] using built⟩
  next => cases accepted

/-- **The root link from one Boolean.** Beside it are asked only the number of the sizes, that the
exports are those that the description links, and what a caller takes of each. -/
theorem Whole.inside_accepted (read : Reader I Message) (answers : QueryImpl (Asks I) Id)
    {exported : Exported vocabulary} {given : List Nat}
    (counted : given.length = naturalsOf exported.description)
    {source : Description} {own : Nat} {families : List Ty} {bindings : List (List OperationKey)}
    {slots : List (Resolved × List Size)} {packages : List (ResolvedPackage × List Size)}
    {protocols : List (ResolvedDescription × List Size)}
    (root : exported.description = .mk source own families bindings slots packages protocols)
    {exports : List (Exported vocabulary × List Nat)}
    (linked : Links (given.take own) protocols exports)
    (callee : ∀ entry ∈ exports, ∀ sizes : List Nat,
      (entry.2 ++ sizes).length = naturalsOf entry.1.description → ∀ claim,
        Callee (I := I) read (fixedAnswers Message answers) entry.1 (entry.2 ++ sizes) claim)
    (accepted : acceptsLinked exports exported.description = true) :
    (exported.interaction I read answers given).Inside
      (Whole.plain (meaningAll
        (siteOf I read (fixedAnswers Message answers) exported.description given)
        (childrenOf read (fixedAnswers Message answers) exports) (layoutNodes source) [])
        source.signature.roles.length (layoutOutput source)) := by
  rw [root] at accepted
  obtain ⟨_, _, _, _, laid, shape, grouped, decided, built⟩ := of_acceptsLinked accepted
  exact Whole.inside_quiet read answers counted root linked callee laid shape grouped decided built

end

end Demonstrandum.Source.Law
