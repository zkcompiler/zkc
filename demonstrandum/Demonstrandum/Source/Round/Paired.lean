module

public import Demonstrandum.Source.Round
public import Demonstrandum.Source.Round.Aligned
public import Demonstrandum.Source.Round.Renamed
public import Demonstrandum.Source.Round.Stands

/-!
# The steps of a group and of no role, side by side

The code of a description is the run of its public verifiers, and its round is read off the view
of no role. Both are projections of the same checked steps, and so is the view of the roles that
speak. `Round.Paired` is the list of the ways a step of a description can appear in the view of a
group of roles and in the view of no role.

Of a step of a round the pairing takes what a group does with it, unless the group has a part in a
private message or branches among roles (`Round.isTaken`). That leaves seven ways for a group that
only hears:

- a step of roles outside the group, which neither view has, and whose values neither holds
  (`hidden`): a step of a role's own, a private send, a branch among such roles;
- a value said (`said`), a committed message (`committed`), a challenge, which the group draws and
  the view of no role is given (`drawn`);
- a computation of everyone, written in each view in the positions of that view (`computed`), and
  a told check (`told`);
- a row of challenges (`row`), with the node of its loop: the loop binds the sequence of its rounds
  for everyone, and no one but roles holds what it carries.

A group that speaks has five more:

- a value that a role of the group says and the view of no role hears (`spoken`), a message that a
  role of the group commits to and the view of no role hears as a handle (`pledged`), and a
  challenge that both are given (`given`);
- a step of a role of the group's own, which the view of no role does not have, and whose value
  the group alone holds: an action (`kept`) or an operation (`performed`).

One case analysis on the step pairs its two views (`Round.paired_node`), and so those of the steps
of a block (`Round.paired_of_checked`), under any number of public naturals, and those of a
description from the values that it starts with (`Round.paired_group`). The steps of a round of a
row are such a block (`Demonstrandum.Source.Round.Row`). The public verifiers of a supported
description only hear, so they are a group whose steps the pairing takes (`Round.paired_root`).
What is proved of the code of a round and of its prover is proved by induction on the pairing,
which is where the two views are compared.

Each constructor keeps what the check said of the step where the theorems on the code need it: the
rules of the type of a value heard, drawn or given, the check of a computation, of an operation and
of the statement that says a value or sends a committed message, the two writings of the arguments
of a told check, and the check of the loop of a row.
-/

namespace Demonstrandum.Source.Round

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- **The steps of a group of roles and those of no role, of the same steps of a description.**
From the joint environment `context` and where the two projections stand, the steps `mine` of the
group and `theirs` of no role, to the joint environment `last` and where the projections stand
after them. The group is the roles that `has` marks: the public verifiers where the code of a round
is read, and the roles that speak where its prover is. The steps stand under `indices` public
naturals: none for the steps of a description, and two more for those of a round of a loop. -/
inductive Paired (d : Description) (has : Nat → Bool) (indices : Nat) :
    List Bound → GroupLevels → GroupLevels → List Local → List Local →
    List Bound → GroupLevels → GroupLevels → Prop
  | done {context : List Bound} {names everyone : GroupLevels} :
      Paired d has indices context names everyone [] [] context names everyone
  | hidden {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (binds : List Bound)
      (unheld : ∀ bound ∈ binds, bound.holders.heldBy has = false)
      (unseen : ∀ bound ∈ binds, bound.holders.heldBy ([] : List Nat).contains = false)
      (rest : Paired d has indices (binds ++ context) (names.bindAll has binds)
        (everyone.bindAll ([] : List Nat).contains binds) mine theirs last after later) :
      Paired d has indices context names everyone mine theirs last after later
  | said {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (type : Ty)
      (grounded : TypeGrounded d.place indices Core.receive.statics type)
      (rest : Paired d has indices (⟨.everyone, type⟩ :: context) (names.bind true)
        (everyone.bind true) mine theirs last after later) :
      Paired d has indices context names everyone (.hear type :: mine) (.hear type :: theirs)
        last after later
  | committed {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (kind : Key) (statics : StaticArgs) (allowed : Interface)
      (payload : Nat)
      (checked : d.place.checkStatement allowed indices (context.map (·.type))
        (.op (.handle kind statics.naturals statics.families) (.ofKind kind .send) statics
          [payload]) = .ok ())
      (rest : Paired d has indices
        (⟨.everyone, .handle kind statics.naturals statics.families⟩ :: context)
        (names.bind true) (everyone.bind true) mine theirs last after later) :
      Paired d has indices context names everyone (.hearHandle kind statics :: mine)
        (.hearHandle kind statics :: theirs) last after later
  | drawn {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (type : Ty)
      (grounded : TypeGrounded d.place indices Core.coin.statics type)
      (rest : Paired d has indices (⟨.everyone, type⟩ :: context) (names.bind true)
        (everyone.bind true) mine theirs last after later) :
      Paired d has indices context names everyone (.draw type :: mine) (.given type :: theirs)
        last after later
  | computed {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (task own shown : Action) (type : Ty)
      (typed : Joint.action d indices context .everyone ⟨[], []⟩ task =
        .ok (⟨.everyone, type⟩ :: context))
      (viewed : task.local names = .ok own) (shownAs : task.local everyone = .ok shown)
      (rest : Paired d has indices (⟨.everyone, type⟩ :: context) (names.bind true)
        (everyone.bind true) mine theirs last after later) :
      Paired d has indices context names everyone (.shared own :: mine) (.shared shown :: theirs)
        last after later
  | told {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (check : Nat) (naturals : List Size) (joint own shown : List Nat)
      (viewed : joint.mapM names.position = .ok own)
      (shownAs : joint.mapM everyone.position = .ok shown)
      (rest : Paired d has indices context names everyone mine theirs last after later) :
      Paired d has indices context names everyone (.check check naturals own :: mine)
        (.check check naturals shown :: theirs) last after later
  | row {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (step : Step) (node : LayoutNode) (loop : Local) (count : Size)
      (body : List Local) (middle between : GroupLevels)
      (typed : Joint.checkStep d .everyone indices step context = .ok node)
      (viewed : node.view has names = .ok ([loop], middle))
      (shownAs : node.view ([] : List Nat).contains everyone =
        .ok ([.loop count [] [] (.mk body [])], between))
      (isRow : isRow (.loop count [] [] (.mk body [])) = true)
      (rest : Paired d has indices (node.binds ++ context) middle between mine theirs last after
        later) :
      Paired d has indices context names everyone (loop :: mine)
        (.loop count [] [] (.mk body []) :: theirs) last after later
  | spoken {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (type : Ty) (allowed : Interface) (joint position : Nat)
      (checked : d.place.checkStatement allowed indices (context.map (·.type))
        (.op Core.unit Core.send.key ⟨[], [type]⟩ [joint]) = .ok ())
      (viewed : names.position joint = .ok position)
      (rest : Paired d has indices (⟨.everyone, type⟩ :: context) (names.bind true)
        (everyone.bind true) mine theirs last after later) :
      Paired d has indices context names everyone (.say type position :: mine)
        (.hear type :: theirs) last after later
  | pledged {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (kind : Key) (statics : StaticArgs) (allowed : Interface)
      (payload position : Nat)
      (checked : d.place.checkStatement allowed indices (context.map (·.type))
        (.op (.handle kind statics.naturals statics.families) (.ofKind kind .send) statics
          [payload]) = .ok ())
      (viewed : names.position payload = .ok position)
      (rest : Paired d has indices
        (⟨.everyone, .handle kind statics.naturals statics.families⟩ :: context)
        (names.bind true) (everyone.bind true) mine theirs last after later) :
      Paired d has indices context names everyone (.sayHandle kind statics position :: mine)
        (.hearHandle kind statics :: theirs) last after later
  | given {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (type : Ty)
      (grounded : TypeGrounded d.place indices Core.coin.statics type)
      (rest : Paired d has indices (⟨.everyone, type⟩ :: context) (names.bind true)
        (everyone.bind true) mine theirs last after later) :
      Paired d has indices context names everyone (.given type :: mine) (.given type :: theirs)
        last after later
  | kept {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (role : Nat) (effects : Interface) (task own : Action)
      (type : Ty)
      (typed : Joint.action d indices context (.roles [role]) effects task =
        .ok (⟨.roles [role], type⟩ :: context))
      (viewed : task.local names = .ok own)
      (rest : Paired d has indices (⟨.roles [role], type⟩ :: context) (names.bind true)
        (everyone.bind false) mine theirs last after later) :
      Paired d has indices context names everyone (.own own :: mine) theirs last after later
  | performed {context last : List Bound} {names everyone after later : GroupLevels}
      {mine theirs : List Local} (role : Nat) (allowed : Interface) (type : Ty)
      (key : OperationKey) (statics : StaticArgs) (joint own : List Nat)
      (checked : d.place.checkStatement allowed indices (context.map (·.type))
        (.op type key statics joint) = .ok ())
      (viewed : joint.mapM names.position = .ok own)
      (rest : Paired d has indices (⟨.roles [role], type⟩ :: context) (names.bind true)
        (everyone.bind false) mine theirs last after later) :
      Paired d has indices context names everyone (.perform type key statics own :: mine) theirs
        last after later

/-- **A step that the pairing takes of a group**: every step but a private message and a branch
among roles. -/
def isTaken : Local → Bool
  | .sendTo _ _ _ _ | .receiveFrom _ _ _ | .pass _ => false
  | .branch _ _ amongEveryone _ _ => amongEveryone
  | _ => true

/-- The values that a description starts with, the latest first: the witness of each role, the
last role's nearest, and before them the claim. -/
def startOf (signature : DescriptionSignature) : List Bound :=
  (signature.roles.zipIdx.map fun (entry, role) =>
    (⟨.roles [role], entry.witness⟩ : Bound)).reverse ++ [⟨.everyone, signature.claim⟩]

end

public section

/-! ## What the check says of who holds a value -/

/-- An action binds one value, for its readers. -/
theorem action_binds {d : Description} {indices : Nat} {context after : List Bound}
    {readers : Holders} {effects : Interface} {task : Action}
    (typed : Joint.action d indices context readers effects task = .ok after) :
    ∃ type, after = ⟨readers, type⟩ :: context := by
  cases task with
  | compute type value =>
    simp only [Joint.action] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    cases typed
    exact ⟨type, rfl⟩
  | call type slot naturals arguments =>
    simp only [Joint.action] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    cases typed
    exact ⟨type, rfl⟩

/-- Each of the things that a check goes through passes it. -/
theorem forM_ok {ε α : Type} {check : α → Except ε Unit} : {items : List α} →
    items.forM check = .ok () → ∀ item ∈ items, check item = .ok ()
  | first :: others, passed, _, .head _ => by
    have unfolded : (first :: others).forM check = check first >>= fun _ => others.forM check :=
      rfl
    rw [unfolded] at passed
    obtain ⟨⟨⟩, here, -⟩ := ok_of_bind passed
    exact here
  | first :: others, passed, item, .tail _ member => by
    have unfolded : (first :: others).forM check = check first >>= fun _ => others.forM check :=
      rfl
    rw [unfolded] at passed
    obtain ⟨_, -, later⟩ := ok_of_bind passed
    exact forM_ok later item member

/-- **A value held within a group of roles is held by a group only where that group of roles is.**
So a group with no part in a branch holds none of the values that the branch yields. -/
theorem heldBy_of_within {d : Description} {holders roles : Holders} {has : Nat → Bool}
    (inside : Joint.within d holders roles = .ok ()) (held : holders.heldBy has = true) :
    roles.heldBy has = true := by
  unfold Joint.within at inside
  generalize found : holders.within d.signature.roles.length roles = outcome at inside
  cases outcome with
  | error _ => cases inside
  | ok _ =>
    cases roles with
    | everyone => rfl
    | roles outer =>
      cases holders with
      | everyone => simp [Holders.within, Holders.isEveryone] at found
      | roles members =>
        cases members with
        | nil => cases found
        | cons member others =>
          simp only [Holders.within] at found
          obtain ⟨_, -, found⟩ := ok_of_bind found
          split at found
          · rename_i all
            obtain ⟨role, among, has_role⟩ := List.any_eq_true.mp held
            exact List.any_eq_true.mpr
              ⟨role, by simpa using List.all_eq_true.mp all role among, has_role⟩
          · cases found

/-! ## Steps that a group that only hears has not -/

theorem allPassive_append {protocols : List DescriptionSignature} : (first : List Local) →
    {second : List Local} → Local.allPassive protocols (first ++ second) = .ok () →
    Local.allPassive protocols first = .ok () ∧ Local.allPassive protocols second = .ok ()
  | [], _, passive => ⟨rfl, passive⟩
  | step :: rest, _, passive => by
    rw [List.cons_append, Local.allPassive] at passive
    obtain ⟨⟨⟩, here, later⟩ := ok_of_bind passive
    obtain ⟨others, after⟩ := allPassive_append rest later
    refine ⟨?_, after⟩
    rw [Local.allPassive, here]
    exact others

/-- The pairing takes the steps of a group that only hears. -/
theorem taken_of_passive {protocols : List DescriptionSignature} : {steps : List Local} →
    Local.allPassive protocols steps = .ok () → steps.all isTaken = true
  | [], _ => rfl
  | step :: rest, passive => by
    rw [Local.allPassive] at passive
    obtain ⟨⟨⟩, here, later⟩ := ok_of_bind passive
    rw [List.all_cons, taken_of_passive later, Bool.and_true]
    cases step with
    | branch _ _ amongEveryone _ _ =>
      cases amongEveryone with
      | true => rfl
      | false => cases here
    | sendTo | receiveFrom | pass => cases here
    | _ => rfl

/-! ## The loops of a view -/

/-- The view of the node of a loop is one loop. -/
theorem loopView_single {has : Nat → Bool} {bound : Size} {carried : List Carried}
    {over : List Nat} {body : Protocol} {binds : List Bound} {wire : List Ty}
    {blocks : List LayoutBlock} {names after : GroupLevels} {steps : List Local}
    (viewed : (LayoutNode.node (.loop bound carried over body) binds wire blocks).view has names =
      .ok (steps, after)) :
    ∃ count held read inner, steps = [.loop count held read inner] := by
  rcases blocks with _ | ⟨_, _ | _⟩ <;> simp only [LayoutNode.view] at viewed
  · cases viewed
  · obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
    obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
    obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
    cases viewed
    exact ⟨_, _, _, _, rfl⟩
  · cases viewed

/-- **A loop of a description is a loop in the view of every group.** Where the view of one has no
loop among the steps of a block, that of another has none. -/
theorem loopless_of_views {has other : Nat → Bool} : {nodes : List LayoutNode} →
    ∀ {names everyone after later : GroupLevels} {mine theirs : List Local},
    LayoutNode.views has nodes names = .ok (mine, after) →
    LayoutNode.views other nodes everyone = .ok (theirs, later) →
    (∀ count held read round, .loop count held read round ∉ theirs) →
    ∀ count held read round, .loop count held read round ∉ mine
  | [], _, _, _, _, _, _, viewed, _, _, _, _, _, _, member => by
    cases viewed
    cases member
  | .node step binds wire blocks :: rest, _, _, _, _, _, _, viewed, shownAs, absent, count, held,
      read, round, member => by
    simp only [LayoutNode.views] at viewed shownAs
    obtain ⟨⟨first, middle⟩, viewedHere, viewed⟩ := ok_of_bind viewed
    obtain ⟨⟨second, _⟩, viewedLater, viewed⟩ := ok_of_bind viewed
    cases viewed
    obtain ⟨⟨firstT, between⟩, shownHere, shownAs⟩ := ok_of_bind shownAs
    obtain ⟨⟨secondT, _⟩, shownLater, shownAs⟩ := ok_of_bind shownAs
    cases shownAs
    rcases List.mem_append.mp member with inside | inside
    · obtain ⟨_, _, _, _, rfl⟩ := (nodeView_origin has step binds wire blocks _ first middle
        viewedHere _ inside).2.2.2 count held read round rfl
      obtain ⟨_, _, _, _, rfl⟩ := loopView_single shownHere
      exact absent _ _ _ _ (List.mem_append_left _ (.head _))
    · exact loopless_of_views viewedLater shownLater (fun _ _ _ _ among =>
        absent _ _ _ _ (List.mem_append_right _ among)) count held read round inside

/-- A checked step of which the view of no role has challenges alone puts on the transcript what
that view does: a challenge, or nothing. -/
theorem wire_of_challenges {d : Description} {allowed : Holders} {indices : Nat} {step : Step}
    {context : List Bound} {node : LayoutNode} {everyone later : GroupLevels}
    {theirs : List Local} (typed : Joint.checkStep d allowed indices step context = .ok node)
    (shownAs : node.view ([] : List Nat).contains everyone = .ok (theirs, later))
    (challenges : theirs.all isChallenge = true) : node.wire = Local.wires theirs := by
  cases step with
  | loop bound carried over body =>
    obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
    obtain ⟨_, _, _, _, rfl⟩ := loopView_single shownAs
    simp [isChallenge] at challenges
  | branch roles form subject results arms =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    split at typed
    · obtain ⟨_, _, typed⟩ := ok_of_bind typed
      obtain ⟨_, _, typed⟩ := ok_of_bind typed
      cases typed
      simp only [LayoutNode.view] at shownAs
      split at shownAs
      · obtain ⟨_, _, shownAs⟩ := ok_of_bind shownAs
        obtain ⟨_, _, shownAs⟩ := ok_of_bind shownAs
        cases shownAs
        simp [isChallenge] at challenges
      · rename_i unseen
        cases shownAs
        cases roles with
        | everyone => exact absurd rfl unseen
        | roles _ => rfl
    · obtain ⟨_, impossible, _⟩ := ok_of_bind typed
      cases impossible
  | _ =>
    simp only [Joint.checkStep] at typed
    repeat obtain ⟨_, _, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view, List.contains_nil, Bool.false_eq_true, ite_false] at shownAs
    repeat obtain ⟨_, _, shownAs⟩ := ok_of_bind shownAs
    cases shownAs
    rfl

/-- What steps and then others put on the transcript, in order. -/
theorem wires_append : (first second : List Local) →
    Local.wires (first ++ second) = Local.wires first ++ Local.wires second
  | [], _ => rfl
  | step :: rest, second => by
    rw [List.cons_append, Local.wires, Local.wires, wires_append rest second, List.append_assoc]

/-- Checked steps of which the view of no role has challenges alone put them on the transcript. -/
theorem wires_of_challenges {d : Description} {allowed : Holders} {indices : Nat} :
    (steps : List Step) → ∀ {context last : List Bound} {nodes : List LayoutNode}
      {everyone later : GroupLevels} {theirs : List Local},
    Joint.checkSteps d allowed indices steps context = .ok (nodes, last) →
    LayoutNode.views ([] : List Nat).contains nodes everyone = .ok (theirs, later) →
    theirs.all isChallenge = true → LayoutNode.wires nodes = Local.wires theirs
  | [], _, _, _, _, _, _, typed, shownAs, _ => by
    cases typed
    cases shownAs
    rfl
  | step :: rest, _, _, _, _, _, _, typed, shownAs, challenges => by
    simp only [Joint.checkSteps] at typed
    obtain ⟨node, here, typed⟩ := ok_of_bind typed
    obtain ⟨⟨others, final⟩, following, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.views] at shownAs
    obtain ⟨⟨first, middle⟩, shownHere, shownAs⟩ := ok_of_bind shownAs
    obtain ⟨⟨second, _⟩, shownLater, shownAs⟩ := ok_of_bind shownAs
    cases shownAs
    rw [List.all_append, Bool.and_eq_true] at challenges
    show node.wire ++ LayoutNode.wires others = _
    rw [wires_append, wire_of_challenges here shownHere challenges.1,
      wires_of_challenges rest following shownLater challenges.2]

/-- **A loop that carries nothing in the view of a group**: the group holds none of what the loop
carries, and its projection stands after the values that the node binds. -/
theorem loopView_bare {has : Nat → Bool} {bound : Size} {carried : List Carried}
    {over : List Nat} {body : Protocol} {binds : List Bound} {wire : List Ty}
    {blocks : List LayoutBlock} {names after : GroupLevels} {count : Size} {read : List Nat}
    {inner : LocalBlock}
    (viewed : (LayoutNode.node (.loop bound carried over body) binds wire blocks).view has names =
      .ok ([.loop count [] read inner], after)) :
    after = names.bindAll has binds ∧ ∀ value ∈ carried, value.holders.heldBy has = false := by
  rcases blocks with _ | ⟨_, _ | _⟩ <;> simp only [LayoutNode.view] at viewed
  · cases viewed
  · obtain ⟨initial, positions, viewed⟩ := ok_of_bind viewed
    obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
    obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
    have same := Except.ok.inj viewed
    simp only [Prod.mk.injEq, List.cons.injEq, Local.loop.injEq, and_true] at same
    obtain ⟨⟨-, none, -, -⟩, rfl⟩ := same
    refine ⟨rfl, fun value member => ?_⟩
    have counted := mapM_length positions
    have empty : carried.filter (·.holders.heldBy has) = [] := by
      rcases held : carried.filter (·.holders.heldBy has) with _ | ⟨first, others⟩
      · exact held
      · rw [held] at none counted
        rcases initial with _ | ⟨_, _⟩
        · cases counted
        · cases none
    cases held : value.holders.heldBy has with
    | false => rfl
    | true =>
      have inside : value ∈ carried.filter (·.holders.heldBy has) :=
        List.mem_filter.mpr ⟨member, held⟩
      rw [empty] at inside
      cases inside
  · cases viewed

/-- **What a row of challenges binds**: the sequence of its rounds for everyone, each round the
tuple of its challenges, and then what the loop carries. A group that carries nothing through the
loop, as no role does, holds none of what the loop carries, and it stands after the values that the
row binds. -/
theorem row_binds {d : Description} {allowed : Holders} {indices : Nat} {step : Step}
    {context : List Bound} {node : LayoutNode} {everyone between : GroupLevels} {count : Size}
    {round : List Local} (typed : Joint.checkStep d allowed indices step context = .ok node)
    (shownAs : node.view ([] : List Nat).contains everyone =
      .ok ([.loop count [] [] (.mk round [])], between))
    (row : isRow (.loop count [] [] (.mk round [])) = true) :
    ∃ carried : List Bound,
      node.binds = ⟨.everyone, .sequence (.tuple (Local.wires round)) count⟩ :: carried ∧
      ∀ {has : Nat → Bool} {names middle : GroupLevels} {bound : Size} {read : List Nat}
        {inner : LocalBlock}, node.view has names = .ok ([.loop bound [] read inner], middle) →
        (∀ value ∈ carried, value.holders.heldBy has = false) ∧
          middle = (names.bindAll has carried).bind true := by
  obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
  obtain ⟨bound, carried, over, ⟨steps, positions⟩, rfl⟩ :=
    (nodeView_origin _ step binds wire blocks everyone _ between shownAs _ (.head _)).2.2.2 _ _ _ _
      rfl
  have bindsAs : binds = ⟨.everyone, .sequence (.tuple (Local.wires round)) count⟩ ::
      (carried.map fun value =>
        (⟨value.holders, value.type.atRound bound (.literal 0)⟩ : Bound)).reverse := by
    have shown := shownAs
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨⟨nodes, last⟩, stepsTyped, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view] at shown
    obtain ⟨_, _, shown⟩ := ok_of_bind shown
    obtain ⟨_, _, shown⟩ := ok_of_bind shown
    obtain ⟨block, blockViewed, shown⟩ := ok_of_bind shown
    obtain ⟨_, _, _, stepsViewed, rfl⟩ := blockView_ok blockViewed
    have same := Except.ok.inj shown
    simp only [Prod.mk.injEq, List.cons.injEq, Local.loop.injEq, LocalBlock.mk.injEq,
      and_true] at same
    obtain ⟨⟨rfl, -, -, rfl, -⟩, -⟩ := same
    rw [wires_of_challenges steps stepsTyped stepsViewed (challenges_of_row row)]
  refine ⟨_, bindsAs, fun viewed => ?_⟩
  obtain ⟨stands, bare⟩ := loopView_bare viewed
  refine ⟨fun entry member => ?_, stands.trans (congrArg _ bindsAs)⟩
  obtain ⟨value, inside, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp member)
  exact bare value inside

/-! ## The pairing of a step -/

/-- **A step of a description of the class, in the two views**: the views of a group and of no
role of its node, before the paired steps after it. The step of the group is one that the pairing
takes (`Round.isTaken`), and the step of no role is one of a round. -/
theorem paired_node {d : Description} {has : Nat → Bool} {indices : Nat} {step : Step}
    {context : List Bound} {node : LayoutNode} {names everyone middle between : GroupLevels}
    {first firstT : List Local}
    (typed : Joint.checkStep d .everyone indices step context = .ok node)
    (viewed : node.view has names = .ok (first, middle))
    (shownAs : node.view ([] : List Nat).contains everyone = .ok (firstT, between))
    (taken : first.all isTaken = true) (inClass : firstT.all isStep = true)
    {second secondT : List Local} {last : List Bound} {after later : GroupLevels}
    (rest : Paired d has indices (node.binds ++ context) middle between second secondT last
      after later) :
    Paired d has indices context names everyone (first ++ second) (firstT ++ secondT) last
      after later := by
  have grounded := checkStep_grounded d has step .everyone indices context node typed names first
    middle viewed
  cases step with
  | own role task =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, acted, typed⟩ := ok_of_bind typed
    cases typed
    obtain ⟨type, rfl⟩ := action_binds acted
    simp only [LayoutNode.view, List.contains_nil, Bool.false_eq_true, ite_false] at viewed shownAs
    cases shownAs
    split at viewed
    · rename_i inside
      obtain ⟨own, here, viewed⟩ := ok_of_bind viewed
      cases viewed
      refine .kept role _ task own type acted here ?_
      simpa [LayoutNode.binds, GroupLevels.bindAll, Holders.heldBy, inside] using rest
    · rename_i outside
      cases viewed
      exact .hidden [⟨.roles [role], type⟩]
        (fun bound member => by
          obtain rfl := List.mem_singleton.mp member
          simpa [Holders.heldBy] using outside)
        (fun bound member => by
          obtain rfl := List.mem_singleton.mp member
          simp [Holders.heldBy]) rest
  | perform role type key statics arguments =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, checked, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view, List.contains_nil, Bool.false_eq_true, ite_false] at viewed shownAs
    cases shownAs
    split at viewed
    · rename_i inside
      obtain ⟨own, here, viewed⟩ := ok_of_bind viewed
      cases viewed
      refine .performed role _ type key statics arguments own checked here ?_
      simpa [LayoutNode.binds, GroupLevels.bindAll, Holders.heldBy, inside] using rest
    · rename_i outside
      cases viewed
      exact .hidden [⟨.roles [role], type⟩]
        (fun bound member => by
          obtain rfl := List.mem_singleton.mp member
          simpa [Holders.heldBy] using outside)
        (fun bound member => by
          obtain rfl := List.mem_singleton.mp member
          simp [Holders.heldBy]) rest
  | shared task =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, acted, typed⟩ := ok_of_bind typed
    cases typed
    obtain ⟨type, rfl⟩ := action_binds acted
    simp only [LayoutNode.view] at viewed shownAs
    obtain ⟨own, here, viewed⟩ := ok_of_bind viewed
    cases viewed
    obtain ⟨shown, there, shownAs⟩ := ok_of_bind shownAs
    cases shownAs
    exact .computed task own shown type acted here there rest
  | send sender type value =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, checked, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view, List.contains_nil, Bool.false_eq_true, ite_false] at viewed shownAs
    cases shownAs
    split at viewed
    · obtain ⟨own, here, viewed⟩ := ok_of_bind viewed
      cases viewed
      exact .spoken type _ value own checked here rest
    · cases viewed
      exact .said type (grounded (.hear type) (.head _)) rest
  | sendTo sender receiver type value =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view, List.contains_nil] at viewed shownAs
    cases shownAs
    split at viewed
    · obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
      cases viewed
      simp [isTaken] at taken
    · obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
      cases viewed
      simp [isTaken] at taken
    · cases viewed
      simp [isTaken] at taken
    · rename_i fromOutside toOutside
      cases viewed
      exact .hidden [⟨.roles [sender, receiver], type⟩]
        (fun bound member => by
          obtain rfl := List.mem_singleton.mp member
          simp [Holders.heldBy, fromOutside, toOutside])
        (fun bound member => by
          obtain rfl := List.mem_singleton.mp member
          simp [Holders.heldBy]) rest
  | sendOracle sender kind statics payload =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, checked, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view, List.contains_nil, Bool.false_eq_true, ite_false] at viewed shownAs
    cases shownAs
    split at viewed
    · obtain ⟨own, here, viewed⟩ := ok_of_bind viewed
      cases viewed
      exact .pledged kind statics _ payload own checked here rest
    · cases viewed
      exact .committed kind statics _ payload checked rest
  | coin verifier type =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view, List.contains_nil, Bool.false_eq_true, ite_false] at viewed shownAs
    cases shownAs
    cases viewed
    by_cases draws : has verifier = true
    · simp only [draws, ite_true] at grounded ⊢
      exact .drawn type (grounded (.draw type) (.head _)) rest
    · simp only [draws, Bool.false_eq_true, ite_false] at grounded ⊢
      exact .given type (grounded (.given type) (.head _)) rest
  | tell check naturals arguments =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.view] at viewed shownAs
    obtain ⟨own, ownAt, viewed⟩ := ok_of_bind viewed
    cases viewed
    obtain ⟨shown, shownAt, shownAs⟩ := ok_of_bind shownAs
    cases shownAs
    exact .told check naturals arguments own shown ownAt shownAt rest
  | branch roles form subject results arms =>
    simp only [Joint.checkStep] at typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, inside, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    split at typed
    · obtain ⟨_, _, typed⟩ := ok_of_bind typed
      obtain ⟨_, _, typed⟩ := ok_of_bind typed
      cases typed
      simp only [LayoutNode.view] at viewed shownAs
      split at shownAs
      · obtain ⟨_, _, shownAs⟩ := ok_of_bind shownAs
        obtain ⟨_, _, shownAs⟩ := ok_of_bind shownAs
        cases shownAs
        simp [isStep, isPlainStep, isRow] at inClass
      · rename_i unseen
        cases shownAs
        split at viewed
        · rename_i seen
          obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
          obtain ⟨_, _, viewed⟩ := ok_of_bind viewed
          cases viewed
          cases roles with
          | everyone => exact absurd rfl unseen
          | roles members =>
            simp [isTaken, Holders.isEveryone] at taken
        · rename_i unheld
          cases viewed
          have within := forM_ok inside
          refine .hidden results.reverse (fun bound member => ?_) (fun bound member => ?_) rest
          · cases held : bound.holders.heldBy has with
            | false => rfl
            | true =>
              exact absurd (heldBy_of_within (within bound (List.mem_reverse.mp member)) held)
                unheld
          · cases held : bound.holders.heldBy ([] : List Nat).contains with
            | false => rfl
            | true =>
              exact absurd (heldBy_of_within (within bound (List.mem_reverse.mp member)) held)
                unseen
    · obtain ⟨_, impossible, _⟩ := ok_of_bind typed
      cases impossible
  | loop bound carried over body =>
    obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
    obtain ⟨_, _, _, _, rfl⟩ := loopView_single viewed
    obtain ⟨size, held, read, inner, rfl⟩ := loopView_single shownAs
    have row : isRow (.loop size held read inner) = true := by
      simpa [isStep, isPlainStep] using inClass
    obtain ⟨_, _, _, same, -⟩ := eq_row row
    cases same
    exact .row _ _ _ _ _ middle between typed viewed shownAs row rest
  | invoke protocol naturals players claim witnesses output results transcript =>
    obtain ⟨binds, wire, blocks, rfl⟩ := checkStep_step typed
    simp only [LayoutNode.view] at shownAs
    obtain ⟨_, _, shownAs⟩ := ok_of_bind shownAs
    obtain ⟨_, _, shownAs⟩ := ok_of_bind shownAs
    cases shownAs
    simp [isStep, isPlainStep, isRow] at inClass

/-! ## The pairing of the steps of a block -/

/-- **The steps of a block of a description of the class, in the two views**: where the pairing
takes the steps of the group and the steps of no role are those of a round, the two views of
checked steps are paired. -/
theorem paired_of_checked (d : Description) (has : Nat → Bool) (indices : Nat) :
    (steps : List Step) →
    ∀ (context : List Bound) (nodes : List LayoutNode) (last : List Bound),
    Joint.checkSteps d .everyone indices steps context = .ok (nodes, last) →
    ∀ (names everyone : GroupLevels) (mine theirs : List Local) (after later : GroupLevels),
    LayoutNode.views has nodes names = .ok (mine, after) →
    LayoutNode.views ([] : List Nat).contains nodes everyone = .ok (theirs, later) →
    mine.all isTaken = true → theirs.all isStep = true →
    Paired d has indices context names everyone mine theirs last after later
  | [], context, nodes, last, typed, names, everyone, mine, theirs, after, later, viewed, shownAs,
      _, _ => by
    simp only [Joint.checkSteps, pure, Except.pure] at typed
    cases typed
    simp only [LayoutNode.views, pure, Except.pure] at viewed shownAs
    cases viewed
    cases shownAs
    exact .done
  | step :: rest, context, nodes, last, typed, names, everyone, mine, theirs, after, later, viewed,
      shownAs, taken, inClass => by
    simp only [Joint.checkSteps] at typed
    obtain ⟨node, here, typed⟩ := ok_of_bind typed
    obtain ⟨⟨others, final⟩, following, typed⟩ := ok_of_bind typed
    cases typed
    simp only [LayoutNode.views] at viewed shownAs
    obtain ⟨⟨first, middle⟩, viewedHere, viewed⟩ := ok_of_bind viewed
    obtain ⟨⟨second, _⟩, viewedLater, viewed⟩ := ok_of_bind viewed
    cases viewed
    obtain ⟨⟨firstT, between⟩, shownHere, shownAs⟩ := ok_of_bind shownAs
    obtain ⟨⟨secondT, _⟩, shownLater, shownAs⟩ := ok_of_bind shownAs
    cases shownAs
    rw [List.all_append, Bool.and_eq_true] at taken inClass
    exact paired_node here viewedHere shownHere taken.1 inClass.1
      (paired_of_checked d has indices rest _ _ _ following _ _ _ _ _ _ viewedLater shownLater
        taken.2 inClass.2)

/-! ## The two views of a description, from its layout -/

/-- **The layout of a typed description**: the nodes of its steps from the values that it starts
with, the position of the output claim and those of the results, one for each role, and the
output claim a value of its type that everyone holds. -/
theorem layout_root {d : Description} {layout : Layout} (typed : d.layout = .ok layout) :
    ∃ steps nodes last claim results,
      Joint.checkSteps d .everyone 0 steps (startOf d.signature) = .ok (nodes, last) ∧
      layout = ⟨startOf d.signature, .mk nodes (claim :: results)⟩ ∧
      results.length = d.signature.roles.length ∧
      Joint.matchesAt last .everyone claim d.signature.output = true := by
  unfold Description.layout at typed
  obtain ⟨_, _, typed⟩ := ok_of_bind typed
  obtain ⟨_, _, typed⟩ := ok_of_bind typed
  dsimp only at typed
  split at typed
  obtain ⟨⟨nodes, last⟩, stepsTyped, typed⟩ := ok_of_bind typed
  dsimp only at typed
  split at typed
  · cases typed
  · obtain ⟨_, counted, typed⟩ := ok_of_bind typed
    obtain ⟨_, output, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, typed⟩ := ok_of_bind typed
    obtain ⟨_, _, final⟩ := ok_of_bind typed
    cases final
    exact ⟨_, nodes, last, _, _, stepsTyped, rfl, beq_iff_eq.mp (demand_ok counted),
      demand_ok output⟩

/-- The positions that a group has of marked values are as many as the marks, and each is the
position of a value. -/
theorem marked_ok {names : GroupLevels} : (marks : List Bool) → (joints : List Nat) →
    {positions : List Nat} → names.marked marks joints = .ok positions →
    positions.length = (marks.filter id).length ∧
      ∀ position ∈ positions, ∃ joint, names.position joint = .ok position
  | [], [], _, marked => by
    cases marked
    exact ⟨rfl, fun _ absent => nomatch absent⟩
  | true :: marks, joint :: rest, _, marked => by
    simp only [GroupLevels.marked] at marked
    obtain ⟨first, here, marked⟩ := ok_of_bind marked
    obtain ⟨others, later, marked⟩ := ok_of_bind marked
    cases marked
    obtain ⟨count, each⟩ := marked_ok marks rest later
    refine ⟨by simp [count], fun position member => ?_⟩
    rcases List.mem_cons.mp member with rfl | inside
    · exact ⟨joint, here⟩
    · exact each position inside
  | false :: marks, _ :: rest, _, marked => by
    simp only [GroupLevels.marked] at marked
    obtain ⟨count, each⟩ := marked_ok marks rest marked
    exact ⟨by simp [count], each⟩
  | [], _ :: _, _, marked => by cases marked
  | true :: _, [], _, marked => by cases marked
  | false :: _, [], _, marked => by cases marked

/-- **The view of a group, from the layout**: the views of its nodes from where the projection of
the group stands at the start, the position of the output claim and those of the results of the
roles of the group. -/
theorem view_root {signature : DescriptionSignature} {nodes : List LayoutNode} {claim : Nat}
    {results : List Nat} {group : List Nat} {view : View}
    (viewed : (Layout.mk (startOf signature) (.mk nodes (claim :: results))).view group =
      .ok view) :
    ∃ after own kept,
      LayoutNode.views group.contains nodes
        (GroupLevels.bindAll ⟨[], 0⟩ group.contains (startOf signature)) =
          .ok (view.body.steps, after) ∧
      view.body.results = own :: kept ∧ after.position claim = .ok own ∧
      after.marked ((List.range signature.roles.length).map group.contains) results = .ok kept := by
  unfold Layout.view at viewed
  obtain ⟨block, blockViewed, rfl⟩ := map_ok viewed
  rw [LayoutBlock.view] at blockViewed
  obtain ⟨⟨steps, last⟩, stepsViewed, blockViewed⟩ := ok_of_bind blockViewed
  obtain ⟨positions, marked, final⟩ := ok_of_bind blockViewed
  cases final
  simp only [GroupLevels.marked] at marked
  obtain ⟨own, here, marked⟩ := ok_of_bind marked
  obtain ⟨kept, later, marked⟩ := ok_of_bind marked
  cases marked
  refine ⟨last, own, kept, stepsViewed, rfl, here, ?_⟩
  have counted : (startOf signature).length - 1 = signature.roles.length := by
    simp [startOf]
  rw [← counted]
  exact later

/-- The roles that the public verifiers have are the public verifiers. -/
theorem filter_verifiers (signature : DescriptionSignature) :
    (List.range signature.roles.length).filter (signature.verifiers.contains ·) =
      signature.verifiers :=
  List.filter_congr fun role within => by
    simp [DescriptionSignature.verifiers, List.mem_range.mp within]

/-- A description of the class has a view of no role, whose steps are those of a round. -/
theorem view_of_isRound {root : ResolvedDescription} (inClass : isRound root = true) :
    ∃ view, root.source.view [] = .ok view ∧ publicView root = view ∧
      view.body.steps.all isStep = true := by
  unfold isRound at inClass
  unfold publicView
  cases viewed : root.source.view [] with
  | error _ => rw [viewed] at inClass; cases inClass
  | ok view =>
    rw [viewed] at inClass
    simp only [Bool.and_eq_true] at inClass
    exact ⟨view, rfl, rfl, inClass.1.1.1⟩

/-- The public verifiers of a description of the class read no sequence round by round. -/
theorem readsNothing_of_isRound {root : ResolvedDescription} (inClass : isRound root = true)
    {mine : View} (viewed : root.source.view root.source.signature.verifiers = .ok mine) :
    mine.body.steps.all readsNothing = true := by
  unfold isRound at inClass
  split at inClass
  · have reads := (Bool.and_eq_true_iff.mp inClass).2
    unfold verifiersView at reads
    rw [viewed] at reads
    exact reads
  · cases inClass

/-- **The views of a group and of no role are paired**, from the values that a description starts
with, where the pairing takes the steps of the group and the steps of no role are those of a
round. Each view yields the output claim at its own position, and it is a value of its type that
everyone holds; the group has the positions of the results of its roles. -/
theorem paired_group {d : Description} {group : List Nat} {mine theirs : View}
    (viewed : d.view group = .ok mine) (shownAs : d.view [] = .ok theirs)
    (taken : mine.body.steps.all isTaken = true) (inClass : theirs.body.steps.all isStep = true) :
    ∃ (last : List Bound) (after later : GroupLevels) (claim own shown : Nat)
      (results kept others : List Nat),
      Paired d group.contains 0 (startOf d.signature)
        (GroupLevels.bindAll ⟨[], 0⟩ group.contains (startOf d.signature))
        (GroupLevels.bindAll ⟨[], 0⟩ ([] : List Nat).contains (startOf d.signature))
        mine.body.steps theirs.body.steps last after later ∧
      mine.body.results = own :: kept ∧ after.position claim = .ok own ∧
      after.marked ((List.range d.signature.roles.length).map group.contains) results =
        .ok kept ∧
      theirs.body.results = shown :: others ∧ later.position claim = .ok shown ∧
      Joint.matchesAt last .everyone claim d.signature.output = true := by
  unfold Description.view at viewed shownAs
  cases laidOut : d.layout with
  | error => rw [laidOut] at viewed; cases viewed
  | ok layout =>
  rw [laidOut] at viewed shownAs
  obtain ⟨joint, nodes, last, claim, results, typed, rfl, -, output⟩ := layout_root laidOut
  obtain ⟨after, position, kept, viewsMine, resultsMine, positionMine, keptMine⟩ :=
    view_root viewed
  obtain ⟨later, shown, others, viewsTheirs, resultsTheirs, positionTheirs, -⟩ :=
    view_root shownAs
  exact ⟨last, after, later, claim, position, shown, results, kept, others,
    paired_of_checked d _ 0 joint _ nodes last typed _ _ _ _ _ _ viewsMine viewsTheirs taken
      inClass, resultsMine, positionMine, keptMine, resultsTheirs, positionTheirs, output⟩

/-- **Where the view of one group of a description has no loop, no group reads a sequence round by
round.** -/
theorem readsNothing_of_loopless {d : Description} {group other : List Nat} {mine theirs : View}
    (viewed : d.view group = .ok mine) (shownAs : d.view other = .ok theirs)
    (absent : ∀ count held read round, .loop count held read round ∉ theirs.body.steps) :
    mine.body.steps.all readsNothing = true := by
  unfold Description.view at viewed shownAs
  cases laidOut : d.layout with
  | error => rw [laidOut] at viewed; cases viewed
  | ok layout =>
  rw [laidOut] at viewed shownAs
  obtain ⟨_, nodes, _, _, _, _, rfl, -, -⟩ := layout_root laidOut
  obtain ⟨_, _, _, viewsMine, -⟩ := view_root viewed
  obtain ⟨_, _, _, viewsTheirs, -⟩ := view_root shownAs
  refine List.all_eq_true.mpr fun step member => ?_
  cases step with
  | loop count held read round =>
    exact absurd member (loopless_of_views viewsMine viewsTheirs absent count held read round)
  | _ => rfl

variable {v : Vocabulary}

/-- **The public verifiers of a supported description have a view, and it only hears.** -/
theorem verifiers_view {root : ResolvedDescription} (supported : Supported v root) :
    ∃ mine, root.source.view root.source.signature.verifiers = .ok mine ∧
      Local.allPassive root.source.protocols mine.body.steps = .ok () := by
  obtain ⟨d, own, families, bindings, slots, packages, protocols⟩ := root
  have only := supported.2
  simp only [ResolvedDescription.passive, Bool.and_eq_true] at only
  have passive : d.passive = .ok () := ok_of_passed only.1
  unfold Description.passive at passive
  obtain ⟨layout, laidOut, passive⟩ := ok_of_bind passive
  dsimp only at passive
  split at passive
  swap
  · cases passive
  split at passive
  swap
  · cases passive
  rename_i mine viewed
  refine ⟨mine, ?_, passive⟩
  change d.view d.signature.verifiers = .ok mine
  unfold Description.view
  rw [laidOut]
  exact viewed

/-- **The view of the public verifiers of a supported description only hears.** -/
theorem passive_root {root : ResolvedDescription} (supported : Supported v root) {mine : View}
    (viewed : root.source.view root.source.signature.verifiers = .ok mine) :
    Local.allPassive root.source.protocols mine.body.steps = .ok () := by
  obtain ⟨found, viewedAs, passive⟩ := verifiers_view supported
  rw [viewedAs] at viewed
  cases viewed
  exact passive

/-- **The two views of a description of the class are paired**, from the values that it starts
with: the view of its public verifiers, which only hear, and the view of no role, whose steps are
those of a round. Each yields the output claim at its own position, and it is a value of its
type that everyone holds. -/
theorem paired_root {root : ResolvedDescription} (supported : Supported v root)
    (inClass : isRound root = true) :
    ∃ (mine : View) (last : List Bound) (after later : GroupLevels) (claim own shown : Nat)
      (results kept others : List Nat),
      root.source.view root.source.signature.verifiers = .ok mine ∧
      Paired root.source root.source.signature.verifiers.contains 0
        (startOf root.source.signature)
        (GroupLevels.bindAll ⟨[], 0⟩ root.source.signature.verifiers.contains
          (startOf root.source.signature))
        (GroupLevels.bindAll ⟨[], 0⟩ ([] : List Nat).contains (startOf root.source.signature))
        mine.body.steps (publicView root).body.steps last after later ∧
      mine.body.results = own :: kept ∧ after.position claim = .ok own ∧
      after.marked ((List.range root.source.signature.roles.length).map
        root.source.signature.verifiers.contains) results = .ok kept ∧
      (publicView root).body.results = shown :: others ∧ later.position claim = .ok shown ∧
      Joint.matchesAt last .everyone claim root.source.signature.output = true := by
  obtain ⟨theirs, shownAs, same, steps⟩ := view_of_isRound inClass
  obtain ⟨mine, viewed, passive⟩ := verifiers_view supported
  rw [same]
  obtain ⟨last, after, later, claim, own, shown, results, kept, others, paired⟩ :=
    paired_group viewed shownAs (taken_of_passive passive) steps
  exact ⟨mine, last, after, later, claim, own, shown, results, kept, others, viewed, paired⟩

end

end Demonstrandum.Source.Round
