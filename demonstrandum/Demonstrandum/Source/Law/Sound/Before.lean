module

public import Demonstrandum.Source.Law.Sound
import Demonstrandum.Source.Law.Sound.Nodes
import Demonstrandum.Source.Law.Whole.Called

/-!
# The relation before a node, computed from the relation after it

For soundness a relation goes from the end of a description to its start: what holds after a node,
with what the node checks, is what is owed before it. `before` computes it at each kind of node, and
`beforeAll` along a list. An author gives an invariant for each loop and the relations of each
protocol that is called (`Given`); the positions in the scope are the layout's and are written
nowhere else.

`NodeSound` says of one node that its meaning is sound from the relation after it to the computed
one before it, and that it starts at no coin; `NodesSound` the same of a list. A told check, a
shared computation and a step of a role's own have it with nothing asked. A call asks the callee's
evidence and one implication; a loop asks it of its body and two implications.

A block of coins ends where a message is heard. So where a part starts at a coin, its first coins
stand in the block of the coins before it, and the errors of the two parts add. `NodeOwed` and
`NodesOwed` are the same statements without the premise that nothing starts at a coin, with their
rules: a loop whose rounds may each start at a coin, at the sum of the errors of its rounds, and a
call of a protocol that may start at one.
-/

namespace Demonstrandum.Source.Law

open Quod Quod.Datum OracleSpec OracleComp

@[expose] public section

/-! ## Where no part starts at a coin -/

section Sound

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}

/-- What an author gives beside a layout, each by the path of the node (its place in its list,
then the places of the loops around it) and the indices of the loops around it: the invariant of a
loop, read at the loop's scope, a round and the carried values; and the relations of a called
protocol's claim and output, which may read the caller's scope. -/
structure Given (I : Interpretation vocabulary) (Kept : Type) where
  kept : List Nat → List Nat → Scope I Kept → Nat → Scope I Kept → Prop
  valid : List Nat → List Nat → Scope I Kept → Val I.carrier × Kept → Prop
  holds : List Nat → List Nat → Scope I Kept → Val I.carrier × Kept → Prop

/-- **The relation before a node**, from the relation after it. -/
def before (site : Site I Inner Message Kept) (author : Given I Kept) (path : List Nat) :
    LayoutNode → List Nat → (Scope I Kept → Prop) → Scope I Kept → Prop
  | .node (.shared action) _ _ _, indices, after => fun scope =>
    ∃ value, (judgedBy I (site.keeping.answers scope.2)
      (actionMeaning site.bench indices scope.1 action)).run.join = some value ∧
        after (value :: scope.1, scope.2)
  | .node (.tell check naturals arguments) _ _ _, indices, after => fun scope =>
    judgedBy I (site.keeping.answers scope.2)
      (callMeaning site.bench.environment site.bench.naturals indices scope.1 check naturals
        arguments >>= checked) = pure () ∧ after scope
  | .node (.loop _ carried _ _) _ _ _, indices, _ => fun scope =>
    author.kept path indices scope 0
      ((valuesAt scope.1 (carried.map (·.initial))).getD [], scope.2)
  | .node (.invoke _ _ _ claimAt _ _ _ _) _ _ _, indices, _ => fun scope =>
    ∃ claim, scope.1[claimAt]? = some claim ∧ author.valid path indices scope (claim, scope.2)
  | .node (.own _ _) _ _ _, _, after => fun scope => after (.tuple [] :: scope.1, scope.2)
  | .node (.perform _ _ _ _ _) _ _ _, _, after => fun scope =>
    after (.tuple [] :: scope.1, scope.2)
  | _, _, _ => fun _ => False

/-- **The relation before nodes in turn.** -/
def beforeAll (site : Site I Inner Message Kept) (author : Given I Kept) (path : List Nat) :
    Nat → List LayoutNode → List Nat → (Scope I Kept → Prop) → Scope I Kept → Prop
  | _, [], _, after => after
  | place, node :: rest, indices, after =>
    before site author (place :: path) node indices
      (beforeAll site author path (place + 1) rest indices after)

variable [∀ type, SampleableType (CoinOf I type)]

/-- A node is sound from the relation after it to the computed relation before it, at one bound,
and starts at no coin. -/
def NodeSound (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (author : Given I Kept) (largest : ENNReal) (path : List Nat) (node : LayoutNode)
    (indices : List Nat) (after : Scope I Kept → Prop) : Prop :=
  (meaning site children node indices).Sound (before site author path node indices after) after
      largest ∧
    ∀ scope, (meaning site children node indices scope).atCoin = false

/-- The same of nodes in turn. -/
def NodesSound (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (author : Given I Kept) (largest : ENNReal) (path : List Nat) (place : Nat)
    (nodes : List LayoutNode) (indices : List Nat) (after : Scope I Kept → Prop) : Prop :=
  (meaningAll site children nodes indices).Sound
      (beforeAll site author path place nodes indices after) after largest ∧
    ∀ scope, (meaningAll site children nodes indices scope).atCoin = false

variable {site : Site I Inner Message Kept} {children : Children I Message Kept}
  {author : Given I Kept} {largest : ENNReal} {path : List Nat} {indices : List Nat}
  {after : Scope I Kept → Prop}

theorem NodesSound.nil {place : Nat} :
    NodesSound site children author largest path place [] indices after :=
  ⟨(Whole.Sound.none site children indices after).within zero_le, atCoin_none site children indices⟩

theorem NodesSound.cons {place : Nat} {node : LayoutNode} {rest : List LayoutNode}
    (first : NodeSound site children author largest (place :: path) node indices
      (beforeAll site author path (place + 1) rest indices after))
    (others : NodesSound site children author largest path (place + 1) rest indices after) :
    NodesSound site children author largest path place (node :: rest) indices after :=
  ⟨Whole.Sound.consSame first.1 others.1 others.2, atCoin_cons first.2 others.2⟩

/-- **A told check** owes nothing more. -/
theorem NodeSound.tell {node : LayoutNode} {check : Nat} {naturals : List Size}
    {arguments : List Nat} {binds : List Bound} {wire : List Ty} {blocks : List LayoutBlock}
    (shape : node = .node (.tell check naturals arguments) binds wire blocks) :
    NodeSound site children author largest path node indices after := by
  subst shape
  exact ⟨(Whole.Sound.tell rfl fun _ passes held => ⟨passes, held⟩).within zero_le,
    atCoin_tell rfl⟩

/-- **A shared computation** owes nothing more. -/
theorem NodeSound.shared {node : LayoutNode} {action : Action} {binds : List Bound}
    {wire : List Ty} {blocks : List LayoutBlock}
    (shape : node = .node (.shared action) binds wire blocks) :
    NodeSound site children author largest path node indices after := by
  subst shape
  exact ⟨(Whole.Sound.shared rfl fun _ value computed held => ⟨value, computed, held⟩).within
    zero_le, atCoin_shared rfl⟩

/-- **A step of a role's own** owes nothing more: for the others it binds the empty tuple. -/
theorem NodeSound.own {node : LayoutNode} {role : Nat} {action : Action} {binds : List Bound}
    {wire : List Ty} {blocks : List LayoutBlock}
    (shape : node = .node (.own role action) binds wire blocks) :
    NodeSound site children author largest path node indices after := by
  subst shape
  refine ⟨(Whole.Sound.ofEnds fun scope steps told reached _ held => ?_).within zero_le,
    fun _ => rfl⟩
  have same := done_of_advance (show (Hearing.done
    (⟨(.tuple [] :: scope.1, scope.2), True, []⟩ : Told I Kept)).advance steps =
      some (.done told) from reached)
  subst same
  exact held

/-- **An operation of a role's own** owes nothing more. -/
theorem NodeSound.perform {node : LayoutNode} {role : Nat} {type : Ty} {key : OperationKey}
    {statics : StaticArgs} {arguments : List Nat} {binds : List Bound} {wire : List Ty}
    {blocks : List LayoutBlock}
    (shape : node = .node (.perform role type key statics arguments) binds wire blocks) :
    NodeSound site children author largest path node indices after := by
  subst shape
  refine ⟨(Whole.Sound.ofEnds fun scope steps told reached _ held => ?_).within zero_le,
    fun _ => rfl⟩
  have same := done_of_advance (show (Hearing.done
    (⟨(.tuple [] :: scope.1, scope.2), True, []⟩ : Told I Kept)).advance steps =
      some (.done told) from reached)
  subst same
  exact held

/-- **A call** owes the callee's evidence at the relations given, that the callee starts at no
coin, and one implication: the relation after the call gives the callee's relation of its
output. -/
theorem NodeSound.invoke {node : LayoutNode} {protocol : Nat} {naturals : List Size}
    {players : List Nat} {claimAt : Nat} {witnesses : List Nat} {output : Ty}
    {results : List Ty} {transcript : Ty} {binds : List Bound} {wire : List Ty}
    {blocks : List LayoutBlock} {sizes : List Nat} {child : Child I Message Kept}
    {played : List Bool}
    (shape : node = .node (.invoke protocol naturals players claimAt witnesses output results
      transcript) binds wire blocks)
    (sizing : naturals.mapM (sized site.bench.naturals indices) = .ok sizes)
    (found : children protocol sizes = some (child, played))
    (evidence : ∀ scope : Scope I Kept,
      Export child (fun claim (_ : Unit) => author.valid path indices scope claim)
        (fun output (_ : Unit) => author.holds path indices scope output))
    (below : ∀ scope claim steps, (evidence scope).error claim steps ≤ largest)
    (selected : ∀ claim, Selecting child (fun packet => (outputOf packet.1, packet.2)) claim)
    (hears : ∀ claim, (child.hearing claim).atCoin = false)
    (leaves : ∀ scope claim packet, scope.1[claimAt]? = some claim →
      after (calledScope played scope packet) →
        author.holds path indices scope (outputOf packet.1, packet.2)) :
    NodeSound site children author largest path node indices after := by
  subst shape
  exact ⟨Whole.Sound.invoke rfl sizing found evidence below selected
    (fun _ claim found valid => ⟨claim, found, valid⟩) leaves,
    atCoin_invoke rfl sizing found hears⟩

omit [∀ type, SampleableType (CoinOf I type)] in
/-- A loop starts at no coin where its body at no round below the count does. -/
theorem atCoin_loop {node : LayoutNode} {bound : Size} {carried : List Carried}
    {over : List Nat} {inner : Protocol} {binds : List Bound} {wire : List Ty}
    {body : LayoutBlock} {count : Nat}
    (shape : node = .node (.loop bound carried over inner) binds wire [body])
    (counted : sized site.bench.naturals indices bound = .ok count)
    (start : ∀ round scope, round < count →
      (meaningBlock site children body (round :: (count - round - 1) :: indices) scope).atCoin =
        false) :
    ∀ scope, (meaning site children node indices scope).atCoin = false := by
  subst shape
  rw [meaning]
  · intro scope
    unfold Whole.rounds
    rw [Hearing.atCoin_map]
    exact roundsFrom_atCoin _ _ _ count start _ _ _ (by omega)
  · exact counted

/-- **A loop** owes the same of its body at each round below the count, from the invariant at the
next round, and two implications: the body's relation before gives the invariant at the round, and
the relation after the loop gives the invariant at the count.

What the author says of the nodes of the body may be chosen at the scope around the loop
(`within`): a relation of a call inside can then name a value of that scope, as the invariant
does. The body runs from that scope at every round, with the items of the round before it, so its
nodes are asked for at each scope around on its own. -/
theorem NodeSound.loopWithin {node : LayoutNode} {bound : Size} {carried : List Carried}
    {over : List Nat} {inner : Protocol} {binds : List Bound} {wire : List Ty}
    {nodes : List LayoutNode} {results : List Nat} {count : Nat}
    (within : Scope I Kept → Given I Kept)
    (shape : node = .node (.loop bound carried over inner) binds wire [.mk nodes results])
    (counted : sized site.bench.naturals indices bound = .ok count)
    (body : ∀ (scope : Scope I Kept) (round : Nat), round < count →
      NodesSound site children (within scope) largest path 0 nodes
        (round :: (count - round - 1) :: indices)
        (fun inner => author.kept path indices scope (round + 1)
          ((valuesAt inner.1 results).getD [], inner.2)))
    (steps : ∀ (scope : Scope I Kept) (round : Nat) (state : Scope I Kept), round < count →
      beforeAll site (within scope) path 0 nodes (round :: (count - round - 1) :: indices)
          (fun inner => author.kept path indices scope (round + 1)
            ((valuesAt inner.1 results).getD [], inner.2))
          (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2) →
        author.kept path indices scope round state)
    (leaves : ∀ (scope last : Scope I Kept) (fields : List (Val I.carrier)),
      after (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        author.kept path indices scope count last) :
    NodeSound site children author largest path node indices after := by
  subst shape
  have start : ∀ round scope, round < count → (meaningBlock site children (.mk nodes results)
      (round :: (count - round - 1) :: indices) scope).atCoin = false :=
    fun round scope below => atCoin_block rfl (body scope round below).2 scope
  refine ⟨Whole.Sound.loop rfl counted (author.kept path indices)
    (fun scope round state below => ?_) start (fun _ held => held) leaves,
    atCoin_loop rfl counted start⟩
  exact ((Whole.Sound.block rfl (body scope round below).1) _).weaken
    (steps scope round state below) (fun _ won => won) le_rfl

/-- **A loop**, where the author says the same of the body's nodes at every scope around. -/
theorem NodeSound.loop {node : LayoutNode} {bound : Size} {carried : List Carried}
    {over : List Nat} {inner : Protocol} {binds : List Bound} {wire : List Ty}
    {nodes : List LayoutNode} {results : List Nat} {count : Nat}
    (shape : node = .node (.loop bound carried over inner) binds wire [.mk nodes results])
    (counted : sized site.bench.naturals indices bound = .ok count)
    (body : ∀ (scope : Scope I Kept) (round : Nat), round < count →
      NodesSound site children author largest path 0 nodes
        (round :: (count - round - 1) :: indices)
        (fun inner => author.kept path indices scope (round + 1)
          ((valuesAt inner.1 results).getD [], inner.2)))
    (steps : ∀ (scope : Scope I Kept) (round : Nat) (state : Scope I Kept), round < count →
      beforeAll site author path 0 nodes (round :: (count - round - 1) :: indices)
          (fun inner => author.kept path indices scope (round + 1)
            ((valuesAt inner.1 results).getD [], inner.2))
          (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2) →
        author.kept path indices scope round state)
    (leaves : ∀ (scope last : Scope I Kept) (fields : List (Val I.carrier)),
      after (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        author.kept path indices scope count last) :
    NodeSound site children author largest path node indices after :=
  .loopWithin (fun _ => author) shape counted body steps leaves

/-- **The root**: an export of the interaction of nodes from a claim, at the computed relation
read at the scope that the claim starts. -/
noncomputable def NodesSound.plain {nodes : List LayoutNode}
    {site : Site I Inner Message Unit} {children : Children I Message Unit}
    {author : Given I Unit} (roles position : Nat)
    (sound : NodesSound site children author largest [] 0 nodes [] fun _ => True) :
    Export (Whole.plain (meaningAll site children nodes []) roles position)
      (fun claim (_ : Unit) => beforeAll site author [] 0 nodes [] (fun _ => True)
        ((claim :: List.replicate roles (.tuple [])).reverse, ()))
      (fun _ (_ : Unit) => True) :=
  Whole.Sound.plain roles position sound.1

/-! ### Positions that the rules name -/

omit [∀ type, SampleableType (CoinOf I type)] in
/-- The one value at a position. -/
theorem valuesAt_one {values : List (Val I.carrier)} {position : Nat} {value : Val I.carrier}
    (found : values[position]? = some value) : (valuesAt values [position]).getD [] = [value] := by
  simp [valuesAt, found]

omit [∀ type, SampleableType (CoinOf I type)] in
/-- After a call the output stands behind one value a role. -/
theorem calledScope_output {played : List Bool} {position : Nat}
    (long : played.length = position) (scope : Scope I Kept) (packet : Val I.carrier × Kept) :
    (calledScope played scope packet).1[position]? = some (outputOf packet.1) := by
  subst long
  unfold calledScope
  rw [List.getElem?_append_right (by simp [spread_length])]
  simp [spread_length]

end Sound

/-! ## Where a part may start at a coin -/

section Owed

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary} {Inner Message Kept : Type}
  [∀ type, SampleableType (CoinOf I type)]

/-! ### A loop -/

/-- **The rounds from a state owe what is kept at their first round, at the errors of the rounds
added**, where the body of each round below the count owes what is kept at its round from what is
kept at the next. A round may start at a coin. -/
theorem owes_roundsAdded (body : Nat → Whole I Message Kept) (outer : Nat → List (Val I.carrier))
    (nextOf : Scope I Kept → List (Val I.carrier)) (kept : Nat → Scope I Kept → Prop)
    (each : ENNReal) (count : Nat)
    (one : ∀ round state, round < count →
      Owes (body round (state.1.reverse ++ outer round, state.2))
      (fun told => told.holds ∧ kept (round + 1) (nextOf told.scope, told.scope.2))
      (kept round state) each) :
    ∀ rounds first state, first + rounds ≤ count →
      Owes (Whole.roundsFrom body outer nextOf rounds first state)
        (fun last => last.2.1 ∧ kept (first + rounds) last.1) (kept first state) (rounds * each)
  | 0, first, state, _ => (Owes.ofWins fun path last reached won => by
      cases path with
      | nil => cases reached; exact won.2
      | cons step rest => cases step <;> simp [Whole.roundsFrom, Hearing.advance] at reached).weaken
        id (fun _ won => won) zero_le
  | rounds + 1, first, state, within => by
    unfold Whole.roundsFrom
    refine (Owes.bind (latter := rounds * each) (one first state (by omega)) fun told =>
      Owes.map _ ?_).weaken id (fun _ won => won) (le_of_eq ?_)
    · exact ((owes_roundsAdded body outer nextOf kept each count one rounds (first + 1)
        _ (by omega)).given told.holds).weaken (fun held => held)
        (fun _ won => ⟨won.1.1, won.1.2, by
          have last := won.2
          rwa [show first + (rounds + 1) = first + 1 + rounds by omega] at last⟩) le_rfl
    · push_cast
      ring

/-- **A loop whose rounds may start at a coin**, from what is kept at each round: the errors of
its rounds add. -/
theorem Whole.Sound.roundsAdded {body : Nat → Whole I Message Kept} {count : Nat}
    {over : List Nat} {startOf nextOf : Scope I Kept → List (Val I.carrier)}
    {before after : Scope I Kept → Prop} {each : ENNReal}
    (kept : Scope I Kept → Nat → Scope I Kept → Prop)
    (one : ∀ scope round state, round < count →
      Owes (body round
          (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2))
        (fun told => told.holds ∧ kept scope (round + 1) (nextOf told.scope, told.scope.2))
        (kept scope round state) each)
    (enters : ∀ scope, kept scope 0 (startOf scope, scope.2) → before scope)
    (leaves : ∀ scope (last : Scope I Kept) (fields : List (Val I.carrier)),
      after (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        kept scope count last) :
    (Whole.rounds body count over startOf nextOf).Sound before after (count * each) :=
  fun scope => by
    unfold Whole.rounds
    refine Owes.map _ ?_
    exact (owes_roundsAdded body _ nextOf (kept scope) each count (one scope) count 0
      _ (by omega)).weaken (enters scope)
      (fun last won => ⟨won.1, by rw [Nat.zero_add]; exact leaves scope last.1 last.2.2 won.2⟩)
      le_rfl

/-- **The loop of a layout whose rounds may start at a coin.** -/
theorem Whole.Sound.loopAdded {site : Site I Inner Message Kept}
    {children : Children I Message Kept} {node : LayoutNode} {indices : List Nat} {bound : Size}
    {carried : List Carried} {over : List Nat} {inner : Protocol} {binds : List Bound}
    {wire : List Ty} {body : LayoutBlock} {count : Nat}
    (shape : node = .node (.loop bound carried over inner) binds wire [body])
    (counted : sized site.bench.naturals indices bound = .ok count)
    {before after : Scope I Kept → Prop} {each : ENNReal}
    (kept : Scope I Kept → Nat → Scope I Kept → Prop)
    (one : ∀ scope round state, round < count →
      Owes (meaningBlock site children body (round :: (count - round - 1) :: indices)
          (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2))
        (fun told => told.holds ∧
          kept scope (round + 1) ((valuesAt told.scope.1 (yields body)).getD [], told.scope.2))
        (kept scope round state) each)
    (enters : ∀ scope : Scope I Kept,
      kept scope 0 ((valuesAt scope.1 (carried.map (·.initial))).getD [], scope.2) → before scope)
    (leaves : ∀ scope (last : Scope I Kept) (fields : List (Val I.carrier)),
      after (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        kept scope count last) :
    (meaning site children node indices).Sound before after (count * each) := by
  subst shape
  rw [meaning]
  · exact Whole.Sound.roundsAdded kept one enters leaves
  · exact counted

/-! ### Nodes -/

/-- A node is sound from the relation after it to the computed relation before it, at one bound,
wherever it starts. -/
def NodeOwed (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (author : Given I Kept) (largest : ENNReal) (path : List Nat) (node : LayoutNode)
    (indices : List Nat) (after : Scope I Kept → Prop) : Prop :=
  (meaning site children node indices).Sound (before site author path node indices after) after
    largest

/-- The same of nodes in turn. -/
def NodesOwed (site : Site I Inner Message Kept) (children : Children I Message Kept)
    (author : Given I Kept) (largest : ENNReal) (path : List Nat) (place : Nat)
    (nodes : List LayoutNode) (indices : List Nat) (after : Scope I Kept → Prop) : Prop :=
  (meaningAll site children nodes indices).Sound
    (beforeAll site author path place nodes indices after) after largest

variable {site : Site I Inner Message Kept} {children : Children I Message Kept}
  {author : Given I Kept} {largest : ENNReal} {path : List Nat} {indices : List Nat}
  {after : Scope I Kept → Prop}

/-- A node that starts at no coin is sound wherever it starts. -/
theorem NodeSound.owed {node : LayoutNode}
    (sound : NodeSound site children author largest path node indices after) :
    NodeOwed site children author largest path node indices after :=
  sound.1

/-- The same of nodes in turn. -/
theorem NodesSound.owed {place : Nat} {nodes : List LayoutNode}
    (sound : NodesSound site children author largest path place nodes indices after) :
    NodesOwed site children author largest path place nodes indices after :=
  sound.1

/-- A larger bound. -/
theorem NodeOwed.within {node : LayoutNode} {larger : ENNReal}
    (sound : NodeOwed site children author largest path node indices after)
    (above : largest ≤ larger) : NodeOwed site children author larger path node indices after :=
  Whole.Sound.within sound above

/-- A larger bound, of nodes that start at no coin. -/
theorem NodesSound.within {place : Nat} {nodes : List LayoutNode} {larger : ENNReal}
    (sound : NodesSound site children author largest path place nodes indices after)
    (above : largest ≤ larger) :
    NodesSound site children author larger path place nodes indices after :=
  ⟨Whole.Sound.within sound.1 above, sound.2⟩

/-- A larger bound, of nodes wherever they start. -/
theorem NodesOwed.within {place : Nat} {nodes : List LayoutNode} {larger : ENNReal}
    (sound : NodesOwed site children author largest path place nodes indices after)
    (above : largest ≤ larger) :
    NodesOwed site children author larger path place nodes indices after :=
  Whole.Sound.within sound above

/-- **A node that may start at a coin, before nodes that start at none**: one bound for all, since
the coins of the node stand in no block of the nodes after it. -/
theorem NodesOwed.cons {place : Nat} {node : LayoutNode} {rest : List LayoutNode}
    (first : NodeOwed site children author largest (place :: path) node indices
      (beforeAll site author path (place + 1) rest indices after))
    (others : NodesSound site children author largest path (place + 1) rest indices after) :
    NodesOwed site children author largest path place (node :: rest) indices after :=
  Whole.Sound.consSame first others.1 others.2

/-- **A node before nodes that may start at a coin**: the errors add. -/
theorem NodesOwed.consAdded {place : Nat} {node : LayoutNode} {rest : List LayoutNode}
    {former latter : ENNReal}
    (first : NodeOwed site children author former (place :: path) node indices
      (beforeAll site author path (place + 1) rest indices after))
    (others : NodesOwed site children author latter path (place + 1) rest indices after) :
    NodesOwed site children author (former + latter) path place (node :: rest) indices after :=
  Whole.Sound.cons first others

/-- **A node that loses nothing, before nodes that may start at a coin**: the bound of those. -/
theorem NodesOwed.consFree {place : Nat} {node : LayoutNode} {rest : List LayoutNode}
    (first : NodeOwed site children author 0 (place :: path) node indices
      (beforeAll site author path (place + 1) rest indices after))
    (others : NodesOwed site children author largest path (place + 1) rest indices after) :
    NodesOwed site children author largest path place (node :: rest) indices after := by
  have added := NodesOwed.consAdded first others
  rwa [zero_add] at added

/-- **A call of a protocol that may start at a coin** owes the callee's evidence at the relations
given and one implication: the relation after the call gives the callee's relation of its
output. -/
theorem NodeOwed.invoke {node : LayoutNode} {protocol : Nat} {naturals : List Size}
    {players : List Nat} {claimAt : Nat} {witnesses : List Nat} {output : Ty}
    {results : List Ty} {transcript : Ty} {binds : List Bound} {wire : List Ty}
    {blocks : List LayoutBlock} {sizes : List Nat} {child : Child I Message Kept}
    {played : List Bool}
    (shape : node = .node (.invoke protocol naturals players claimAt witnesses output results
      transcript) binds wire blocks)
    (sizing : naturals.mapM (sized site.bench.naturals indices) = .ok sizes)
    (found : children protocol sizes = some (child, played))
    (evidence : ∀ scope : Scope I Kept,
      Export child (fun claim (_ : Unit) => author.valid path indices scope claim)
        (fun output (_ : Unit) => author.holds path indices scope output))
    (below : ∀ scope claim steps, (evidence scope).error claim steps ≤ largest)
    (selected : ∀ claim, Selecting child (fun packet => (outputOf packet.1, packet.2)) claim)
    (leaves : ∀ scope claim packet, scope.1[claimAt]? = some claim →
      after (calledScope played scope packet) →
        author.holds path indices scope (outputOf packet.1, packet.2)) :
    NodeOwed site children author largest path node indices after := by
  subst shape
  exact Whole.Sound.invoke rfl sizing found evidence below selected
    (fun _ claim found valid => ⟨claim, found, valid⟩) leaves

/-- **A loop whose rounds may start at a coin** owes the same of its body at each round below the
count, from the invariant at the next round, and two implications as `NodeSound.loop` does.
Its bound is the bound of a round as many times as there are rounds. -/
theorem NodeOwed.loopAdded {node : LayoutNode} {bound : Size} {carried : List Carried}
    {over : List Nat} {inner : Protocol} {binds : List Bound} {wire : List Ty}
    {nodes : List LayoutNode} {results : List Nat} {count : Nat} {each : ENNReal}
    (within : Scope I Kept → Given I Kept)
    (shape : node = .node (.loop bound carried over inner) binds wire [.mk nodes results])
    (counted : sized site.bench.naturals indices bound = .ok count)
    (body : ∀ (scope : Scope I Kept) (round : Nat), round < count →
      NodesOwed site children (within scope) each path 0 nodes
        (round :: (count - round - 1) :: indices)
        (fun inner => author.kept path indices scope (round + 1)
          ((valuesAt inner.1 results).getD [], inner.2)))
    (steps : ∀ (scope : Scope I Kept) (round : Nat) (state : Scope I Kept), round < count →
      beforeAll site (within scope) path 0 nodes (round :: (count - round - 1) :: indices)
          (fun inner => author.kept path indices scope (round + 1)
            ((valuesAt inner.1 results).getD [], inner.2))
          (state.1.reverse ++ ((itemsOf scope.1 over round).reverse ++ scope.1), state.2) →
        author.kept path indices scope round state)
    (leaves : ∀ (scope last : Scope I Kept) (fields : List (Val I.carrier)),
      after (.sequence fields.toArray :: last.1.reverse ++ scope.1, last.2) →
        author.kept path indices scope count last) :
    NodeOwed site children author (count * each) path node indices after := by
  subst shape
  refine Whole.Sound.loopAdded rfl counted (author.kept path indices)
    (fun scope round state below => ?_) (fun _ held => held) leaves
  exact ((Whole.Sound.block rfl (body scope round below)) _).weaken
    (steps scope round state below) (fun _ won => won) le_rfl

/-- **The root**: an export of the interaction of nodes from a claim, wherever the nodes start. -/
noncomputable def NodesOwed.plain {nodes : List LayoutNode}
    {site : Site I Inner Message Unit} {children : Children I Message Unit}
    {author : Given I Unit} (roles position : Nat)
    (sound : NodesOwed site children author largest [] 0 nodes [] fun _ => True) :
    Export (Whole.plain (meaningAll site children nodes []) roles position)
      (fun claim (_ : Unit) => beforeAll site author [] 0 nodes [] (fun _ => True)
        ((claim :: List.replicate roles (.tuple [])).reverse, ()))
      (fun _ (_ : Unit) => True) :=
  Whole.Sound.plain roles position sound

end Owed

end

end Demonstrandum.Source.Law
