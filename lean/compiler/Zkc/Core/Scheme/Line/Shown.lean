module

public import Zkc.Core.Scheme.Line.Telling
public import Zkc.Core.Meaning.Occurrences
public import Zkc.Core.Meaning.ShapeEvents

@[expose] public section

/-!
What a telling line shows of a protocol, on every path.

A typed protocol's own events are events of its shape at occurrences of the program
(`GOp.OfShape`, by `Marked.ofShape`), and for a straight shape they are the shape's in order
(`GOp.NextOf`, by `Marked.inOrder`): two automata over events that the protocol with its
marks follows. Under a telling line the events are others: a coin of the verifier that the
prover hears is drawn by the line and told by each role. Three automata say what the events
under the line are, and the protocol under the line follows each, lifted from the protocol's
own by the line's facts at one clause (`Telling.onProtocol_flow`, `Telling.onProtocol_told`,
`Telling.onProtocol_given`):

- every flow is a flow of the shape at an occurrence of the program, or is to nobody at an
  occurrence that a line added (`GOp.ShownOf`, `Telling.shows`);
- the two roles' tells are paired: a tell of the prover is followed by the verifier's tell of
  the same value at the same slot, with no message of the prover to the verifier between
  (`Tells.allowed`, `Telling.pairs`);
- on a straight shape, the messages of the prover to the verifier that a predicate does not
  skip and the prover's tells at the slots that another carries come in the order of the
  shape's events (`Held.allowed`, `Telling.orders`).

With no line the protocol follows the three as it is (`Marked.shows_written`,
`Marked.pairs_written`, `Marked.orders_written`, the last where no coin of the verifier is
heard by the prover): an authored scheme has no line. What each automaton says of one event of
the program is stated once (`Tells.flow_written`, `Held.flow_written`) and read in both.

Each automaton is left where it is by a value that the world gives, so the same holds of the
protocol under the line at a numbering of its attempts (`Marked.atAttemptsFrom_follows`) and
resolved as written (`Marked.plain_follows`). Nothing here names a record: the predicates of
the third are a record's tables, read where the record is.
-/

namespace Zkc.Core

section
variable {V : Vocabulary} {M : Model V}

/-! ## A typed protocol's own events -/

/-- An event at an occurrence of the program that is an event of a list of a shape's events:
at its site, of its type and its class. -/
def GOp.OfShape (events : List (ShapeEvent V)) (op : GOp M) : Prop :=
  (GOp.occurrence M op).OfProgram ∧ GOp.MatchesShape M events op

/-- An event above every line that is an event of a list of a shape's events. An event of the
shape at an occurrence of the program is one (`GOp.OfShape.unlined`), and so is a coin of the
shape at its occurrence under the frame of an attempt, where a numbering of a role's attempts
asks it. -/
def GOp.OfShapeUnlined (events : List (ShapeEvent V)) (op : GOp M) : Prop :=
  (GOp.occurrence M op).Unlined ∧ GOp.MatchesShape M events op

theorem GOp.OfShape.unlined {events : List (ShapeEvent V)} {op : GOp M}
    (ofShape : GOp.OfShape events op) : GOp.OfShapeUnlined events op :=
  ⟨Occurrence.unlined_ofProgram ofShape.1, ofShape.2⟩

/-- **A protocol whose events are a shape's, at occurrences that a condition holds of, has both
at each event**, whatever the replies. -/
theorem Protocol.each_matchesShape {A : Type} {events : List (ShapeEvent V)}
    {P : Occurrence → Prop} :
    ∀ (p : Protocol M A), Protocol.MatchesShape M events p → Protocol.OccsIn M P p →
      p.Each (fun _ _ => True)
        (fun op => P (GOp.occurrence M op) ∧ GOp.MatchesShape M events op) (fun _ => True)
        (fun _ => True)
  | .done _, _, _ => trivial
  | .halt _, _, _ => trivial
  | .call _ k, ⟨matches_, later⟩, ⟨here, after⟩ =>
      ⟨⟨here, matches_⟩, fun v _ => Protocol.each_matchesShape (k v) (later v) (after v)⟩

/-- **A protocol with marks whose events are a shape's, at occurrences of the program, follows
the automaton of one state that says so.** -/
theorem Marked.ofShape {A : Type} {events : List (ShapeEvent V)} :
    ∀ (p : Marked M A), Marked.MatchesShape M events p →
      p.OccsAll (MarkedOp.occurrence M) Occurrence.OfProgram →
      Process.Follows (fun _ _ => True)
        (MarkedOp.allowedBy fun (_ : Unit) => GOp.OfShape (M := M) events)
        (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) () p
  | .done _, _, _ => trivial
  | .halt _, _, _ => trivial
  | .call (.event _) k, ⟨here, later⟩, ⟨occurs, more⟩ =>
      ⟨⟨occurs _ rfl, here⟩, fun v _ => Marked.ofShape (k v) (later v trivial) (more v)⟩
  | .call (.begin _ _) k, ⟨_, later⟩, ⟨_, more⟩ =>
      ⟨trivial, fun n _ => Marked.ofShape (k n) (later n trivial) (more n)⟩
  | .call (.settle _ _) k, ⟨_, later⟩, ⟨_, more⟩ =>
      ⟨trivial, fun u _ => Marked.ofShape (k u) (later u trivial) (more u)⟩

/-- An event at an occurrence of the program that is the first of a list of a shape's
events. -/
def GOp.NextOf (events : List (ShapeEvent V)) (op : GOp M) : Prop :=
  (GOp.occurrence M op).OfProgram ∧ ∃ e rest, events = e :: rest ∧ GOp.MatchesShape M [e] op

/-- **A protocol with marks that has the events of a list in order, at occurrences of the
program, follows the automaton whose state is what is left of the list.** -/
theorem Marked.inOrder {A : Type} :
    ∀ (p : Marked M A) (events : List (ShapeEvent V)), Marked.FollowsEvents M events p →
      p.OccsAll (MarkedOp.occurrence M) Occurrence.OfProgram →
      Process.Follows (fun _ _ => True) (MarkedOp.allowedBy (GOp.NextOf (M := M)))
        (MarkedOp.nextBy fun left _ _ => left.tail) (fun left _ => left = [])
        (fun _ _ => True) events p
  | .done _, [], _, _ => rfl
  | .done _, _ :: _, order, _ => nomatch order
  | .halt _, _, _, _ => trivial
  | .call (.begin _ _) k, events, order, ⟨_, more⟩ => by
      unfold Marked.FollowsEvents at order
      exact ⟨trivial, fun n _ => Marked.inOrder (k n) events (order n) (more n)⟩
  | .call (.settle _ _) k, events, order, ⟨_, more⟩ => by
      unfold Marked.FollowsEvents at order
      exact ⟨trivial, fun u _ => Marked.inOrder (k u) events order (more u)⟩
  | .call (.event (.flow kind giver getters at_ τ x)) k, e :: rest, order, ⟨occurs, more⟩ => by
      unfold Marked.FollowsEvents at order
      obtain ⟨atSite, ofType, ofOperands, ofClass, later⟩ := order
      exact ⟨⟨occurs _ rfl, e, rest, rfl, e, List.mem_singleton_self e, atSite, ofType, ofOperands,
          ofClass⟩,
        fun u _ => Marked.inOrder (k u) rest later (more u)⟩
  | .call (.event (.given kind owner hearers at_ ins payload τ)) k, e :: rest, order,
      ⟨occurs, more⟩ => by
      unfold Marked.FollowsEvents at order
      obtain ⟨atSite, ofType, ofOperands, ofClass, later⟩ := order
      exact ⟨⟨occurs _ rfl, e, rest, rfl, e, List.mem_singleton_self e, atSite, ofType, ofOperands,
          ofClass⟩,
        fun v _ => Marked.inOrder (k v) rest (later v) (more v)⟩
  | .call (.event (.flow ..)) _, [], order, _ => by
      unfold Marked.FollowsEvents at order
      exact order.elim
  | .call (.event (.given ..)) _, [], order, _ => by
      unfold Marked.FollowsEvents at order
      exact order.elim

/-! ## The automata of what is shown -/

/-- **A flow under a telling line**: a flow of the shape at an occurrence of the program, or
one to nobody at an occurrence that a line added. A value that the world gives is not
described. -/
def GOp.ShownOf (events : List (ShapeEvent V)) : GOp M → Prop
  | .flow kind giver getters at_ τ _ =>
      (at_.OfProgram ∧
        ∃ e ∈ events, e.site = at_.site ∧ e.τ = τ ∧ e.cls = .flow kind giver getters) ∨
        (getters = [] ∧ at_.addedByLine = true)
  | .given .. => True

/-- What the prover told and the verifier has not yet: the slot that it was added at, and the
value. -/
abbrev Tells.State (M : Model V) : Type := Option (Slot × ((τ : V.Ty) × M.Val τ))

/-- **The automaton of the tells**: a message of the prover to the verifier and a tell of the
prover come with nothing told ahead; a tell of the verifier is the one told ahead, at its slot
and of its value. -/
def Tells.allowed (prover verifier : Role) : Tells.State M → GOp M → Prop
  | ahead, .flow _ giver getters at_ τ x =>
      if giver = prover ∧ verifier ∈ getters then ahead = none
      else if getters = [] ∧ at_.addedByLine = true then
        (giver = prover → ahead = none) ∧
          (giver = verifier → ahead = some (at_.slot.addedAt, ⟨τ, x⟩))
      else True
  | _, .given .. => True

/-- How the tells move: a tell of the prover is told ahead, the verifier's tell answers it. -/
def Tells.next (prover verifier : Role) :
    Tells.State M → (op : GOp M) → (GSig M).Reply op → Tells.State M
  | ahead, .flow _ giver getters at_ τ x, _ =>
      if giver = prover ∧ verifier ∈ getters then ahead
      else if getters = [] ∧ at_.addedByLine = true then
        if giver = prover then some (at_.slot.addedAt, ⟨τ, x⟩)
        else if giver = verifier then none
        else ahead
      else ahead
  | ahead, .given .., _ => ahead

/-- **The automaton of what a proof holds**, on what is left of a list of slots and types: a
message of the prover to the verifier that `skips` does not skip is the first that is left, at
its slot and of its type; a tell of the prover at a slot that `carries` carries is the first
that is left, at the slot that it was added at. -/
def Held.allowed (prover verifier : Role) (skips carries : Slot → V.Ty → Bool) :
    List (Slot × V.Ty) → GOp M → Prop
  | left, .flow _ giver getters at_ τ _ =>
      if giver = prover ∧ verifier ∈ getters then
        skips at_.slot τ = false → ∃ rest, left = (at_.slot, τ) :: rest
      else if giver = prover ∧ getters = [] ∧ at_.addedByLine = true then
        carries at_.slot.addedAt τ = true → ∃ rest, left = (at_.slot.addedAt, τ) :: rest
      else True
  | _, .given .. => True

/-- How what is left moves: by a message that is held, and by a tell that is carried. -/
def Held.next (prover verifier : Role) (skips carries : Slot → V.Ty → Bool) :
    List (Slot × V.Ty) → (op : GOp M) → (GSig M).Reply op → List (Slot × V.Ty)
  | left, .flow _ giver getters at_ τ _, _ =>
      if giver = prover ∧ verifier ∈ getters then
        if skips at_.slot τ = false then left.tail else left
      else if giver = prover ∧ getters = [] ∧ at_.addedByLine = true then
        if carries at_.slot.addedAt τ = true then left.tail else left
      else left
  | left, .given .., _ => left

/-- **What a proof holds at an event of a shape**: a message of the prover to the verifier
that `skips` does not skip, and a coin of the verifier that the prover hears at a slot that
`carries` carries, by the slot of its site and its type. -/
def Held.ofEvent (prover verifier : Role) (skips carries : Slot → V.Ty → Bool)
    (e : ShapeEvent V) : Option (Slot × V.Ty) :=
  match e.cls with
  | .flow _ giver getters =>
      if giver = prover ∧ verifier ∈ getters ∧ skips (Slot.ofSite e.site) e.τ = false then
        some (Slot.ofSite e.site, e.τ)
      else none
  | .given (.coin _) owner hearers =>
      if owner = verifier ∧ prover ∈ hearers ∧ carries (Slot.ofSite e.site) e.τ = true then
        some (Slot.ofSite e.site, e.τ)
      else none
  | .given (.request _) _ _ => none

/-- What a proof holds at a flow of a shape. -/
theorem Held.ofEvent_flow {prover verifier : Role} {skips carries : Slot → V.Ty → Bool}
    {e : ShapeEvent V} {kind : FlowKind} {giver : Role} {getters : List Role}
    (cls : e.cls = .flow kind giver getters) :
    Held.ofEvent prover verifier skips carries e =
      if giver = prover ∧ verifier ∈ getters ∧ skips (Slot.ofSite e.site) e.τ = false then
        some (Slot.ofSite e.site, e.τ)
      else none := by
  unfold Held.ofEvent
  rw [cls]

/-- What a proof holds at a coin of a shape. -/
theorem Held.ofEvent_coin {prover verifier : Role} {skips carries : Slot → V.Ty → Bool}
    {e : ShapeEvent V} {law : V.LawKey} {owner : Role} {hearers : List Role}
    (cls : e.cls = .given (.coin law) owner hearers) :
    Held.ofEvent prover verifier skips carries e =
      if owner = verifier ∧ prover ∈ hearers ∧ carries (Slot.ofSite e.site) e.τ = true then
        some (Slot.ofSite e.site, e.τ)
      else none := by
  unfold Held.ofEvent
  rw [cls]

/-- A proof holds nothing at a request of a shape. -/
theorem Held.ofEvent_request {prover verifier : Role} {skips carries : Slot → V.Ty → Bool}
    {e : ShapeEvent V} {service : Key} {owner : Role} {hearers : List Role}
    (cls : e.cls = .given (.request service) owner hearers) :
    Held.ofEvent prover verifier skips carries e = none := by
  unfold Held.ofEvent
  rw [cls]

/-- What a list of a shape's events holds: what its first holds, then what the rest hold. -/
theorem Held.filterMap_cons (prover verifier : Role) (skips carries : Slot → V.Ty → Bool)
    (e : ShapeEvent V) (rest : List (ShapeEvent V)) :
    (e :: rest).filterMap (Held.ofEvent prover verifier skips carries) =
      (Held.ofEvent prover verifier skips carries e).toList ++
        rest.filterMap (Held.ofEvent prover verifier skips carries) := by
  rw [List.filterMap_cons]
  cases Held.ofEvent prover verifier skips carries e <;> rfl

/-- What a proof holds at an event is at the slot of the event's site. -/
theorem Held.ofEvent_slot {prover verifier : Role} {skips carries : Slot → V.Ty → Bool}
    {e : ShapeEvent V} {held : Slot × V.Ty}
    (found : Held.ofEvent prover verifier skips carries e = some held) :
    held.1 = Slot.ofSite e.site := by
  unfold Held.ofEvent at found
  split at found
  · split at found
    · cases found; rfl
    · cases found
  · split at found
    · cases found; rfl
    · cases found
  · cases found

/-- **What the events of distinct sites hold is at distinct slots.** -/
theorem Held.slots_distinct (prover verifier : Role) (skips carries : Slot → V.Ty → Bool) :
    ∀ (events : List (ShapeEvent V)), (events.map (·.site)).Nodup →
      ((events.filterMap (Held.ofEvent prover verifier skips carries)).map (·.1)).Nodup
  | [], _ => List.nodup_nil
  | e :: rest, distinct => by
      obtain ⟨fresh, more⟩ := List.nodup_cons.mp distinct
      have tail := Held.slots_distinct prover verifier skips carries rest more
      rw [Held.filterMap_cons]
      cases found : Held.ofEvent prover verifier skips carries e with
      | none => exact tail
      | some held =>
          refine List.nodup_cons.mpr ⟨fun again => ?_, tail⟩
          obtain ⟨other, inside, same⟩ := List.mem_map.mp again
          obtain ⟨e', within, found'⟩ := List.mem_filterMap.mp inside
          have slots : Slot.ofSite e'.site = Slot.ofSite e.site :=
            (Held.ofEvent_slot found').symm.trans (same.trans (Held.ofEvent_slot found))
          have sites : e'.site = e.site := congrArg Slot.site slots
          exact fresh (List.mem_map.mpr ⟨e', within, sites⟩)

/-! ## The automata at one event of the program -/

/-- **A flow of the program and the tells**: at an occurrence that no line added, a flow is
allowed with nothing told ahead and leaves nothing told ahead. -/
theorem Tells.flow_written {prover verifier : Role} {kind : FlowKind} {giver : Role}
    {getters : List Role} {at_ : Occurrence} {τ : V.Ty} {x : M.Val τ}
    (program : at_.addedByLine = false) :
    Tells.allowed prover verifier none (.flow kind giver getters at_ τ x) ∧
      Tells.next prover verifier none (.flow kind giver getters at_ τ x) () = none := by
  have notAdded : ¬(getters = [] ∧ at_.addedByLine = true) := fun both => by
    rw [program] at both
    cases both.2
  constructor
  · show if giver = prover ∧ verifier ∈ getters then (none : Tells.State M) = none
      else if getters = [] ∧ at_.addedByLine = true then _ else True
    split
    · rfl
    · trivial
  · show (if giver = prover ∧ verifier ∈ getters then (none : Tells.State M)
      else if getters = [] ∧ at_.addedByLine = true then _ else none) = none
    split
    · rfl
    · rfl

/-- **A flow of the program and what a proof holds**: a flow of a shape's event, at an
occurrence of the program, is allowed where what the event holds is the first that is left,
and leaves the rest. -/
theorem Held.flow_written {prover verifier : Role} {skips carries : Slot → V.Ty → Bool}
    {kind : FlowKind} {giver : Role} {getters : List Role} {at_ : Occurrence} {τ : V.Ty}
    {x : M.Val τ} (program : at_.OfProgram) {e : ShapeEvent V} (atSite : e.site = at_.site)
    (ofType : e.τ = τ) (ofClass : e.cls = .flow kind giver getters)
    (rest : List (Slot × V.Ty)) :
    Held.allowed prover verifier skips carries
        ((Held.ofEvent prover verifier skips carries e).toList ++ rest)
        (.flow kind giver getters at_ τ x) ∧
      Held.next prover verifier skips carries
        ((Held.ofEvent prover verifier skips carries e).toList ++ rest)
        (.flow kind giver getters at_ τ x) () = rest := by
  have slot : at_.slot = Slot.ofSite e.site :=
    (Occurrence.slot_ofProgram program).trans (congrArg Slot.ofSite atSite.symm)
  have written : at_.addedByLine = false := Occurrence.addedByLine_ofProgram program
  have notAdded : ¬(giver = prover ∧ getters = [] ∧ at_.addedByLine = true) := fun all => by
    have added := all.2.2
    rw [written] at added
    cases added
  subst ofType
  rw [Held.ofEvent_flow ofClass]
  by_cases message : giver = prover ∧ verifier ∈ getters
  · by_cases kept : skips (Slot.ofSite e.site) e.τ = false
    · rw [ite_eq_left (⟨message.1, message.2, kept⟩ :
        giver = prover ∧ verifier ∈ getters ∧ skips (Slot.ofSite e.site) e.τ = false)]
      constructor
      · show if giver = prover ∧ verifier ∈ getters then _ else _
        rw [ite_eq_left message]
        exact fun _ => ⟨rest, by rw [slot]; rfl⟩
      · show (if giver = prover ∧ verifier ∈ getters then
          (if skips at_.slot e.τ = false then List.tail _ else _) else _) = _
        rw [ite_eq_left message, slot, ite_eq_left kept]
        rfl
    · rw [ite_eq_right (fun all : giver = prover ∧ verifier ∈ getters ∧
        skips (Slot.ofSite e.site) e.τ = false => kept all.2.2)]
      constructor
      · show if giver = prover ∧ verifier ∈ getters then _ else _
        rw [ite_eq_left message, slot]
        exact fun held => absurd held kept
      · show (if giver = prover ∧ verifier ∈ getters then
          (if skips at_.slot e.τ = false then List.tail _ else _) else _) = _
        rw [ite_eq_left message, slot, ite_eq_right kept]
        rfl
  · rw [ite_eq_right (fun all : giver = prover ∧ verifier ∈ getters ∧
      skips (Slot.ofSite e.site) e.τ = false => message ⟨all.1, all.2.1⟩)]
    constructor
    · show if giver = prover ∧ verifier ∈ getters then _ else
        if giver = prover ∧ getters = [] ∧ at_.addedByLine = true then _ else True
      rw [ite_eq_right message, ite_eq_right notAdded]
      trivial
    · show (if giver = prover ∧ verifier ∈ getters then _ else
        if giver = prover ∧ getters = [] ∧ at_.addedByLine = true then _ else _) = _
      rw [ite_eq_right message, ite_eq_right notAdded]
      rfl

/-- A proof holds nothing at a value that the world gives and no line tells: a request, and a
coin that is not the verifier's with the prover among its hearers. -/
theorem Held.ofEvent_untold {prover verifier : Role} {skips carries : Slot → V.Ty → Bool}
    {e : ShapeEvent V} {kind : GivenKind V} {owner : Role} {hearers : List Role}
    (ofClass : e.cls = .given kind owner hearers)
    (untold : ∀ law, kind = .coin law → ¬(owner = verifier ∧ prover ∈ hearers)) :
    Held.ofEvent prover verifier skips carries e = none := by
  cases kind with
  | request service => exact Held.ofEvent_request ofClass
  | coin law =>
      rw [Held.ofEvent_coin ofClass]
      exact ite_eq_right fun all => untold law rfl ⟨all.1, all.2.1⟩

/-! ## With no line -/

/-- **A protocol with no line shows its own flows.** -/
theorem Marked.shows_written {events : List (ShapeEvent V)} {A : Type} (p : Marked M A)
    (written : Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy fun (_ : Unit) => GOp.OfShape (M := M) events)
      (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) () p) :
    Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy fun (_ : Unit) => GOp.ShownOf (M := M) events)
      (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) () p :=
  Marked.follows_of_events (fun _ _ => True)
    (fun _ _ op _ ok =>
      match op, ok with
      | .flow .., ok =>
          let ⟨e, inside, atSite, ofType, _, ofClass⟩ := ok.2
          ⟨.inl ⟨ok.1, e, inside, atSite, ofType, ofClass⟩, fun _ => trivial⟩
      | .given .., _ => ⟨trivial, fun _ => trivial⟩)
    (fun _ _ _ _ _ => trivial) (fun _ _ _ _ stop => stop) p () () trivial written

/-- **A protocol with no line tells nothing**: it follows the automaton of the tells from
nothing told ahead, and returns so. -/
theorem Marked.pairs_written (prover verifier : Role) {events : List (ShapeEvent V)}
    {A : Type} (p : Marked M A)
    (written : Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy fun (_ : Unit) => GOp.OfShape (M := M) events)
      (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) () p) :
    Process.Follows (fun _ _ => True) (MarkedOp.allowedBy (Tells.allowed prover verifier))
      (MarkedOp.nextBy (Tells.next prover verifier)) (fun ahead _ => ahead = none)
      (fun _ _ => True) none p :=
  Marked.follows_of_events (fun (_ : Unit) (ahead : Tells.State M) => ahead = none)
    (fun _ _ op kept ok => by
      subst kept
      cases op with
      | flow kind giver getters at_ τ x =>
          have here := Tells.flow_written (prover := prover) (verifier := verifier)
            (kind := kind) (giver := giver) (getters := getters) (x := x)
            (Occurrence.addedByLine_ofProgram ok.1)
          exact ⟨here.1, fun _ => here.2⟩
      | given kind owner hearers at_ ins payload τ => exact ⟨trivial, fun _ => rfl⟩)
    (fun _ _ _ kept _ => kept) (fun _ _ _ _ stop => stop) p () none rfl written

/-- **With no line, on a protocol that has a list of a shape's events in order and no coin of
the verifier that the prover hears, what a proof holds comes in that order.** -/
theorem Marked.orders_written (prover verifier : Role) (skips carries : Slot → V.Ty → Bool)
    {A : Type} (p : Marked M A) (events : List (ShapeEvent V))
    (unheard : ∀ e ∈ events, ∀ law owner hearers, e.cls = .given (.coin law) owner hearers →
      ¬(owner = verifier ∧ prover ∈ hearers))
    (written : Process.Follows (fun _ _ => True) (MarkedOp.allowedBy (GOp.NextOf (M := M)))
      (MarkedOp.nextBy fun left _ _ => left.tail) (fun left _ => left = [])
      (fun _ _ => True) events p) :
    Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy (Held.allowed (M := M) prover verifier skips carries))
      (MarkedOp.nextBy (Held.next prover verifier skips carries)) (fun left _ => left = [])
      (fun _ _ => True) (events.filterMap (Held.ofEvent prover verifier skips carries)) p :=
  Marked.follows_of_events
    (fun (ahead : List (ShapeEvent V)) (left : List (Slot × V.Ty)) =>
      left = ahead.filterMap (Held.ofEvent prover verifier skips carries) ∧
        ∀ e ∈ ahead, ∀ law owner hearers, e.cls = .given (.coin law) owner hearers →
          ¬(owner = verifier ∧ prover ∈ hearers))
    (fun ahead left op kept ok => by
      obtain ⟨rfl, quiet⟩ := kept
      cases op with
      | flow kind giver getters at_ τ x =>
          obtain ⟨program, e, rest, rfl, e', inside, atSite, ofType, _, ofClass⟩ := ok
          obtain rfl := List.mem_singleton.mp inside
          rw [Held.filterMap_cons]
          have here := Held.flow_written (prover := prover) (verifier := verifier)
            (skips := skips) (carries := carries) (x := x) program atSite ofType ofClass
            (rest.filterMap (Held.ofEvent prover verifier skips carries))
          exact ⟨here.1, fun _ => ⟨here.2, fun e inside => quiet e (List.mem_cons_of_mem _ inside)⟩⟩
      | given kind owner hearers at_ ins payload τ =>
          obtain ⟨program, e, rest, rfl, e', inside, atSite, ofType, _, ofClass⟩ := ok
          obtain rfl := List.mem_singleton.mp inside
          have nothing := Held.ofEvent_untold (prover := prover) (verifier := verifier)
            (skips := skips) (carries := carries) ofClass
            (fun law isCoin => quiet e' List.mem_cons_self law owner hearers (isCoin ▸ ofClass))
          rw [Held.filterMap_cons, nothing]
          exact ⟨trivial, fun _ => ⟨rfl, fun e inside => quiet e (List.mem_cons_of_mem _ inside)⟩⟩)
    (fun _ _ _ kept ended => by
      obtain ⟨rfl, _⟩ := kept
      rw [ended]
      rfl)
    (fun _ _ _ _ stop => stop) p events _ ⟨rfl, unheard⟩ written

/-! ## Under the line -/

section
variable {fns : List (FnHeader V)} {σ : Type}

/-- **Under a telling line, every flow is a flow of the shape at an occurrence of the program,
or is to nobody at an occurrence that a line added.** -/
theorem Telling.shows (t : Telling M fns σ) (prover verifier : Role) (tellP tellV own : Key)
    {events : List (ShapeEvent V)} {A : Type} (p : Marked M A) (s : σ)
    (written : Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy fun (_ : Unit) => GOp.OfShape (M := M) events)
      (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) () p) :
    Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy fun (_ : Unit) => GOp.ShownOf (M := M) events)
      (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) ()
      ((t.onProtocol prover verifier tellP tellV own).marked.run p s) := by
  refine Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok) (fun _ _ _ => trivial)
    (fun _ _ stop => stop) _ _
    (Channel.marked_follows (t.onProtocol prover verifier tellP tellV own)
      (fun _ _ _ => True) (fun op s q q' ok _ => ?_) (fun _ _ _ _ _ stop => stop) p s () ()
      trivial written)
  cases op with
  | flow kind giver getters at_ τ x =>
      obtain ⟨e, inside, atSite, ofType, _, ofClass⟩ := ok.2
      exact t.onProtocol_flow prover verifier tellP tellV own s q'
        (.inl ⟨ok.1, e, inside, atSite, ofType, ofClass⟩) fun _ => trivial
  | given kind owner hearers at_ ins payload τ =>
      cases kind with
      | request service =>
          exact t.onProtocol_given prover verifier tellP tellV own (fun _ isCoin => by cases isCoin)
            s q' trivial fun _ => trivial
      | coin law =>
          by_cases told : owner = verifier ∧ prover ∈ hearers
          · exact t.onProtocol_told tellP tellV own
              (fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => rfl⟩) told s q' fun v =>
                ⟨.inr ⟨rfl, Occurrence.addedByLine_under tellP at_⟩,
                  .inr ⟨rfl, Occurrence.addedByLine_under tellV at_⟩, fun _ => trivial⟩
          · exact t.onProtocol_given prover verifier tellP tellV own (fun _ _ => told) s q'
              trivial fun _ => trivial

/-- **Under a telling line the two roles' tells are paired**: the protocol under the line
follows the automaton of the tells from nothing told ahead, and returns with nothing told
ahead. -/
theorem Telling.pairs (t : Telling M fns σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV own : Key) {events : List (ShapeEvent V)}
    {A : Type} (p : Marked M A) (s : σ)
    (written : Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy fun (_ : Unit) => GOp.OfShape (M := M) events)
      (MarkedOp.nextBy fun _ _ _ => ()) (fun _ _ => True) (fun _ _ => True) () p) :
    Process.Follows (fun _ _ => True) (MarkedOp.allowedBy (Tells.allowed prover verifier))
      (MarkedOp.nextBy (Tells.next prover verifier)) (fun ahead _ => ahead = none)
      (fun _ _ => True) none
      ((t.onProtocol prover verifier tellP tellV own).marked.run p s) := by
  refine Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
    (fun _ _ kept => by obtain ⟨_, none_, _⟩ := kept; exact none_)
    (fun _ _ stop => stop) _ _
    (Channel.marked_follows (t.onProtocol prover verifier tellP tellV own)
      (fun (_ : Unit) (ahead : Tells.State M) _ => ahead = none)
      (fun op s q q' ok kept => ?_) (fun _ _ _ _ _ stop => stop) p s () none rfl written)
  subst kept
  have neq : verifier ≠ prover := fun same => apart same.symm
  cases op with
  | flow kind giver getters at_ τ x =>
      have here := Tells.flow_written (prover := prover) (verifier := verifier) (kind := kind)
        (giver := giver) (getters := getters) (x := x) (Occurrence.addedByLine_ofProgram ok.1)
      exact t.onProtocol_flow prover verifier tellP tellV own s none here.1 fun _ => here.2
  | given kind owner hearers at_ ins payload τ =>
      cases kind with
      | request service =>
          exact t.onProtocol_given prover verifier tellP tellV own (fun _ isCoin => by cases isCoin)
            s none trivial fun _ => rfl
      | coin law =>
          by_cases told : owner = verifier ∧ prover ∈ hearers
          · refine t.onProtocol_told tellP tellV own
              (fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => rfl⟩) told s none fun v =>
                ⟨?_, ?_, fun _ => ?_⟩
            · simp [Tells.allowed, Occurrence.addedByLine_under, apart]
            · simp [Tells.allowed, Tells.next, Occurrence.addedByLine_under, neq,
                Occurrence.slot_under_line_addedAt]
            · show Tells.next prover verifier _ _ _ = none
              simp [Tells.next, Occurrence.addedByLine_under, neq]
          · exact t.onProtocol_given prover verifier tellP tellV own (fun _ _ => told) s none
              trivial fun _ => rfl

/-- **Under a telling line, on a protocol that has a list of a shape's events in order, what
a proof holds comes in that order**: the protocol under the line follows the automaton of what
a proof holds from what the list's events hold (`Held.ofEvent`), and returns with nothing
left. -/
theorem Telling.orders (t : Telling M fns σ) {prover verifier : Role}
    (apart : prover ≠ verifier) (tellP tellV own : Key) (skips carries : Slot → V.Ty → Bool)
    {A : Type} (p : Marked M A) (s : σ) (events : List (ShapeEvent V))
    (written : Process.Follows (fun _ _ => True) (MarkedOp.allowedBy (GOp.NextOf (M := M)))
      (MarkedOp.nextBy fun left _ _ => left.tail) (fun left _ => left = [])
      (fun _ _ => True) events p) :
    Process.Follows (fun _ _ => True)
      (MarkedOp.allowedBy (Held.allowed (M := M) prover verifier skips carries))
      (MarkedOp.nextBy (Held.next prover verifier skips carries)) (fun left _ => left = [])
      (fun _ _ => True) (events.filterMap (Held.ofEvent prover verifier skips carries))
      ((t.onProtocol prover verifier tellP tellV own).marked.run p s) := by
  refine Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok)
    (fun _ _ kept => by obtain ⟨_, same, rfl⟩ := kept; exact same)
    (fun _ _ stop => stop) _ _
    (Channel.marked_follows (t.onProtocol prover verifier tellP tellV own)
      (fun (ahead : List (ShapeEvent V)) (left : List (Slot × V.Ty)) _ =>
        left = ahead.filterMap (Held.ofEvent prover verifier skips carries))
      (fun op s q q' ok kept => ?_) (fun _ _ _ _ _ stop => stop) p s events _ rfl written)
  subst kept
  have neq : verifier ≠ prover := fun same => apart same.symm
  cases op with
  | flow kind giver getters at_ τ x =>
      obtain ⟨program, e, rest, rfl, e', inside, atSite, ofType, _, ofClass⟩ := ok
      obtain rfl := List.mem_singleton.mp inside
      rw [Held.filterMap_cons]
      have here := Held.flow_written (prover := prover) (verifier := verifier)
        (skips := skips) (carries := carries) (x := x) program atSite ofType ofClass
        (rest.filterMap (Held.ofEvent prover verifier skips carries))
      exact t.onProtocol_flow prover verifier tellP tellV own s _ here.1 fun _ => here.2
  | given kind owner hearers at_ ins payload τ =>
      obtain ⟨program, e, rest, rfl, e', inside, atSite, ofType, _, ofClass⟩ := ok
      obtain rfl := List.mem_singleton.mp inside
      have slot : at_.slot = Slot.ofSite e'.site :=
        (Occurrence.slot_ofProgram program).trans (congrArg Slot.ofSite atSite.symm)
      subst ofType
      rw [List.filterMap_cons]
      cases kind with
      | request service =>
          rw [Held.ofEvent_request ofClass]
          exact t.onProtocol_given prover verifier tellP tellV own (fun _ isCoin => by cases isCoin)
            s _ trivial fun _ => rfl
      | coin law =>
          by_cases told : owner = verifier ∧ prover ∈ hearers
          · rw [Held.ofEvent_coin ofClass]
            by_cases carried : carries (Slot.ofSite e'.site) e'.τ = true
            · rw [ite_eq_left (⟨told.1, told.2, carried⟩ : owner = verifier ∧ prover ∈ hearers ∧
                carries (Slot.ofSite e'.site) e'.τ = true)]
              refine t.onProtocol_told tellP tellV own
                (fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => rfl⟩) told s _ fun v =>
                  ⟨?_, ?_, fun _ => ?_⟩
              · simp [Held.allowed, Occurrence.addedByLine_under,
                  Occurrence.slot_under_line_addedAt, slot]
              · simp [Held.allowed, neq]
              · simp [Held.next, Occurrence.addedByLine_under,
                  Occurrence.slot_under_line_addedAt, slot, carried, neq]
            · rw [ite_eq_right (fun all : owner = verifier ∧ prover ∈ hearers ∧
                carries (Slot.ofSite e'.site) e'.τ = true => carried all.2.2)]
              refine t.onProtocol_told tellP tellV own
                (fun _ _ _ _ _ _ _ _ => ⟨trivial, fun _ => rfl⟩) told s _ fun v =>
                  ⟨?_, ?_, fun _ => ?_⟩
              · simp [Held.allowed, Occurrence.addedByLine_under,
                  Occurrence.slot_under_line_addedAt, slot, carried]
              · simp [Held.allowed, neq]
              · simp [Held.next, Occurrence.addedByLine_under,
                  Occurrence.slot_under_line_addedAt, slot, carried, neq]
          · rw [Held.ofEvent_untold ofClass fun _ _ => told]
            exact t.onProtocol_given prover verifier tellP tellV own (fun _ _ => told) s _
              trivial fun _ => rfl

end

end

end Zkc.Core
