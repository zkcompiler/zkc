module

public import Zkc.Core.Scheme.LinesKept
public import Zkc.Core.Scheme.AbsorbOrder

@[expose] public section

/-!
What the question of a draw names, where a scheme's coins are asked of a service.

Every statement of a line before this one holds whatever the line absorbs. This module says
what the verifier of a derived scheme, under its line of the asked world, puts into the
question of a draw: the statement and everything that it has got from the prover. And that
the question names them.

**The view** of the verifier (`Lines.Seen`) is, in order, each message that it has got from
the prover, with its site, its type and its value, and each coin that the prover hears, with
its site and the counts drawn of it so far. It is by site, as the labels are: in a loop the
entries of the iterations have one label, and their order tells them apart. The record's table
of what is absorbed is not in its definition.

**The transcript of a statement and a view** (`Lines.Derived.transcriptOf`) is the statement's
entries, one an input under the label of its number, and then an entry an element of the view:
a message's units under the label of its site, and the units of a coin's label with its
counts. It does not call the line's clause.

**The invariant** (`Lines.Derived.verifier_asks`). On every path of replies, the verifier's
meaning under the scheme's own lines of the asked world (what `Lines.verifies` runs under the
transport's reader) follows an automaton over the events below the line whose state is the
view, with whether a draw was asked since the last tell (`Lines.seenAfter`): a message that
the verifier gets from the prover adds a message; a request at the occurrence of a draw
(`Telling.drawAt`) adds a coin, or a count to the last coin; the tell adds a coin that asked
nothing. The automaton allows a request at the occurrence of the draw numbered `n` of a coin
only where (`Lines.Derived.asksOf`) it is of the line's service and asks units of the suite's
unit type; the view after the draw ends with that coin, at its site, with `n + 1` counts;
every element of that view is at a place of the record (`Lines.Derived.Placed`: a message at a
site and of a type that the table has, a coin at a site with a plan); and its operands are
the session's bytes and the transcript of the statement and of that view. It has no
hypothesis beyond that the scheme is derived. A message that is got after the last draw is in
no question; one that is got before a draw is in that draw's question.

It rests on three facts. What the line does (`Lines.Derived.asking_names`, by
`Process.Follows.under` and, inside a coin, `Draw.run_follows`): a message that the table
flags extends the line's transcript, and a coin is asked with the transcript at that point.
That the table flags enough (`roleMeaning_absorbsFirst`, `Scheme/AbsorbOrder.lean`, with the
cover's clause `Lines.derived_flagged`): the verifier's meaning asks no coin that the prover
hears after a message of the prover that the table leaves out, so at a draw the transcript
of what the line took is the transcript of everything that was got. And that the meaning of a
role asks at occurrences of the program (`roleMeaning_atProgram`), which tells a draw of the
line from a request of the program's own: a program may ask the same service with operands of
its own, and nothing here excludes that.

**Injectivity** (`Lines.Derived.transcriptOf_injective`). Two statements of the entry's types
whose values cross, and two views of typed elements (`Lines.Derived.Typed`: at a place of the
record, with a value that crosses), with one transcript, are one statement and one view. It
asks the law of the suite's unit layout at the scheme (`Lines.UnitsLawful`: the format of
bytes reads back each label that the scheme's line computes, and the format of each type of
the statement and of each absorbed type reads back every value that crosses; it follows where
every leaf of the unit layout reads back what it writes, `Lines.UnitsLawful.of_leaves`), and
uses that the table has one type a site (`Lines.Derived.OneTypeASite`, which the cover
decides: `Lines.derived_oneType`), the labels' injectivity and distinctness, and
`Format.ReadsBack.cancel`. Nothing is said of values that do not cross.

**The two together** (`Lines.Derived.asksOf_injective`, `Lines.Derived.verifier_question_names`).
Where the automaton allows two requests with the same operands, each at a draw's occurrence,
from two statements and two views, the statements are one and the views after the draws are
one: for statements of the entry's types (the verifier's is, `Lines.statement_types`) whose
values cross, and views whose messages' values cross. So two runs of the verifier, on two
parts of inputs and two paths of replies that each arrive at a draw's request
(`Process.Path`), with the same operands, have one statement and have seen the same
(`Lines.seenAlong`, by `Process.Follows.at_path`). A view has a coin's site and counts, not
the units that the service answered: where the service is a function, those are fixed by the
earlier questions, and nothing here supposes that. That the values which the verifier is
given cross is not proved here: of its inputs it is a condition on who runs it, and of the
messages it is the transport's reader's part. Nothing is stated at the end of a run: a
message that is got after the last draw is in the view and in no transcript.

**The session** (`Lines.Derived.asksOf_session`). Two requests with the same operands, each
at a draw's occurrence, that the automata of two records allow are of records that start
their transcripts on the same bytes (a request at no draw's occurrence is allowed by every
record, and nothing is said of it);
and the bytes of a resolved record's session are those of its declaration's
(`Declaration.resolve_session`, `Scheme/Theorems.lean`), which name the declaration and the
definitions that it reaches (`Declaration.resolve_session_names`). So the verifiers of two
declarations, each on a path that arrives at a draw's request, ask with the same operands
only where the declarations are one (`Declaration.question_names_scheme`).

Two runs with one question have one statement, which is what the prover and the verifier
both hold of the inputs, not one part of inputs; and the view is of the prover's messages
(a record's `parties` leaves a verifier no message of another role to get: `participants`).

Not here: the world in which the coins are derived, which `Scheme/LinesReplay.lean` ties to
this one; what the transport's reader returns on units that no writer wrote; a coin of the
verifier that nobody hears and the replies to requests of its own, to any service, which it
takes from the world and no question names.
-/

namespace Zkc.Core

namespace Lines

section
variable {V : Vocabulary} (M : Model V) (L : Lines V)

/-- **The labels that the line of a derived scheme computes**: of each input of the statement
by its number, of a message at each slot that is absorbed, and of a draw at each slot with a
plan. -/
def Derived.labels (d : L.DerivedPart) : List (List Nat) :=
  (List.range (statementOf L.entry L.prover L.verifier).length).map stmtLabel ++
    d.absorbed.map (fun entry => msgLabel entry.1.site) ++
    d.derived.map (fun entry => drawLabel entry.1.site)

/-- **The law of the suite's unit layout, at a scheme**: the format of bytes reads back each
label that the scheme's line computes, and the format of each type of the statement and of
each type that is absorbed reads back every value that crosses. It follows where every leaf
of the unit layout reads back what it writes (`Lines.UnitsLawful.of_leaves`); at a record it
is less, and a label's part of it is decided by an evaluation. -/
structure UnitsLawful (d : L.DerivedPart) : Prop where
  labels : (d.format M L bytesTy).ReadsBack fun v =>
    ∃ label, label ∈ d.labels L ∧ ∃ bytes, v = labelValue M label bytes
  values : ∀ τ, τ ∈ statementOf L.entry L.prover L.verifier ++ d.absorbed.map (·.2.1) →
    (d.format M L τ).ReadsBack (Ty.Crosses M.toCarriers τ)

/-- An element of what the verifier has seen under its asking line: a message that it got
from the prover, or a coin that the prover hears with the counts drawn of it. -/
inductive Seen where
  | message (site : Site) (τ : V.Ty) (x : M.Val τ)
  | coin (site : Site) (counts : List Nat)

/-- The entry of an element of the view. -/
def Derived.entryOf (d : L.DerivedPart) :
    Seen M → Option (List (M.Val d.unitTy) × (List Nat × Unit))
  | .message site _ x =>
      match d.unitsUnder M L .undefined (msgLabel site) (msgLabel_bytes site) x with
      | .ok units => some (units, ([], ()))
      | .error _ => none
  | .coin site counts =>
      match d.labelUnits M L .undefined (drawLabel site) (drawLabel_bytes site) with
      | .ok units => some (units, (counts, ()))
      | .error _ => none

/-- The entries of a view, in order. -/
def Derived.entriesOf (d : L.DerivedPart) :
    List (Seen M) → Option (List (List (M.Val d.unitTy) × (List Nat × Unit)))
  | [] => some []
  | seen :: rest =>
      match d.entryOf M L seen, Derived.entriesOf d rest with
      | some entry, some entries => some (entry :: entries)
      | _, _ => none

/-- An element of the view that the record types: a message at a site and of a type that the
table of what is absorbed has, with a value that crosses; a coin at a site with a plan. -/
def Derived.Typed (d : L.DerivedPart) : Seen M → Prop
  | .message site τ x =>
      (d.absorbed.find (Slot.ofSite site) τ).isSome = true ∧ Ty.Crosses M.toCarriers τ x
  | .coin site _ => ∃ entry, entry ∈ d.derived ∧ entry.1.site = site

/-- An element of the view at a place of the record: a message at a site and of a type that
the table of what is absorbed has; a coin at a site with a plan. -/
def Derived.Placed (d : L.DerivedPart) : Seen M → Prop
  | .message site τ _ => (d.absorbed.find (Slot.ofSite site) τ).isSome = true
  | .coin site _ => ∃ entry, entry ∈ d.derived ∧ entry.1.site = site

/-- The value of an element of the view crosses: a message's; a coin has none. -/
def Seen.Crosses : Seen M → Prop
  | .message _ τ x => Ty.Crosses M.toCarriers τ x
  | .coin _ _ => True

variable {M L}

/-- An element at a place of the record whose value crosses is one that the record types. -/
theorem Derived.Typed.of {d : L.DerivedPart} {seen : Seen M} (placed : d.Placed M L seen)
    (crosses : seen.Crosses M) : d.Typed M L seen := by
  cases seen with
  | message site τ x => exact ⟨placed, crosses⟩
  | coin site counts => exact placed

/-- Whether the table of what is absorbed flags a message at a slot, of a kind and a type:
what a telling line's `absorbs` is to be. -/
def Derived.flags (d : L.DerivedPart) (slot : Slot) (kind : FlowKind) (τ : V.Ty) : Bool :=
  (d.absorbed.find slot τ).any fun found => decide (found = kind)

/-- The format of a type under a unit layout whose leaves at the type's leaf types read back,
where the table has those leaves, reads back every value that crosses. -/
theorem Derived.format_readsBack {d : L.DerivedPart} {τ : V.Ty}
    (law : ∀ (leaf : V.Ty), leaf ∈ τ.leafTypes →
      ∀ (ref : LeafRef V L.admitted.program.headers.fns d.unitTy leaf),
        d.units.find leaf = some ref → ref.ReadsBack M (L.fnTable M))
    (covered : ∀ leaf, leaf ∈ τ.leafTypes → (d.units.find leaf).isSome = true) :
    (d.format M L τ).ReadsBack (Ty.Crosses M.toCarriers τ) :=
  Format.compose_readsBack τ (LeafTable.leaves_readBack law covered)

/-- **The law at a scheme, from the law of every leaf of the suite's unit layout**: where each
leaf that the record holds reads back what it writes for a valid value, the cover gives the
leaves and the labels' lengths. -/
theorem UnitsLawful.of_leaves {d : L.DerivedPart} (some_ : L.derived = some d)
    (law : ∀ (τ : V.Ty) (leaf : LeafRef V L.admitted.program.headers.fns d.unitTy τ),
      d.units.find τ = some leaf → leaf.ReadsBack M (L.fnTable M)) :
    L.UnitsLawful M d := by
  obtain ⟨leaves, coins, messages, numbers⟩ := L.derived_covered some_
  refine ⟨fun v labelled => ?_, fun τ inside =>
    Derived.format_readsBack (fun leaf _ => law leaf)
      (leaves τ (List.mem_cons_of_mem _ inside))⟩
  obtain ⟨label, inside, bytes, rfl⟩ := labelled
  refine Derived.format_readsBack (fun leaf _ => law leaf)
    (leaves bytesTy List.mem_cons_self) _
    (labelValue_crosses label bytes ?_)
  unfold Derived.labels at inside
  rcases List.mem_append.mp inside with early | draws
  · rcases List.mem_append.mp early with numbered | absorbed
    · obtain ⟨i, below, rfl⟩ := List.mem_map.mp numbered
      exact numbers i (List.mem_range.mp below)
    · obtain ⟨entry, at_, rfl⟩ := List.mem_map.mp absorbed
      exact messages entry at_
  · obtain ⟨entry, at_, rfl⟩ := List.mem_map.mp draws
    exact (coins entry at_).2

theorem Derived.labelUnits_ok {d : L.DerivedPart} {refused : Stop} {label : List Nat}
    {bytes : ∀ b, b ∈ label → b < 256} {units : List (M.Val d.unitTy)}
    (ok : d.labelUnits M L refused label bytes = .ok units) :
    (d.format M L bytesTy).write (labelValue M label bytes) = .ok units := by
  unfold Derived.labelUnits at ok
  split at ok
  · next wrote => cases ok; exact wrote
  · cases ok

theorem Derived.unitsUnder_ok {d : L.DerivedPart} {refused : Stop} {label : List Nat}
    {bytes : ∀ b, b ∈ label → b < 256} {τ : V.Ty} {x : M.Val τ} {units : List (M.Val d.unitTy)}
    (ok : d.unitsUnder M L refused label bytes x = .ok units) :
    ∃ first rest, (d.format M L bytesTy).write (labelValue M label bytes) = .ok first ∧
      (d.format M L τ).write x = .ok rest ∧ units = first ++ rest := by
  unfold Derived.unitsUnder at ok
  split at ok
  · cases ok
  · next first labelled =>
      split at ok
      · next rest wrote =>
          cases ok
          exact ⟨first, rest, Derived.labelUnits_ok labelled, wrote, rfl⟩
      · cases ok

/-- Two lists of units that begin with the units of two labels of the scheme are one list only
where the labels are one, and then what follows is the same. -/
theorem Derived.label_cancel {d : L.DerivedPart} (lawful : L.UnitsLawful M d)
    {label label' : List Nat} {bytes : ∀ b, b ∈ label → b < 256}
    {bytes' : ∀ b, b ∈ label' → b < 256} (inside : label ∈ d.labels L)
    (inside' : label' ∈ d.labels L) {first first' rest rest' : List (M.Val d.unitTy)}
    (wrote : (d.format M L bytesTy).write (labelValue M label bytes) = .ok first)
    (wrote' : (d.format M L bytesTy).write (labelValue M label' bytes') = .ok first')
    (same : first ++ rest = first' ++ rest') : label = label' ∧ rest = rest' := by
  obtain ⟨value, tail⟩ := lawful.labels.cancel ⟨label, inside, bytes, rfl⟩
    ⟨label', inside', bytes', rfl⟩ wrote wrote' same
  refine ⟨?_, tail⟩
  rw [← labelValue_eq (M := M) label bytes, ← labelValue_eq (M := M) label' bytes', value]

/-- The label of a message at a slot that is absorbed is one of the scheme's. -/
theorem Derived.msgLabel_mem {d : L.DerivedPart} {entry : Slot × ((_ : V.Ty) × FlowKind)}
    (inside : entry ∈ d.absorbed) : msgLabel entry.1.site ∈ d.labels L :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨entry, inside, rfl⟩))

/-- The label of a draw at a slot with a plan is one of the scheme's. -/
theorem Derived.drawLabel_mem {d : L.DerivedPart}
    {entry : Slot × (Sigma fun τ : V.Ty =>
      V.LawKey × Draw V L.admitted.program.headers.fns d.unitTy τ)}
    (inside : entry ∈ d.derived) : drawLabel entry.1.site ∈ d.labels L :=
  List.mem_append_right _ (List.mem_map.mpr ⟨entry, inside, rfl⟩)

/-- The label of an input of the statement by its number is one of the scheme's. -/
theorem Derived.stmtLabel_mem (d : L.DerivedPart) {i : Nat}
    (below : i < (statementOf L.entry L.prover L.verifier).length) :
    stmtLabel i ∈ d.labels L :=
  List.mem_append_left _ (List.mem_append_left _
    (List.mem_map.mpr ⟨i, List.mem_range.mpr below, rfl⟩))

/-- The entry of a message: its units under the label of its site. -/
theorem Derived.entryOf_message {d : L.DerivedPart} {s : Site} {τ : V.Ty} {x : M.Val τ}
    {entry : List (M.Val d.unitTy) × (List Nat × Unit)}
    (made : d.entryOf M L (.message s τ x) = some entry) :
    ∃ units, d.unitsUnder M L .undefined (msgLabel s) (msgLabel_bytes s) x = .ok units ∧
      entry = (units, ([], ())) := by
  have made' : (match d.unitsUnder M L .undefined (msgLabel s) (msgLabel_bytes s) x with
      | .ok units => some (units, (([] : List Nat), ()))
      | .error _ => none) = some entry := made
  cases wrote : d.unitsUnder M L .undefined (msgLabel s) (msgLabel_bytes s) x with
  | error why => rw [wrote] at made'; cases made'
  | ok units => rw [wrote] at made'; exact ⟨units, rfl, (Option.some.inj made').symm⟩

/-- The entry of a coin: the units of its site's label, with its counts. -/
theorem Derived.entryOf_coin {d : L.DerivedPart} {s : Site} {counts : List Nat}
    {entry : List (M.Val d.unitTy) × (List Nat × Unit)}
    (made : d.entryOf M L (.coin s counts) = some entry) :
    ∃ units, d.labelUnits M L .undefined (drawLabel s) (drawLabel_bytes s) = .ok units ∧
      entry = (units, (counts, ())) := by
  have made' : (match d.labelUnits M L .undefined (drawLabel s) (drawLabel_bytes s) with
      | .ok units => some (units, (counts, ()))
      | .error _ => none) = some entry := made
  cases wrote : d.labelUnits M L .undefined (drawLabel s) (drawLabel_bytes s) with
  | error why => rw [wrote] at made'; cases made'
  | ok units => rw [wrote] at made'; exact ⟨units, rfl, (Option.some.inj made').symm⟩

/-- **An entry of the transcript names its element of the view**: two typed elements with one
entry are one element. -/
theorem Derived.entryOf_injective {d : L.DerivedPart} (lawful : L.UnitsLawful M d)
    (oneType : d.OneTypeASite) {a b : Seen M} (ta : d.Typed M L a) (tb : d.Typed M L b)
    {entry : List (M.Val d.unitTy) × (List Nat × Unit)}
    (ea : d.entryOf M L a = some entry) (eb : d.entryOf M L b = some entry) : a = b := by
  -- what a typed message has of the table
  have ofMessage : ∀ (s : Site) (τ : V.Ty), (d.absorbed.find (Slot.ofSite s) τ).isSome = true →
      ∃ kind, (Slot.ofSite s, (⟨τ, kind⟩ : (τ : V.Ty) × FlowKind)) ∈ d.absorbed ∧
        msgLabel s ∈ d.labels L ∧
        (d.format M L τ).ReadsBack (Ty.Crosses M.toCarriers τ) := by
    intro s τ has
    cases found : d.absorbed.find (Slot.ofSite s) τ with
    | none => rw [found] at has; cases has
    | some kind =>
        have inside := SlotTable.mem_of_find d.absorbed (Slot.ofSite s) τ kind found
        exact ⟨kind, inside, Derived.msgLabel_mem inside,
          lawful.values τ (List.mem_append_right _ (List.mem_map.mpr ⟨_, inside, rfl⟩))⟩
  cases a with
  | message s τ x =>
      obtain ⟨hasA, crossA⟩ := ta
      obtain ⟨kindA, inA, labelA, readsA⟩ := ofMessage s τ hasA
      obtain ⟨unitsA, okA, rfl⟩ := Derived.entryOf_message ea
      obtain ⟨fa, ra, la, wa, rfl⟩ := Derived.unitsUnder_ok okA
      cases b with
      | message s' τ' x' =>
          obtain ⟨hasB, crossB⟩ := tb
          obtain ⟨kindB, inB, labelB, _⟩ := ofMessage s' τ' hasB
          obtain ⟨unitsB, okB, whole⟩ := Derived.entryOf_message eb
          obtain ⟨fb, rb, lb, wb, rfl⟩ := Derived.unitsUnder_ok okB
          have units : fa ++ ra = fb ++ rb := congrArg Prod.fst whole
          obtain ⟨label, rest⟩ := Derived.label_cancel lawful labelA labelB la lb units
          obtain rfl : s = s' := msgLabel_injective label
          obtain rfl : τ = τ' := oneType _ inA _ inB rfl
          obtain ⟨value, _⟩ := readsA.cancel crossA crossB wa wb (r := []) (r' := [])
            (by rw [rest])
          rw [value]
      | coin s' counts =>
          obtain ⟨planned, inside, at_⟩ := tb
          obtain ⟨unitsB, okB, whole⟩ := Derived.entryOf_coin eb
          have lb := Derived.labelUnits_ok okB
          have units : fa ++ ra = unitsB ++ [] := by
            rw [List.append_nil]
            exact congrArg Prod.fst whole
          have labelB : drawLabel s' ∈ d.labels L := by
            rw [← at_]
            exact Derived.drawLabel_mem inside
          exact absurd (Derived.label_cancel lawful labelA labelB la lb units).1
            (msgLabel_ne_drawLabel s s')
  | coin s counts =>
      obtain ⟨plannedA, insideA, atA⟩ := ta
      have labelA : drawLabel s ∈ d.labels L := by
        rw [← atA]
        exact Derived.drawLabel_mem insideA
      obtain ⟨unitsA, okA, rfl⟩ := Derived.entryOf_coin ea
      have la := Derived.labelUnits_ok okA
      cases b with
      | message s' τ' x' =>
          obtain ⟨hasB, crossB⟩ := tb
          obtain ⟨kindB, inB, labelB, _⟩ := ofMessage s' τ' hasB
          obtain ⟨unitsB, okB, whole⟩ := Derived.entryOf_message eb
          obtain ⟨fb, rb, lb, wb, rfl⟩ := Derived.unitsUnder_ok okB
          have units : fb ++ rb = unitsA ++ [] := by
            rw [List.append_nil]
            exact (congrArg Prod.fst whole).symm
          exact absurd (Derived.label_cancel lawful labelB labelA lb la units).1
            (msgLabel_ne_drawLabel s' s)
      | coin s' counts' =>
          obtain ⟨plannedB, insideB, atB⟩ := tb
          have labelB : drawLabel s' ∈ d.labels L := by
            rw [← atB]
            exact Derived.drawLabel_mem insideB
          obtain ⟨unitsB, okB, whole⟩ := Derived.entryOf_coin eb
          have lb := Derived.labelUnits_ok okB
          have units : unitsA ++ [] = unitsB ++ [] := by
            rw [List.append_nil, List.append_nil]
            exact congrArg Prod.fst whole
          obtain rfl : s = s' :=
            drawLabel_injective (Derived.label_cancel lawful labelA labelB la lb units).1
          have same : counts = counts' := congrArg (fun e => e.2.1) whole
          rw [same]

/-- **The entries of a view name the view**: two views of typed elements with the same entries
are one view. -/
theorem Derived.entriesOf_injective {d : L.DerivedPart} (lawful : L.UnitsLawful M d)
    (oneType : d.OneTypeASite) :
    ∀ (view view' : List (Seen M)), (∀ seen, seen ∈ view → d.Typed M L seen) →
      (∀ seen, seen ∈ view' → d.Typed M L seen) →
      ∀ entries, d.entriesOf M L view = some entries → d.entriesOf M L view' = some entries →
        view = view'
  | [], [], _, _, _, _, _ => rfl
  | [], b :: rest, _, _, entries, ea, eb => by
      cases ea
      unfold Derived.entriesOf at eb
      split at eb
      · cases eb
      · cases eb
  | a :: rest, [], _, _, entries, ea, eb => by
      cases eb
      unfold Derived.entriesOf at ea
      split at ea
      · cases ea
      · cases ea
  | a :: rest, b :: rest', ta, tb, entries, ea, eb => by
      unfold Derived.entriesOf at ea eb
      split at ea
      · next entryA entriesA oneA moreA =>
          cases ea
          split at eb
          · next entryB entriesB oneB moreB =>
              obtain ⟨head, tail⟩ := List.cons.inj (Option.some.inj eb)
              subst head
              subst tail
              have first := Derived.entryOf_injective lawful oneType
                (ta a List.mem_cons_self) (tb b List.mem_cons_self) oneA oneB
              have others := Derived.entriesOf_injective lawful oneType rest rest'
                (fun seen inside => ta seen (List.mem_cons_of_mem _ inside))
                (fun seen inside => tb seen (List.mem_cons_of_mem _ inside)) _ moreA moreB
              rw [first, others]
          · cases eb
      · cases ea

/-- As many lists of units as items. -/
theorem unitsOfEach_length {α U : Type} (one : Nat → α → Except Stop (List U)) :
    ∀ (items : List α) (i : Nat) (all : List (List U)),
      unitsOfEach one i items = .ok all → all.length = items.length
  | [], _, all, made => by cases made; rfl
  | item :: rest, i, all, made => by
      unfold unitsOfEach at made
      split at made
      · cases made
      · next units _ =>
          split at made
          · next more others =>
              cases made
              exact congrArg (· + 1) (unitsOfEach_length one rest (i + 1) more others)
          · cases made

/-- **The units of a statement name the statement**: two statements of the same types, whose
values cross, with the same units under the labels of their numbers, are one statement. -/
theorem Derived.statementUnits_injective {d : L.DerivedPart} (lawful : L.UnitsLawful M d) :
    ∀ (statement statement' : List ((τ : V.Ty) × M.Val τ)) (i : Nat)
      (all : List (List (M.Val d.unitTy))),
      statement.map (·.1) = statement'.map (·.1) →
      (∀ input, input ∈ statement → Ty.Crosses M.toCarriers input.1 input.2 ∧
        (d.format M L input.1).ReadsBack (Ty.Crosses M.toCarriers input.1)) →
      (∀ input, input ∈ statement' → Ty.Crosses M.toCarriers input.1 input.2) →
      (∀ j, j < statement.length → stmtLabel (i + j) ∈ d.labels L) →
      unitsOfEach (fun i input =>
        d.unitsUnder M L (Lines.refusesStatement i) (stmtLabel i) (stmtLabel_bytes i) input.2)
        i statement = .ok all →
      unitsOfEach (fun i input =>
        d.unitsUnder M L (Lines.refusesStatement i) (stmtLabel i) (stmtLabel_bytes i) input.2)
        i statement' = .ok all →
      statement = statement'
  | [], [], _, _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, types, _, _, _, _, _ => by cases types
  | _ :: _, [], _, _, types, _, _, _, _, _ => by cases types
  | ⟨τ, x⟩ :: rest, ⟨τ', x'⟩ :: rest', i, all, types, good, good', fits, made, made' => by
      obtain ⟨head, others⟩ := List.cons.inj types
      have head' : τ = τ' := head
      subst head'
      unfold unitsOfEach at made made'
      split at made
      · cases made
      · next units wrote =>
          split at made
          · next more later =>
              cases made
              split at made'
              · cases made'
              · next units' wrote' =>
                  split at made'
                  · next more' later' =>
                      obtain ⟨sameUnits, sameMore⟩ := List.cons.inj (Except.ok.inj made')
                      subst sameUnits
                      subst sameMore
                      obtain ⟨fa, ra, la, wa, rfl⟩ := Derived.unitsUnder_ok wrote
                      obtain ⟨fb, rb, lb, wb, whole⟩ := Derived.unitsUnder_ok wrote'
                      have fit := fits 0 (Nat.zero_lt_succ _)
                      rw [Nat.add_zero] at fit
                      obtain ⟨_, restUnits⟩ := Derived.label_cancel lawful fit fit la lb whole
                      obtain ⟨crosses, reads⟩ := good ⟨τ, x⟩ List.mem_cons_self
                      obtain ⟨value, _⟩ := reads.cancel
                        crosses (good' ⟨τ, x'⟩ List.mem_cons_self) wa wb (r := []) (r' := [])
                        (by rw [restUnits])
                      have tailSame := Derived.statementUnits_injective lawful rest rest'
                        (i + 1) _ others
                        (fun input inside => good input (List.mem_cons_of_mem _ inside))
                        (fun input inside => good' input (List.mem_cons_of_mem _ inside))
                        (fun j below => by
                          have := fits (j + 1) (Nat.succ_lt_succ below)
                          rw [Nat.add_assoc, Nat.add_comm 1 j]
                          exact this)
                        later later'
                      have value' : x = x' := value
                      rw [value', tailSame]
                  · cases made'
          · cases made

variable (M L)

/-- **The transcript of a statement and a view**: the statement's entries, then the view's. -/
def Derived.transcriptOf (d : L.DerivedPart) (statement : List ((τ : V.Ty) × M.Val τ))
    (view : List (Seen M)) : Option (M.Val (transcriptTy d.unitTy)) :=
  match d.firstAsked M L statement, d.entriesOf M L view with
  | .ok first, some entries => some (first ++ entries)
  | _, _ => none

variable {M L}

/-- **The transcript names the statement and the view.** For a derived scheme whose unit
layout reads back what it writes: two statements of the entry's types whose values cross, and
two views of typed elements, with one transcript, are one statement and one view. The cover
gives that the table of what is absorbed has one type a site. -/
theorem Derived.transcriptOf_injective {d : L.DerivedPart} (some_ : L.derived = some d)
    (lawful : L.UnitsLawful M d)
    {statement statement' : List ((τ : V.Ty) × M.Val τ)}
    (types : statement.map (·.1) = statementOf L.entry L.prover L.verifier)
    (types' : statement'.map (·.1) = statementOf L.entry L.prover L.verifier)
    (crosses : ∀ input, input ∈ statement → Ty.Crosses M.toCarriers input.1 input.2)
    (crosses' : ∀ input, input ∈ statement' → Ty.Crosses M.toCarriers input.1 input.2)
    {view view' : List (Seen M)} (typed : ∀ seen, seen ∈ view → d.Typed M L seen)
    (typed' : ∀ seen, seen ∈ view' → d.Typed M L seen)
    {transcript : M.Val (transcriptTy d.unitTy)}
    (made : d.transcriptOf M L statement view = some transcript)
    (made' : d.transcriptOf M L statement' view' = some transcript) :
    statement = statement' ∧ view = view' := by
  have oneType := L.derived_oneType some_
  unfold Derived.transcriptOf at made made'
  split at made
  · next first entries began listed =>
      cases made
      split at made'
      · next first' entries' began' listed' =>
          have whole : first' ++ entries' = first ++ entries := Option.some.inj made'
          unfold Derived.firstAsked at began began'
          split at began
          · next inputs units =>
              cases began
              split at began'
              · next inputs' units' =>
                  cases began'
                  have length : inputs.length = statement.length :=
                    unitsOfEach_length _ statement 0 inputs units
                  have length' : inputs'.length = statement'.length :=
                    unitsOfEach_length _ statement' 0 inputs' units'
                  have same : statement.length = statement'.length := by
                    rw [← List.length_map (f := (·.1)), types, ← types', List.length_map]
                  obtain ⟨firsts, rests⟩ := List.append_inj whole (by
                    rw [List.length_map, List.length_map, length, length', same])
                  have inputsSame : inputs' = inputs := by
                    have fsts := congrArg (List.map Prod.fst) firsts
                    simpa [List.map_map, Function.comp_def] using fsts
                  subst inputsSame
                  subst rests
                  have one := Derived.statementUnits_injective lawful statement statement'
                    0 inputs' (types.trans types'.symm)
                    (fun input inside => ⟨crosses input inside, lawful.values input.1
                      (List.mem_append_left _ (by
                        rw [← types]
                        exact List.mem_map.mpr ⟨input, inside, rfl⟩))⟩)
                    crosses'
                    (fun j below => by
                      rw [Nat.zero_add]
                      exact d.stmtLabel_mem (by
                        rw [← types, List.length_map]
                        exact below))
                    units units'
                  exact ⟨one, Derived.entriesOf_injective lawful oneType view view' typed
                    typed' _ listed listed'⟩
              · cases began'
          · cases began
      · cases made'
  · cases made

/-! ## The transcript of a view with one more element, and with one more draw -/

/-- A transcript with one more draw after an entry at its end has the count at that entry. -/
theorem Transcript.drawn_append {U : Type} :
    ∀ (entries : List (List U × (List Nat × Unit))) (last : List U × (List Nat × Unit))
      (count : Nat),
      Transcript.drawn (entries ++ [last]) count =
        entries ++ [(last.1, (last.2.1 ++ [count], ()))]
  | [], _, _ => rfl
  | [one], last, count => by
      show one :: Transcript.drawn [last] count = _
      rfl
  | first :: second :: rest, last, count => by
      show first :: Transcript.drawn ((second :: rest) ++ [last]) count = _
      rw [Transcript.drawn_append (second :: rest) last count]
      rfl

/-- The units of a label are the same whatever stop a refusal would give. -/
theorem Derived.labelUnits_any {d : L.DerivedPart} {refused : Stop} (refused' : Stop)
    {label : List Nat} {bytes : ∀ b, b ∈ label → b < 256} {units : List (M.Val d.unitTy)}
    (ok : d.labelUnits M L refused label bytes = .ok units) :
    d.labelUnits M L refused' label bytes = .ok units := by
  have wrote := Derived.labelUnits_ok ok
  unfold Derived.labelUnits
  rw [wrote]

/-- And the units of a value under a label. -/
theorem Derived.unitsUnder_any {d : L.DerivedPart} {refused : Stop} (refused' : Stop)
    {label : List Nat} {bytes : ∀ b, b ∈ label → b < 256} {τ : V.Ty} {x : M.Val τ}
    {units : List (M.Val d.unitTy)}
    (ok : d.unitsUnder M L refused label bytes x = .ok units) :
    d.unitsUnder M L refused' label bytes x = .ok units := by
  obtain ⟨first, rest, labelled, wrote, rfl⟩ := Derived.unitsUnder_ok ok
  unfold Derived.unitsUnder Derived.labelUnits
  rw [labelled]
  dsimp only
  rw [wrote]

/-- The entries of a view with one more element. -/
theorem Derived.entriesOf_append {d : L.DerivedPart} (seen : Seen M)
    {entry : List (M.Val d.unitTy) × (List Nat × Unit)} (one : d.entryOf M L seen = some entry) :
    ∀ (view : List (Seen M)) (entries : List (List (M.Val d.unitTy) × (List Nat × Unit))),
      d.entriesOf M L view = some entries →
        d.entriesOf M L (view ++ [seen]) = some (entries ++ [entry])
  | [], entries, made => by
      cases made
      show (match d.entryOf M L seen, d.entriesOf M L [] with
        | some entry, some entries => some (entry :: entries)
        | _, _ => none) = _
      rw [one]
      rfl
  | first :: rest, entries, made => by
      have made' : (match d.entryOf M L first, d.entriesOf M L rest with
        | some entry, some entries => some (entry :: entries)
        | _, _ => none) = some entries := made
      cases head : d.entryOf M L first with
      | none => rw [head] at made'; cases made'
      | some e =>
          cases others : d.entriesOf M L rest with
          | none => rw [head, others] at made'; cases made'
          | some es =>
              rw [head, others] at made'
              cases made'
              show (match d.entryOf M L first, d.entriesOf M L (rest ++ [seen]) with
                | some entry, some entries => some (entry :: entries)
                | _, _ => none) = _
              rw [head, Derived.entriesOf_append seen one rest es others]
              rfl

/-- **The transcript of a view with one more element**: the transcript, then the element's
entry. -/
theorem Derived.transcriptOf_append {d : L.DerivedPart}
    {statement : List ((τ : V.Ty) × M.Val τ)} {view : List (Seen M)} (seen : Seen M)
    {transcript : M.Val (transcriptTy d.unitTy)}
    {entry : List (M.Val d.unitTy) × (List Nat × Unit)}
    (made : d.transcriptOf M L statement view = some transcript)
    (one : d.entryOf M L seen = some entry) :
    d.transcriptOf M L statement (view ++ [seen]) = some (transcript ++ [entry]) := by
  unfold Derived.transcriptOf at made ⊢
  cases began : d.firstAsked M L statement with
  | error why => rw [began] at made; cases made
  | ok first =>
      cases listed : d.entriesOf M L view with
      | none => rw [began, listed] at made; cases made
      | some entries =>
          rw [began, listed] at made
          cases made
          rw [Derived.entriesOf_append seen one view entries listed]
          exact congrArg some (List.append_assoc first entries [entry]).symm

/-- The entries of a view with one more element are the view's and the element's. -/
theorem Derived.entriesOf_append_inv {d : L.DerivedPart} (seen : Seen M) :
    ∀ (view : List (Seen M)) (entries : List (List (M.Val d.unitTy) × (List Nat × Unit))),
      d.entriesOf M L (view ++ [seen]) = some entries →
        ∃ before entry, d.entriesOf M L view = some before ∧
          d.entryOf M L seen = some entry ∧ entries = before ++ [entry]
  | [], entries, made => by
      have made' : (match d.entryOf M L seen, d.entriesOf M L [] with
        | some entry, some entries => some (entry :: entries)
        | _, _ => none) = some entries := made
      cases one : d.entryOf M L seen with
      | none => rw [one] at made'; cases made'
      | some entry =>
          rw [one] at made'
          exact ⟨[], entry, rfl, rfl, (Option.some.inj made').symm⟩
  | first :: rest, entries, made => by
      have made' : (match d.entryOf M L first, d.entriesOf M L (rest ++ [seen]) with
        | some entry, some entries => some (entry :: entries)
        | _, _ => none) = some entries := made
      cases head : d.entryOf M L first with
      | none => rw [head] at made'; cases made'
      | some e =>
          cases others : d.entriesOf M L (rest ++ [seen]) with
          | none => rw [head, others] at made'; cases made'
          | some es =>
              rw [head, others] at made'
              cases made'
              obtain ⟨before, entry, listed, one, rfl⟩ :=
                Derived.entriesOf_append_inv seen rest es others
              refine ⟨e :: before, entry, ?_, one, rfl⟩
              show (match d.entryOf M L first, d.entriesOf M L rest with
                | some entry, some entries => some (entry :: entries)
                | _, _ => none) = _
              rw [head, listed]

/-- **The transcript of a view whose last coin has one more draw** is the transcript with one
more draw (`Transcript.drawn`). -/
theorem Derived.transcriptOf_drawn {d : L.DerivedPart}
    {statement : List ((τ : V.Ty) × M.Val τ)} {base : List (Seen M)} {site : Site}
    {counts : List Nat} (count : Nat) {transcript : M.Val (transcriptTy d.unitTy)}
    (made : d.transcriptOf M L statement (base ++ [.coin site counts]) = some transcript) :
    d.transcriptOf M L statement (base ++ [.coin site (counts ++ [count])]) =
      some (Transcript.drawn transcript count) := by
  unfold Derived.transcriptOf at made ⊢
  cases began : d.firstAsked M L statement with
  | error why => rw [began] at made; cases made
  | ok first =>
      cases listed : d.entriesOf M L (base ++ [.coin site counts]) with
      | none => rw [began, listed] at made; cases made
      | some entries =>
          rw [began, listed] at made
          cases made
          obtain ⟨before, entry, baseListed, one, rfl⟩ :=
            Derived.entriesOf_append_inv _ base entries listed
          obtain ⟨units, labelled, rfl⟩ := Derived.entryOf_coin one
          have more : d.entryOf M L (.coin site (counts ++ [count])) =
              some (units, (counts ++ [count], ())) := by
            show (match d.labelUnits M L .undefined (drawLabel site) (drawLabel_bytes site) with
              | .ok units => some (units, (counts ++ [count], ()))
              | .error _ => none) = _
            rw [labelled]
          rw [Derived.entriesOf_append _ more base before baseListed]
          refine congrArg some ?_
          show first ++ (before ++ [(units, (counts ++ [count], ()))]) =
            Transcript.drawn (first ++ (before ++ [(units, (counts, ()))])) count
          rw [← List.append_assoc, ← List.append_assoc, Transcript.drawn_append]

/-! ## What the verifier's asking line has taken, read off the events below it -/

/-- The coin and the number of a draw, where an occurrence is that of a draw that a line of
the key made. -/
def drawOf (own : Key) (at' : Occurrence) : Option (Occurrence × Nat) :=
  match at'.path with
  | .line k :: .iteration k' n :: rest =>
      if k = own ∧ k' = own then some (⟨rest, at'.key⟩, n) else none
  | _ => none

/-- The coin of a tell, where an occurrence is one that a line told at under the key. -/
def toldOf (tell : Key) (at' : Occurrence) : Option Occurrence :=
  match at'.path with
  | .line k :: rest => if k = tell then some ⟨rest, at'.key⟩ else none
  | _ => none

theorem drawOf_drawAt (own : Key) (at_ : Occurrence) (n : Nat) :
    drawOf own (Telling.drawAt own at_ n) = some (at_, n) := by
  simp [drawOf, Telling.drawAt, Occurrence.under]

theorem toldOf_under (tell : Key) (at_ : Occurrence) :
    toldOf tell (at_.under (.line tell)) = some at_ := by
  simp [toldOf, Occurrence.under]

theorem drawOf_unadded (own : Key) {at_ : Occurrence} (clean : at_.addedByLine = false) :
    drawOf own at_ = none := by
  obtain ⟨path, key⟩ := at_
  cases path with
  | nil => rfl
  | cons frame rest => cases frame <;> first | rfl | cases clean

theorem toldOf_unadded (tell : Key) {at_ : Occurrence} (clean : at_.addedByLine = false) :
    toldOf tell at_ = none := by
  obtain ⟨path, key⟩ := at_
  cases path with
  | nil => rfl
  | cons frame rest => cases frame <;> first | rfl | cases clean

/-- The count of the units that a request of a draw asks: its reply's size. -/
def countOf : V.Ty → Nat
  | .seq _ (some count) => count
  | _ => 0

variable (M)

/-- A view whose last coin has one more draw. -/
def Seen.drawn : List (Seen M) → Nat → List (Seen M)
  | [], _ => []
  | [last], count =>
      match last with
      | .coin site counts => [.coin site (counts ++ [count])]
      | other => [other]
  | first :: second :: rest, count => first :: Seen.drawn (second :: rest) count

variable {M}

theorem Seen.drawn_append (site : Site) (counts : List Nat) (count : Nat) :
    ∀ (base : List (Seen M)),
      Seen.drawn M (base ++ [.coin site counts]) count = base ++ [.coin site (counts ++ [count])]
  | [] => rfl
  | [one] => by
      show one :: Seen.drawn M [.coin site counts] count = _
      rfl
  | first :: second :: rest => by
      show first :: Seen.drawn M ((second :: rest) ++ [.coin site counts]) count = _
      rw [Seen.drawn_append site counts count (second :: rest)]
      rfl

variable (M)

/-- The view after a draw of a count at a coin: the coin with that count where it is the
coin's first draw, and one more count at the last coin otherwise; a draw was asked. -/
def Seen.afterDraw (q : List (Seen M) × Bool) (at_ : Occurrence) (n count : Nat) :
    List (Seen M) × Bool :=
  if n = 0 then (q.1 ++ [.coin at_.site [count]], true) else (Seen.drawn M q.1 count, true)

/-- **The view after an event below the verifier's asking line**, with whether a draw was
asked since the last tell. A message that the verifier gets from the prover joins the view,
whatever the record's table says of it. -/
def seenAfter (prover : Role) (tell own : Key)
    (q : List (Seen M) × Bool) : (op : ROp M) → (RSig M).Reply op → List (Seen M) × Bool
  | .get _ giver at_ τ, x =>
      if giver = prover then (q.1 ++ [.message at_.site τ x], q.2) else q
  | .own (.request _) _ at' _ _ τ', _ =>
      match drawOf own at' with
      | some (at_, n) => Seen.afterDraw M q at_ n (countOf τ')
      | none => q
  | .give _ _ at' _ _, _ =>
      match toldOf tell at' with
      | some at_ => if q.2 = true then (q.1, false) else (q.1 ++ [.coin at_.site []], false)
      | none => q
  | .own (.coin _) _ _ _ _ _, _ => q
  | .hear _ _ _ _, _ => q
  | .begin _, _ => q
  | .settle _, _ => q

variable (L)

/-- **What the automaton allows below the verifier's asking line**: a request at the
occurrence of the draw numbered `n` of a coin, which the line makes, is of the line's service
and asks units of the suite's unit type; the view after the draw ends with that coin, at its
site, with `n + 1` counts; every element of that view is at a place of the record
(`Lines.Derived.Placed`); and the request's operands are the session's bytes and the
transcript of the statement and of that view. Every other event is allowed. -/
def Derived.asksOf (d : L.DerivedPart) (statement : List ((τ : V.Ty) × M.Val τ))
    (service own : Key) (q : List (Seen M) × Bool) : ROp M → Prop
  | .own (.request asked) _ at' ins payload τ' =>
      ∀ at_ n, drawOf own at' = some (at_, n) →
        asked = service ∧ τ' = .seq d.unitTy (some (countOf τ')) ∧
        (∃ base counts, (Seen.afterDraw M q at_ n (countOf τ')).1 =
          base ++ [.coin at_.site counts] ∧ counts.length = n + 1) ∧
        (∀ seen, seen ∈ (Seen.afterDraw M q at_ n (countOf τ')).1 → d.Placed M L seen) ∧
        ∃ transcript : M.Val (transcriptTy d.unitTy),
          d.transcriptOf M L statement (Seen.afterDraw M q at_ n (countOf τ')).1 =
            some transcript ∧
          (⟨ins, payload⟩ : (ins : List V.Ty) × HList M.Val ins) =
            ⟨[bytesTy, transcriptTy d.unitTy],
              .cons (labelValue M d.session d.sessionBytes) (.cons transcript .nil)⟩
  | _ => True

variable {M L}

/-- A coin with a plan is at a place of the record. -/
theorem Derived.plan_placed {d : L.DerivedPart} {slot : Slot} {law : V.LawKey} {τ : V.Ty}
    {draw : Draw V L.admitted.program.headers.fns d.unitTy τ}
    (planned : d.plan L slot law τ = some draw) (counts : List Nat) :
    d.Placed M L (.coin slot.site counts) := by
  unfold Derived.plan at planned
  cases found : d.derived.find slot τ with
  | none => rw [found] at planned; cases planned
  | some entry => exact ⟨_, SlotTable.mem_of_find d.derived slot τ entry found, rfl⟩

/-- **The record's table has every message that the analysis of the entry's shape flags**:
the cover's clause, as the hypothesis of the order (`AbsorbsFlagged`). -/
theorem derived_flagged {d : L.DerivedPart} (some_ : L.derived = some d) :
    AbsorbsFlagged d.flags L.prover L.verifier
      (L.entry.shape.eventsWithAbsorb L.prover L.verifier [] id false) := by
  intro e inside need kind giver getters ofClass from_ to
  have listed : e ∈ L.toData.events := by
    unfold Lines.Data.events
    rw [show L.toData.derived = some d from some_]
    exact inside
  have covered := L.covered
  simp only [Lines.Data.covers, Bool.and_eq_true] at covered
  have here := List.all_eq_true.mp covered.1.1.1.1 e listed
  rw [ofClass] at here
  dsimp only at here
  rw [ite_eq_left ⟨from_, to⟩] at here
  have second := ((Bool.and_eq_true _ _).mp here).2
  rw [show L.toData.derived = some d from some_] at second
  dsimp only at second
  rw [need] at second
  exact second

/-- **Under the verifier's asking line, each draw asks with the transcript of the statement
and of everything that the verifier has got from the prover.** For a process that asks at
occurrences of a program and asks no coin that the prover hears after a message of the prover
that the record's table leaves out (`Program.AbsorbsFirst`, which the verifier's meaning does:
`roleMeaning_absorbsFirst`), from the transcript of the statement. -/
theorem Derived.asking_names (d : L.DerivedPart) (service tell own : Key)
    (statement : List ((τ : V.Ty) × M.Val τ)) {first : M.Val (transcriptTy d.unitTy)}
    (began : d.firstAsked M L statement = .ok first) {A : Type} (p : Program M A)
    (ordered : Process.Follows (fun _ _ => True)
      (fun late op => absorbsFirstAllows M L.prover late op ∧ (ROp.occurrence M op).OfProgram)
      (absorbsFirstNext M d.flags L.prover) (fun _ _ => True) (fun _ _ => True) false p) :
    Process.Follows (fun _ _ => True) (d.asksOf M L statement service own)
      (seenAfter M L.prover tell own) (fun _ _ => True) (fun _ _ => True) ([], false)
      (((d.asking M L service).onVerifier L.prover tell own).run p first) := by
  have start : d.transcriptOf M L statement [] = some first := by
    unfold Derived.transcriptOf
    rw [began]
    show some (first ++ []) = _
    rw [List.append_nil]
  refine Process.Follows.mono (fun _ _ ok => ok) (fun _ _ ok => ok) (fun _ _ _ => trivial)
    (fun _ _ stop => stop) _ _
    (Process.Follows.under ((d.asking M L service).onVerifier L.prover tell own)
      (fun (late : Bool) (q' : List (Seen M) × Bool) (s : M.Val (transcriptTy d.unitTy)) =>
        late = false → q'.2 = false ∧ d.transcriptOf M L statement q'.1 = some s ∧
          ∀ seen, seen ∈ q'.1 → d.Placed M L seen)
      (fun op s late q' ok related => ?_) (fun _ _ _ _ _ _ => trivial) p first false
      ([], false) (fun _ => ⟨rfl, start, fun _ inside => nomatch inside⟩) ordered)
  cases op with
  | get kind giver at_ τ =>
      have program : at_.OfProgram := ok.2
      refine ⟨trivial, fun x _ => ?_⟩
      by_cases mine : giver = L.prover
      · have state : seenAfter M L.prover tell own q' (.get kind giver at_ τ) x =
            (q'.1 ++ [.message at_.site τ x], q'.2) := by
          show (if _ then _ else _) = _
          rw [ite_eq_left mine]
        rw [state]
        by_cases flagged : d.flags at_.slot kind τ = true
        · show Process.Follows _ _ _ _ _ _
            (if giver = L.prover ∧ d.flags at_.slot kind τ = true then
              (d.asking M L service).absorbed id s at_ τ x x
            else .done (x, s))
          rw [ite_eq_left ⟨mine, flagged⟩]
          cases wrote : d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
              (msgLabel_bytes at_.slot.site) x with
          | error why =>
              have failed : (d.asking M L service).absorb s at_ τ x = .error why := by
                show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
                  (msgLabel_bytes at_.slot.site) x >>= fun units =>
                    Except.ok (s ++ [(units, ([], ()))])) = _
                rw [wrote]
                rfl
              unfold Telling.absorbed
              rw [failed]
              trivial
          | ok units =>
              have taken : (d.asking M L service).absorb s at_ τ x =
                  .ok (s ++ [(units, ([], ()))]) := by
                show (d.unitsUnder M L (Lines.refusesAt at_) (msgLabel at_.slot.site)
                  (msgLabel_bytes at_.slot.site) x >>= fun units =>
                    Except.ok (s ++ [(units, ([], ()))])) = _
                rw [wrote]
                rfl
              unfold Telling.absorbed
              rw [taken]
              have entry : d.entryOf M L (.message at_.site τ x) = some (units, ([], ())) := by
                show (match d.unitsUnder M L .undefined (msgLabel at_.slot.site)
                    (msgLabel_bytes at_.slot.site) x with
                  | .ok units => some (units, (([] : List Nat), ()))
                  | .error _ => none) = _
                rw [Derived.unitsUnder_any .undefined wrote]
              have placed : d.Placed M L (.message at_.site τ x) := by
                have found : (d.absorbed.find at_.slot τ).any (fun found => decide (found = kind)) =
                    true := flagged
                rw [Occurrence.slot_ofProgram program] at found
                show (d.absorbed.find (Slot.ofSite at_.site) τ).isSome = true
                cases at' : d.absorbed.find (Slot.ofSite at_.site) τ with
                | none => rw [at'] at found; cases found
                | some _ => rfl
              refine ⟨trivial, fun clear => ?_⟩
              obtain ⟨flag, made, places⟩ := related (absorbsFirstNext_clear clear)
              refine ⟨flag, Derived.transcriptOf_append _ made entry, fun seen inside => ?_⟩
              rcases List.mem_append.mp inside with early | last
              · exact places seen early
              · cases List.mem_singleton.mp last
                exact placed
        · show Process.Follows _ _ _ _ _ _
            (if giver = L.prover ∧ d.flags at_.slot kind τ = true then
              (d.asking M L service).absorbed id s at_ τ x x
            else .done (x, s))
          rw [ite_eq_right fun both => flagged both.2]
          refine ⟨trivial, fun clear => ?_⟩
          have left : ROp.leftOut M d.flags L.prover (.get kind giver at_ τ) = true := by
            show (decide (giver = L.prover) && !d.flags at_.slot kind τ) = true
            rw [decide_eq_true mine, Bool.not_eq_true _ |>.mp flagged]
            rfl
          rw [absorbsFirstNext_left left] at clear
          cases clear
      · have state : seenAfter M L.prover tell own q' (.get kind giver at_ τ) x = q' := by
          show (if _ then _ else _) = _
          rw [ite_eq_right mine]
        rw [state]
        show Process.Follows _ _ _ _ _ _
          (if giver = L.prover ∧ d.flags at_.slot kind τ = true then
            (d.asking M L service).absorbed id s at_ τ x x
          else .done (x, s))
        rw [ite_eq_right fun both => mine both.1]
        exact ⟨trivial, fun clear => related (absorbsFirstNext_clear clear)⟩
  | own kind hearers at_ ins payload τ =>
      have unadded : at_.addedByLine = false := Occurrence.addedByLine_ofProgram ok.2
      cases kind with
      | request service' =>
          refine ⟨fun at0 n found => ?_, fun v _ => ?_⟩
          · rw [drawOf_unadded own unadded] at found
            cases found
          · have state : seenAfter M L.prover tell own q'
                (.own (.request service') hearers at_ ins payload τ) v = q' := by
              show (match drawOf own at_ with
                | some (at_, n) => Seen.afterDraw M q' at_ n (countOf τ)
                | none => q') = q'
              rw [drawOf_unadded own unadded]
            rw [state]
            exact ⟨trivial, fun clear => related (absorbsFirstNext_clear clear)⟩
      | coin law =>
          by_cases hears : L.prover ∈ hearers
          · have clear₀ : late = false := by
              cases late with
              | false => rfl
              | true =>
                  have heard : decide (L.prover ∈ hearers) = false := ok.1 rfl
                  exact absurd hears (of_decide_eq_false heard)
            obtain ⟨flag, made₀, places⟩ := related clear₀
            show Process.Follows _ _ _ _ _ _
              (if L.prover ∈ hearers then
                (d.asking M L service).coinOnVerifier tell own s law hearers at_ τ
              else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, s))
            rw [ite_eq_left hears]
            unfold Telling.coinOnVerifier
            cases begun : (d.asking M L service).begin s at_ law τ with
            | error why => trivial
            | ok b =>
                obtain ⟨label, labelled, state, coinPlaced⟩ : ∃ label,
                    d.labelUnits M L (Lines.refusesAt at_) (drawLabel at_.slot.site)
                      (drawLabel_bytes at_.slot.site) = .ok label ∧
                    b.2 = s ++ [(label, ([], ()))] ∧
                    ∀ counts, d.Placed M L (.coin at_.site counts) := by
                  unfold Telling.begin at begun
                  split at begun
                  · cases begun
                  · next draw planned =>
                      have begun' : (d.labelUnits M L (Lines.refusesAt at_)
                          (drawLabel at_.slot.site) (drawLabel_bytes at_.slot.site) >>=
                          fun label => Except.ok (draw, s ++ [(label, (([] : List Nat), ()))])) =
                            .ok b := begun
                      cases labelled : d.labelUnits M L (Lines.refusesAt at_)
                          (drawLabel at_.slot.site) (drawLabel_bytes at_.slot.site) with
                      | error why => rw [labelled] at begun'; cases begun'
                      | ok label =>
                          rw [labelled] at begun'
                          cases begun'
                          exact ⟨label, rfl, rfl, Derived.plan_placed planned⟩
                have labelEntry : d.entryOf M L (.coin at_.site []) = some (label, ([], ())) := by
                  show (match d.labelUnits M L .undefined (drawLabel at_.slot.site)
                      (drawLabel_bytes at_.slot.site) with
                    | .ok units => some (units, (([] : List Nat), ()))
                    | .error _ => none) = _
                  rw [Derived.labelUnits_any .undefined labelled]
                have opened := Derived.transcriptOf_append (.coin at_.site []) made₀ labelEntry
                have placesWith : ∀ counts seen, seen ∈ q'.1 ++ [Seen.coin at_.site counts] →
                    d.Placed M L seen := by
                  intro counts seen inside
                  rcases List.mem_append.mp inside with early | last
                  · exact places seen early
                  · cases List.mem_singleton.mp last
                    exact coinPlaced counts
                dsimp only
                refine Process.Follows.bind
                  (Draw.run_follows M
                    (R := fun (v : List (Seen M) × Bool)
                        (ρ : M.Val (transcriptTy d.unitTy) × Nat) =>
                      ∃ counts : List Nat, counts.length = ρ.2 ∧
                        d.transcriptOf M L statement (q'.1 ++ [.coin at_.site counts]) =
                          some ρ.1 ∧
                        ((ρ.2 = 0 ∧ v = (q'.1, false)) ∨
                          (0 < ρ.2 ∧ v = (q'.1 ++ [.coin at_.site counts], true))))
                    (fun v ρ count kept => ?_) (fun _ _ _ _ _ _ => trivial) (fun _ => trivial)
                    (fun _ => trivial) b.1 q' (b.2, 0)
                    ⟨[], rfl, by rw [state]; exact opened, .inl ⟨rfl, Prod.ext rfl flag⟩⟩)
                  fun v out kept => ?_
                · obtain ⟨counts, length, made, where_⟩ := kept
                  have after : Seen.afterDraw M v at_ ρ.2 count =
                      (q'.1 ++ [.coin at_.site (counts ++ [count])], true) := by
                    rcases where_ with ⟨zero, rfl⟩ | ⟨positive, rfl⟩
                    · have none_ : counts = [] := List.length_eq_zero_iff.mp (length.trans zero)
                      subst none_
                      show (if ρ.2 = 0 then _ else _) = _
                      rw [ite_eq_left zero]
                      rfl
                    · show (if ρ.2 = 0 then _ else _) = _
                      rw [ite_eq_right (Nat.pos_iff_ne_zero.mp positive)]
                      show (Seen.drawn M (q'.1 ++ [.coin at_.site counts]) count, true) = _
                      rw [Seen.drawn_append]
                  have drawn := Derived.transcriptOf_drawn count made
                  refine ⟨fun at0 n found => ?_, fun units _ => ?_⟩
                  · have found' : drawOf own (Telling.drawAt own at_ ρ.2) = some (at0, n) := found
                    rw [drawOf_drawAt] at found'
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj found')
                    refine ⟨rfl, rfl, ⟨q'.1, counts ++ [count], ?_, ?_⟩, ?_,
                      Transcript.drawn ρ.1 count, ?_, rfl⟩
                    · show (Seen.afterDraw M v at_ ρ.2 count).1 = _
                      rw [after]
                    · rw [List.length_append, length]
                      rfl
                    · show ∀ seen, seen ∈ (Seen.afterDraw M v at_ ρ.2 count).1 → _
                      rw [after]
                      exact placesWith _
                    · show d.transcriptOf M L statement (Seen.afterDraw M v at_ ρ.2 count).1 = _
                      rw [after]
                      exact drawn
                  · have next : seenAfter M L.prover tell own v
                        (.own (.request service) hearers (Telling.drawAt own at_ ρ.2)
                          [bytesTy, transcriptTy d.unitTy]
                          (.cons (labelValue M d.session d.sessionBytes)
                            (.cons (Transcript.drawn ρ.1 count) .nil))
                          (.seq d.unitTy (some count))) units =
                        (q'.1 ++ [.coin at_.site (counts ++ [count])], true) := by
                      show (match drawOf own (Telling.drawAt own at_ ρ.2) with
                        | some (at_, n) => Seen.afterDraw M v at_ n count
                        | none => v) = _
                      rw [drawOf_drawAt]
                      exact after
                    show Process.Follows _ _ _ _ _ (seenAfter M L.prover tell own v
                      (.own (.request service) hearers (Telling.drawAt own at_ ρ.2)
                        [bytesTy, transcriptTy d.unitTy]
                        (.cons (labelValue M d.session d.sessionBytes)
                          (.cons (Transcript.drawn ρ.1 count) .nil))
                        (.seq d.unitTy (some count))) units)
                      (.done (units, (Transcript.drawn ρ.1 count, ρ.2 + 1)))
                    rw [next]
                    exact ⟨counts ++ [count], by rw [List.length_append, length]; rfl, drawn,
                      .inr ⟨Nat.succ_pos _, rfl⟩⟩
                · obtain ⟨counts, length, made, where_⟩ := kept
                  refine ⟨trivial, fun u _ => ?_⟩
                  have next : seenAfter M L.prover tell own v
                      (.give .message [] (at_.under (.line tell)) τ out.1) u =
                      (q'.1 ++ [.coin at_.site counts], false) := by
                    show (match toldOf tell (at_.under (.line tell)) with
                      | some at_ =>
                          if v.2 = true then (v.1, false)
                          else (v.1 ++ [Seen.coin at_.site []], false)
                      | none => v) = _
                    rw [toldOf_under]
                    rcases where_ with ⟨zero, rfl⟩ | ⟨positive, rfl⟩
                    · have none_ : counts = [] := List.length_eq_zero_iff.mp (length.trans zero)
                      subst none_
                      rfl
                    · rfl
                  rw [next]
                  exact ⟨trivial, fun _ => ⟨rfl, made, placesWith counts⟩⟩
          · show Process.Follows _ _ _ _ _ _
              (if L.prover ∈ hearers then
                (d.asking M L service).coinOnVerifier tell own s law hearers at_ τ
              else .call (.own (.coin law) hearers at_ ins payload τ) fun v => .done (v, s))
            rw [ite_eq_right hears]
            exact ⟨trivial, fun v _ =>
              ⟨trivial, fun clear => related (absorbsFirstNext_clear clear)⟩⟩
  | give kind getters at_ τ x =>
      have unadded : at_.addedByLine = false := Occurrence.addedByLine_ofProgram ok.2
      refine ⟨trivial, fun u _ => ?_⟩
      have state : seenAfter M L.prover tell own q'
          (.give kind getters at_ τ x) u = q' := by
        show (match toldOf tell at_ with
          | some at_ => if q'.2 = true then (q'.1, false) else (q'.1 ++ [.coin at_.site []], false)
          | none => q') = q'
        rw [toldOf_unadded tell unadded]
      rw [state]
      exact ⟨trivial, fun clear => related (absorbsFirstNext_clear clear)⟩
  | hear kind owner at_ τ =>
      exact ⟨trivial, fun v _ => ⟨trivial, fun clear => related (absorbsFirstNext_clear clear)⟩⟩
  | «begin» at_ =>
      exact ⟨trivial, fun v _ => ⟨trivial, fun clear => related (absorbsFirstNext_clear clear)⟩⟩
  | settle at_ =>
      exact ⟨trivial, fun v _ => ⟨trivial, fun clear => related (absorbsFirstNext_clear clear)⟩⟩

/-- The verifier's line of a derived scheme, in the world that asks a service: its asking
line, from the transcript of the statement. -/
theorem verifierLines_asked {d : L.DerivedPart} (some_ : L.derived = some d) (service : Key)
    (ins : HList (RV M L.verifier) L.entry.ins) :
    L.verifierLines M (.asked service) ins =
      [(d.asking M L service).verifierLine L.prover Lines.tellsVerifier Lines.tells
        (d.firstAsked M L (statementValues M L.verifier L.prover L.verifier ins))] := by
  unfold verifierLines
  rw [some_]

/-- **The verifier of a derived scheme under its own lines, in the asked world, asks each draw
with the transcript of the statement and of everything that it has got from the prover**: on
every path of replies of the verifier's meaning under the lines that `Lines.verifies` runs it
under, so whatever the transport's reader gives it of a proof. There is no hypothesis beyond
that the scheme is derived: the meaning of a role asks at occurrences of the program
(`roleMeaning_atProgram`); it asks no heard coin after a message that the record's table
leaves out (`roleMeaning_absorbsFirst`, with the cover's clause `Lines.derived_flagged`); and
a statement whose entries are not written stops the line before the role runs. -/
theorem Derived.verifier_asks {d : L.DerivedPart} (some_ : L.derived = some d) (service : Key)
    (ins : HList (RV M L.verifier) L.entry.ins) :
    Process.Follows (fun _ _ => True)
      (d.asksOf M L (statementValues M L.verifier L.prover L.verifier ins) service Lines.tells)
      (seenAfter M L.prover Lines.tellsVerifier Lines.tells) (fun _ _ => True)
      (fun _ _ => True) ([], false)
      (underRoles (L.verifierLines M (.asked service) ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins)) := by
  rw [L.verifierLines_asked some_]
  show Process.Follows _ _ _ _ _ _ (RoleLine.under _ _)
  unfold RoleLine.under Telling.verifierLine
  dsimp only
  cases began : d.firstAsked M L (statementValues M L.verifier L.prover L.verifier ins) with
  | error why => trivial
  | ok first =>
      refine (Process.Follows.map_iff _ _ _).mpr ?_
      exact d.asking_names service Lines.tellsVerifier Lines.tells _ began _
        (Process.Follows.withEach _ _
          (roleMeaning_absorbsFirst L.admitted.program L.callee []
            (fun _ inside => nomatch inside) (L.derived_flagged some_) ins)
          (roleMeaning_atProgram L.admitted.program L.callee L.verifier []
            (fun _ inside => nomatch inside) ins))

/-- The types of the statement that the verifier reads are the entry's. -/
theorem statement_types (ins : HList (RV M L.verifier) L.entry.ins) :
    (statementValues M L.verifier L.prover L.verifier ins).map (·.1) =
      statementOf L.entry L.prover L.verifier :=
  statementValues_types M (.inr rfl) ins

/-- **The operands of a draw's request name the statement and the view**: where the automaton
allows two requests with the same operands, each at a draw's occurrence, from two statements
and two views, the statements are one and the views after the two draws are one. For
statements of the entry's types whose values cross and views whose messages' values cross,
under the law of the suite's unit layout at the scheme. The two requests may be at two
occurrences, of two services, with two types of reply: what a service is asked with is the
operands. A view has a coin's site and the counts drawn of it, not the units that the service
answered. -/
theorem Derived.asksOf_injective {d : L.DerivedPart} (some_ : L.derived = some d)
    (lawful : L.UnitsLawful M d) {statement statement' : List ((τ : V.Ty) × M.Val τ)}
    (types : statement.map (·.1) = statementOf L.entry L.prover L.verifier)
    (types' : statement'.map (·.1) = statementOf L.entry L.prover L.verifier)
    (crosses : ∀ input, input ∈ statement → Ty.Crosses M.toCarriers input.1 input.2)
    (crosses' : ∀ input, input ∈ statement' → Ty.Crosses M.toCarriers input.1 input.2)
    {service service' own own' asked asked' : Key} {hearers hearers' : List Role}
    {at' at'' at_ at_' : Occurrence} {n n' : Nat} {ins : List V.Ty} {payload : HList M.Val ins}
    {τ' τ'' : V.Ty} {q q' : List (Seen M) × Bool}
    (draw : drawOf own at' = some (at_, n)) (draw' : drawOf own' at'' = some (at_', n'))
    (asks : d.asksOf M L statement service own q
      (.own (.request asked) hearers at' ins payload τ'))
    (asks' : d.asksOf M L statement' service' own' q'
      (.own (.request asked') hearers' at'' ins payload τ''))
    (valid : ∀ seen, seen ∈ (Seen.afterDraw M q at_ n (countOf τ')).1 → seen.Crosses M)
    (valid' : ∀ seen, seen ∈ (Seen.afterDraw M q' at_' n' (countOf τ'')).1 → seen.Crosses M) :
    statement = statement' ∧
      (Seen.afterDraw M q at_ n (countOf τ')).1 =
        (Seen.afterDraw M q' at_' n' (countOf τ'')).1 := by
  obtain ⟨_, _, _, placed, transcript, made, same⟩ := asks at_ n draw
  obtain ⟨_, _, _, placed', transcript', made', same'⟩ := asks' at_' n' draw'
  have pair := same.symm.trans same'
  have operands := eq_of_heq (Sigma.mk.inj pair).2
  injection operands with _ _ _ rest
  injection rest with _ _ one _
  subst one
  exact Derived.transcriptOf_injective some_ lawful types types' crosses crosses'
    (fun seen inside => Derived.Typed.of (placed seen inside) (valid seen inside))
    (fun seen inside => Derived.Typed.of (placed' seen inside) (valid' seen inside)) made made'

/-- The first operand of a request where it is bytes. -/
def firstBytes : ((ins : List V.Ty) × HList M.Val ins) → Option (M.Val bytesTy)
  | ⟨τ :: _, .cons x _⟩ => if same : τ = bytesTy then some (same ▸ x) else none
  | ⟨[], _⟩ => none

/-- **The operands of a draw's request name the session**: where the automata of two records
allow two requests with the same operands, each at a draw's occurrence, the two records start
their transcripts on the same bytes. The bytes of a resolved record's session name its scheme
(`Declaration.resolve_session_names`). -/
theorem Derived.asksOf_session {L' : Lines V} {d : L.DerivedPart} {d' : L'.DerivedPart}
    {statement statement' : List ((τ : V.Ty) × M.Val τ)}
    {service service' own own' asked asked' : Key} {hearers hearers' : List Role}
    {at' at'' at_ at_' : Occurrence} {n n' : Nat} {ins : List V.Ty} {payload : HList M.Val ins}
    {τ' τ'' : V.Ty} {q q' : List (Seen M) × Bool}
    (draw : drawOf own at' = some (at_, n)) (draw' : drawOf own' at'' = some (at_', n'))
    (asks : d.asksOf M L statement service own q
      (.own (.request asked) hearers at' ins payload τ'))
    (asks' : d'.asksOf M L' statement' service' own' q'
      (.own (.request asked') hearers' at'' ins payload τ'')) :
    d.session = d'.session := by
  obtain ⟨_, _, _, _, transcript, _, same⟩ := asks at_ n draw
  obtain ⟨_, _, _, _, transcript', _, same'⟩ := asks' at_' n' draw'
  have heads := congrArg (firstBytes (M := M)) (same.symm.trans same')
  have value : labelValue M d.session d.sessionBytes =
      labelValue M d'.session d'.sessionBytes := by
    simpa [firstBytes] using heads
  have left := labelValue_eq (M := M) d.session d.sessionBytes
  rw [value] at left
  exact left.symm.trans (labelValue_eq (M := M) d'.session d'.sessionBytes)

variable (M L)

/-- **What the verifier has seen along the steps of a path** of its run under its asking line:
the view that the automaton's moves reach. -/
def seenAlong (steps : List (Process.Step (RSig M))) : List (Seen M) × Bool :=
  Process.stateAlong (seenAfter M L.prover Lines.tellsVerifier Lines.tells) ([], false) steps

variable {M L}

/-- **Two runs of the verifier that ask with the same operands have one statement and have
seen the same**: the verifier of a derived scheme under its own lines in the asked world, at
two parts of inputs, on two paths of replies each of which arrives at a request at a draw's
occurrence, with the same operands. Then the two statements are one, and what the verifier
has seen along the two paths, with the two draws, is one: the same messages of the prover in
order, each with its site, type and value, and the same coins with the same counts. Where
the statements' values and the messages' values cross, under the law of the suite's unit
layout at the scheme. `Lines.Derived.verifier_asks` at the two paths
(`Process.Follows.at_path`), then `Lines.Derived.asksOf_injective`. -/
theorem Derived.verifier_question_names {d : L.DerivedPart} (some_ : L.derived = some d)
    (lawful : L.UnitsLawful M d) (service : Key)
    {ins ins' : HList (RV M L.verifier) L.entry.ins}
    (crosses : ∀ input, input ∈ statementValues M L.verifier L.prover L.verifier ins →
      Ty.Crosses M.toCarriers input.1 input.2)
    (crosses' : ∀ input, input ∈ statementValues M L.verifier L.prover L.verifier ins' →
      Ty.Crosses M.toCarriers input.1 input.2)
    {steps steps' : List (Process.Step (RSig M))} {asked asked' : Key}
    {hearers hearers' : List Role} {at' at'' at_ at_' : Occurrence} {n n' : Nat}
    {operands : List V.Ty} {payload : HList M.Val operands} {τ' τ'' : V.Ty}
    (path : Process.Path
      (underRoles (L.verifierLines M (.asked service) ins)
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins))
      steps (.asks (.own (.request asked) hearers at' operands payload τ')))
    (path' : Process.Path
      (underRoles (L.verifierLines M (.asked service) ins')
        (roleMeaning M L.admitted.program L.callee L.verifier [] ins'))
      steps' (.asks (.own (.request asked') hearers' at'' operands payload τ'')))
    (draw : drawOf Lines.tells at' = some (at_, n))
    (draw' : drawOf Lines.tells at'' = some (at_', n'))
    (valid : ∀ seen, seen ∈ (Seen.afterDraw M (seenAlong M L steps) at_ n (countOf τ')).1 →
      seen.Crosses M)
    (valid' : ∀ seen, seen ∈ (Seen.afterDraw M (seenAlong M L steps') at_' n' (countOf τ'')).1 →
      seen.Crosses M) :
    statementValues M L.verifier L.prover L.verifier ins =
        statementValues M L.verifier L.prover L.verifier ins' ∧
      (Seen.afterDraw M (seenAlong M L steps) at_ n (countOf τ')).1 =
        (Seen.afterDraw M (seenAlong M L steps') at_' n' (countOf τ'')).1 :=
  Derived.asksOf_injective some_ lawful (L.statement_types ins) (L.statement_types ins') crosses
    crosses' draw draw'
    (Process.Follows.at_path _ (Derived.verifier_asks some_ service ins) path
      (fun _ _ => trivial))
    (Process.Follows.at_path _ (Derived.verifier_asks some_ service ins') path'
      (fun _ _ => trivial))
    valid valid'

end

end Lines

end Zkc.Core
