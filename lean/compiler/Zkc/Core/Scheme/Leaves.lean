module

public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Format.Compose
public import Zkc.Core.Scheme.FunctionStops

@[expose] public section

/-!
The leaves of a scheme's layout, as members of the program.

A layout's module gives a writer and a reader at each leaf type: an index type `fin bound`,
which is the natural below that bound, and a nominal type. A writer has the signature
`[τ] → [[Unit]]`. A reader has the signature of the source's member: it takes the units and
gives `Option<(τ, nat)>`, the value and the number of units that it took, or nothing. Both are
functions that cannot stop.

`Ty.leafTypes` (`Format/Compose.lean`) lists the leaf types that the composition of a type
reads. `LeafRef.format` is a leaf at a model, a format whose refusals name no place
(`LayoutRefusal`): the member's result, a stop of the member as the refusal `stopped`, and
nothing read, or a count beyond the units, as the refusal `unread`. The format of a type under
a layout is then one format, whoever writes or reads it and wherever; the transport turns a
refusal into a stop at the place where it stands.

A leaf's writer is a reference to a function that cannot stop and has no requirement, so a
leaf of a table of an admitted program writes every valid value, with valid units
(`LeafRef.format_writes`, `LeafTable.leaves_write`), whatever its reader does.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- The alternatives of what a leaf's reader gives: the value with the number of units that it
took, or nothing. The source's `Option<(τ, nat)>`, whose first alternative is `Some`. -/
def readAlternatives (τ : V.Ty) : Tys V.TypeKey :=
  .cons (.tuple (.cons τ (.cons .nat .nil))) (.cons (.tuple .nil) .nil)

/-- **A leaf of a layout at a type**, as members of the program: its writer, and its reader,
which gives a variant of the alternatives `readAlternatives τ` under the key of the program's
own declaration of that variant. -/
structure LeafRef (V : Vocabulary) (fns : List (FnHeader V)) (unitTy τ : V.Ty) where
  write : TypedFnRef V fns [τ] [.seq unitTy none]
  option : Key
  read : TypedFnRef V fns [.seq unitTy none] [.variant option (readAlternatives τ)]

/-- The leaves of a layout that a scheme reads, by their type. -/
abbrev LeafTable (V : Vocabulary) (fns : List (FnHeader V)) (unitTy : V.Ty) :=
  List ((τ : V.Ty) × LeafRef V fns unitTy τ)

/-- The leaf at a type. -/
def LeafTable.find {fns : List (FnHeader V)} {unitTy : V.Ty} (τ : V.Ty) :
    LeafTable V fns unitTy → Option (LeafRef V fns unitTy τ)
  | [] => none
  | ⟨σ, leaf⟩ :: rest => if same : σ = τ then some (same ▸ leaf) else LeafTable.find τ rest

/-- What the table finds at a type is an entry of it. -/
theorem LeafTable.mem_of_find {fns : List (FnHeader V)} {unitTy : V.Ty} {τ : V.Ty}
    {leaf : LeafRef V fns unitTy τ} :
    ∀ (table : LeafTable V fns unitTy), table.find τ = some leaf →
      (⟨τ, leaf⟩ : (τ : V.Ty) × LeafRef V fns unitTy τ) ∈ table
  | [], found => nomatch found
  | ⟨σ, other⟩ :: rest, found => by
      unfold LeafTable.find at found
      by_cases same : σ = τ
      · rw [dite_eq_left same] at found
        subst same
        cases found
        exact List.mem_cons_self
      · rw [dite_eq_right same] at found
        exact List.mem_cons_of_mem _ (LeafTable.mem_of_find rest found)

/-- **A refusal of the format of a type under a scheme's layout**: a value that does not cross
(a natural or a length that is not below its bound), units that are not a value, or the stop
of a leaf's function. It names no place; the transport gives it one. -/
inductive LayoutRefusal where
  | unfit
  | unread
  | stopped (why : Stop)

/-- A refusal as a stop: the two stops that the transport gives, or the leaf's own. -/
def LayoutRefusal.stop (unfit unread : Stop) : LayoutRefusal → Stop
  | .unfit => unfit
  | .unread => unread
  | .stopped why => why

/-- A refusal that is no abort: a leaf's stop that is none, or either of the other two. -/
def LayoutRefusal.Calm : LayoutRefusal → Prop
  | .stopped why => why.isAbort = false
  | _ => True

/-- A refusal that is no abort is a stop that is none, where the two given stops are none. -/
theorem LayoutRefusal.Calm.stop {unfit unread : Stop} {refusal : LayoutRefusal}
    (calm : refusal.Calm) (calmUnfit : unfit.isAbort = false)
    (calmUnread : unread.isAbort = false) : (refusal.stop unfit unread).isAbort = false := by
  cases refusal with
  | unfit => exact calmUnfit
  | unread => exact calmUnread
  | stopped why => exact calm

variable (M : Model V) {fns : List (FnHeader V)} {unitTy : V.Ty}

/-- **A leaf at a model**: the writer's units; the reader's value and the units after the ones
that it took, or `unread` where it gives nothing or a count beyond the units. A stop of either
function is the refusal `stopped`. -/
def LeafRef.format (fnTable : FnTable M fns) {τ : V.Ty} (leaf : LeafRef V fns unitTy τ) :
    Format LayoutRefusal (M.Val unitTy) (M.Val τ) where
  write x :=
    match Local.result (leaf.write.eval M fnTable (.cons x .nil)) with
    | .ok (.cons units .nil) => .ok units
    | .error why => .error (.stopped why)
  read units :=
    match Local.result (leaf.read.eval M fnTable (.cons (units : List (M.Val unitTy)) .nil)) with
    | .ok (.cons (.inl (x, (count, ()))) .nil) =>
        if count ≤ units.length then .ok (x, units.drop count) else .error .unread
    | .ok (.cons (.inr _) .nil) => .error .unread
    | .error why => .error (.stopped why)

/-- A format that refuses everything: the leaf at a type that the table has no entry for. -/
def Format.refusing {E U A : Type} (why : E) : Format E U A where
  write _ := .error why
  read _ := .error why

/-- **The leaves of a table, at a model**: the natural below a bound is the leaf at `fin bound`
and a nominal type's is the leaf at it; a type with no entry refuses, as a stop `undefined`. -/
def LeafTable.leaves (fnTable : FnTable M fns) (table : LeafTable V fns unitTy) :
    Format.Leaves LayoutRefusal (M.Val unitTy) M.toCarriers where
  natural bound :=
    match table.find (.fin bound) with
    | some leaf => leaf.format M fnTable
    | none => Format.refusing (.stopped .undefined)
  nominal key :=
    match table.find (.nominal key) with
    | some leaf => leaf.format M fnTable
    | none => Format.refusing (.stopped .undefined)

/-- **A leaf's law, on its two members**: for a valid value the writer gives units, and the
reader on those units followed by any others gives the value and the number of those units. -/
def LeafRef.ReadsBack (fnTable : FnTable M fns) {τ : V.Ty} (leaf : LeafRef V fns unitTy τ) :
    Prop :=
  ∀ x : M.Val τ, M.Valid τ x → ∃ units : List (M.Val unitTy),
    Local.result (leaf.write.eval M fnTable (.cons x .nil)) = .ok (.cons units .nil) ∧
      ∀ rest : List (M.Val unitTy),
        Local.result (leaf.read.eval M fnTable
            (.cons (units ++ rest : List (M.Val unitTy)) .nil)) =
          .ok (.cons (.inl (x, ((units.length : Nat), ()))) .nil)

variable {M}

/-- A leaf whose members have the law reads back, as a format, every valid value. -/
theorem LeafRef.format_readsBack {fnTable : FnTable M fns} {τ : V.Ty}
    {leaf : LeafRef V fns unitTy τ} (law : leaf.ReadsBack M fnTable) :
    (leaf.format M fnTable).ReadsBack (M.Valid τ) := by
  intro x valid
  obtain ⟨units, wrote, reads⟩ := law x valid
  refine ⟨units, ?_, fun rest => ?_⟩
  · simp only [LeafRef.format, wrote]
  · simp only [LeafRef.format, reads rest]
    change (if units.length ≤ (units ++ rest).length then
        Except.ok (x, (units ++ rest).drop units.length)
      else Except.error LayoutRefusal.unread) = Except.ok (x, rest)
    rw [ite_eq_left (by rw [List.length_append]; exact Nat.le_add_right _ _), List.drop_left]

/-- **The leaves of a table read back**, at the types of a list that the table has a leaf for,
where the table's leaf at each type of the list has the law. -/
theorem LeafTable.leaves_readBack {fnTable : FnTable M fns} {table : LeafTable V fns unitTy}
    {types : List V.Ty}
    (law : ∀ (τ : V.Ty), τ ∈ types → ∀ (leaf : LeafRef V fns unitTy τ),
      table.find τ = some leaf → leaf.ReadsBack M fnTable)
    (covered : ∀ τ, τ ∈ types → (table.find τ).isSome = true) :
    (table.leaves M fnTable).ReadBack types := by
  constructor
  · intro bound at_
    have here := covered _ at_
    simp only [LeafTable.leaves]
    cases found : table.find (.fin bound) with
    | none => rw [found] at here; cases here
    | some leaf => exact LeafRef.format_readsBack (law _ at_ leaf found)
  · intro key at_
    have here := covered _ at_
    simp only [LeafTable.leaves]
    cases found : table.find (.nominal key) with
    | none => rw [found] at here; cases here
    | some leaf => exact LeafRef.format_readsBack (law _ at_ leaf found)

/-- A leaf of an admitted program writes every valid value, with valid units. -/
theorem LeafRef.format_writes (a : Admitted V) {τ : V.Ty}
    (leaf : LeafRef V a.program.headers.fns unitTy τ) :
    (leaf.format M (Defs.fnTable M a.program.defs)).Writes (M.Valid unitTy) (M.Valid τ) := by
  intro x valid
  obtain ⟨results, ran, ok⟩ := TypedFnRef.eval_valid (M := M) a leaf.write (.cons x .nil)
    ⟨valid, trivial⟩
  cases results with
  | cons units rest =>
      cases rest
      refine ⟨units, ?_, fun u inside => ok.1.1 u inside⟩
      simp only [LeafRef.format, ran]

/-- The leaves of a table of an admitted program write, at the types that the table has. -/
theorem LeafTable.leaves_write (a : Admitted V)
    (table : LeafTable V a.program.headers.fns unitTy) {types : List V.Ty}
    (covered : ∀ τ, τ ∈ types → (table.find τ).isSome = true) :
    (table.leaves M (Defs.fnTable M a.program.defs)).Write (M.Valid unitTy) types := by
  constructor
  · intro bound at_
    have here := covered _ at_
    simp only [LeafTable.leaves]
    cases found : table.find (.fin bound) with
    | none => rw [found] at here; cases here
    | some leaf => exact LeafRef.format_writes a leaf
  · intro key at_
    have here := covered _ at_
    simp only [LeafTable.leaves]
    cases found : table.find (.nominal key) with
    | none => rw [found] at here; cases here
    | some leaf => exact LeafRef.format_writes a leaf

end

end Zkc.Core
