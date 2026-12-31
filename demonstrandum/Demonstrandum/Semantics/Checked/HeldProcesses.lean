module

public import Demonstrandum.Semantics.Checked.HandleProcesses
public import Demonstrandum.Semantics.Checked.HeldTypes
public import Demonstrandum.Semantics.Checked.Package

/-!
# A handle of a held kind, through a process

A package that holds a kind makes the handles of the kind for the body under it. What is to hold of
such a handle is said here of the process of the body (`Confined`): the package alone makes it, so
that every handle of a held kind in the process is one that came in a reply of an operation that the
package provides; and it reaches nothing outside, so that no other operation takes one, and none
gives one.

The laws of a handle's origin speak of names that are permitted (`Provenance.Known`). Two predicates
serve here. `beside kinds P` permits every name of the kinds and, of the others, what `P` permits:
under a package that holds `kinds` the code may have the handles that the package made beside those
that are permitted around it. `OpenBeyond kinds P` says that `P` permits every name of the other
kinds: of those the property says nothing, so any package may make them.

`KeepsSlot` and `KeepsPackage` are what the fillers of a body owe, as `SlotSafe` and `PackageSafe`
are for safety: at values that hold permitted names only, for every such predicate, a filler asks
and gives permitted names only. A package that holds kinds owes it with its own handles permitted
under it and nowhere else.

The parameters of an interface are bound to keys. `Honors` says that each key is within the bound
that the header gives its parameter, and the check of an instance gives it (`honors_of_zip`).
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

/-! ## Bindings within their bounds -/

/-- Whether every key that the parameters of an interface are bound to is within its bound. -/
def Honors (bounds : List InterfaceBound) (bindings : List (List OperationKey)) : Prop :=
  ∀ position bound, bounds[position]? = some bound →
    ∀ key ∈ bindings.getD position [], bound.admits key = true

/-- Bindings that the check of an instance admits are within their bounds. -/
theorem honors_of_zip {vocabulary : Vocabulary} (bounds : List InterfaceBound)
    (bindings : List (List OperationKey)) (count : bindings.length = bounds.length)
    (checked : (bounds.zip bindings).all (fun entry =>
      entry.2.all fun key => entry.1.admits key && vocabulary.declaresOperation key) = true) :
    Honors bounds bindings := by
  induction bounds generalizing bindings with
  | nil => intro position bound; simp
  | cons bound bounds rest =>
    cases bindings with
    | nil => simp at count
    | cons row rows =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at checked
      intro position actual found
      cases position with
      | zero =>
        simp at found
        cases found
        exact fun key member =>
          (Bool.and_eq_true _ _ ▸ List.all_eq_true.mp checked.1 key member).1
      | succ position =>
        exact rest rows (by simpa using count) checked.2 position actual found

/-! ## Names permitted -/

/-- The names of the handles of some kinds, and beside them the names that `P` permits. -/
def beside (kinds : List Key) (P : OracleLabel → Nat → Prop) : OracleLabel → Nat → Prop :=
  fun label name => label.kind ∈ kinds ∨ P label name

/-- Whether every name of a handle of a kind that is none of some kinds is permitted. -/
def OpenBeyond (kinds : List Key) (P : OracleLabel → Nat → Prop) : Prop :=
  ∀ label name, label.kind ∉ kinds → P label name

/-- The names of the handles of every kind but some, and of those the ones that `made` says. -/
def onlyMade (kinds : List Key) (made : OracleLabel → Nat → Prop) : OracleLabel → Nat → Prop :=
  fun label name => label.kind ∈ kinds → made label name

variable {kinds : List Key} {P : OracleLabel → Nat → Prop}

theorem OpenBeyond.beside (free : OpenBeyond kinds P) (more : List Key) :
    OpenBeyond kinds (beside more P) :=
  fun label name other => Or.inr (free label name other)

/-- What is permitted beside some kinds, and holds no handle of them, is permitted. -/
theorem Known.of_beside {c : Carriers} {value : Val c} (held : Known (beside kinds P) value)
    (apart : Known (outside kinds) value) : Known P value :=
  Known.combine (fun _ _ either not => either.resolve_left not) value held apart

theorem Knows.of_beside {c : Carriers} {values : List (Val c)}
    (held : Knows (beside kinds P) values) (apart : Knows (outside kinds) values) :
    Knows P values :=
  Knows.combine (fun _ _ either not => either.resolve_left not) values held apart

theorem Knows.of_beside_nil {c : Carriers} {values : List (Val c)}
    (held : Knows (beside [] P) values) : Knows P values :=
  held.wider fun _ _ either => either.resolve_left (List.not_mem_nil)

/-! ## The property -/

/-- What confinement asks at a node, of what it asks after each reply: an operation that the package
provides is asked with handles of the kinds that it made, and what follows is confined at every
reply with such handles; another operation is asked with no handle of the kinds, and every reply has
none and what follows is confined; an exit is free. -/
def Confined.contract (kinds : List Key) (provides : List OperationKey)
    (made : OracleLabel → Nat → Prop) : PFunctor.OpSpec (signature I).toPFunctor Prop :=
  fun node after => match node with
    | .inl operation =>
      (operation.declaration.key ∈ provides →
        Knows (onlyMade kinds made) (encodeAll I.carrier _ operation.arguments) ∧
        ∀ reply, Known (onlyMade kinds made) (encode I.carrier operation.reply reply) →
          after reply) ∧
      (operation.declaration.key ∉ provides →
        Knows (outside kinds) (encodeAll I.carrier _ operation.arguments) ∧
        ∀ reply, Known (outside kinds) (encode I.carrier operation.reply reply) ∧ after reply)
    | .inr _ => True

/-- **The handles of `kinds` in a process are confined**, where `provides` are the operations of the
package that holds the kinds and `made` says which of their handles it made: an operation that the
package provides is asked with handles of the kinds that it made, and what it replies with is the
package's; an operation that it does not provide is asked with no handle of the kinds and replies
with none; and the value given is as `good` says. -/
def Confined (kinds : List Key) (provides : List OperationKey) (made : OracleLabel → Nat → Prop)
    {α : Type} (good : α → Prop) (process : Process I α) : Prop :=
  PFunctor.FreeM.wpFold (Confined.contract kinds provides made) process good

/-- What confinement asks at a node holds where it asks less after each reply. -/
theorem Confined.contract_monotone {kinds : List Key} {provides : List OperationKey}
    {made : OracleLabel → Nat → Prop} :
    (Confined.contract (I := I) kinds provides made).Monotone :=
  fun node _ _ less => match node with
    | .inl _ => fun held =>
      ⟨fun inside => ⟨(held.1 inside).1, fun reply known =>
          less reply ((held.1 inside).2 reply known)⟩,
        fun past => ⟨(held.2 past).1, fun reply =>
          ⟨((held.2 past).2 reply).1, less reply ((held.2 past).2 reply).2⟩⟩⟩
    | .inr _ => id

theorem Confined.mono {kinds : List Key} {provides : List OperationKey}
    {made : OracleLabel → Nat → Prop} {α : Type} {good better : α → Prop} {process : Process I α}
    (confined : Confined kinds provides made good process)
    (weaker : ∀ value, good value → better value) :
    Confined kinds provides made better process :=
  PFunctor.FreeM.wpFold_mono Confined.contract_monotone process weaker confined

/-! ## What the fillers of a body owe -/

/-- What fills a slot asks and gives permitted names only, for every predicate that permits the
names of the kinds beyond `kinds`, at values that read at the slot's parameters and hold permitted
names only. -/
def KeepsSlot (I : Interpretation vocabulary) (kinds : List Key)
    (families : List (List Nat → GroundTy)) (signature : Signature) (callee : Meaning I) : Prop :=
  ∀ P, OpenBeyond kinds P → ∀ sizes values, sizes.length = signature.naturals →
    ReadsAll I (groundAll sizes families [] signature.parameters) values → Knows P values →
    Complies P (Known P) (callee sizes values)

/-- What fills a package keeps to permitted names, as `KeepsSlot` says of a slot: it provides the
query of each kind that it holds, and its handler, asked an operation that it provides with names
that are permitted beside those of the kinds that it holds, asks permitted names only and gives a
reply of names that are permitted beside those; its state and its table hold permitted names only.
-/
def KeepsPackage (I : Interpretation vocabulary) (kinds : List Key)
    (families : List (List Nat → GroundTy)) (signature : PackageSignature)
    (install : PackageMeaning I) : Prop :=
  (∀ kind ∈ signature.holds, .ofKind kind .query ∈ signature.provides) ∧
  ∀ P, OpenBeyond kinds P → ∀ sizes values, sizes.length = signature.naturals →
    ReadsAll I (groundAll sizes families [] signature.parameters) values → Knows P values →
    ∀ handler, install sizes values = .ok handler → ∃ goodTable : HeldTable I → Prop, goodTable [] ∧
      ∀ operation : Operation I, operation.declaration.key ∈ signature.provides →
        Knows (beside signature.holds P) (encodeAll I.carrier _ operation.arguments) →
        ∀ state : PackageState I,
          Reads I (signature.state.eval sizes families []) state.1 ∧ Known P state.1 ∧
            goodTable state.2 →
          Complies P (fun result =>
              Known (beside signature.holds P) (encode I.carrier operation.reply result.1) ∧
              Reads I (signature.state.eval sizes families []) result.2.1 ∧
              Known P result.2.1 ∧ goodTable result.2.2)
            ((handler operation).run state)

/-- What an environment owes a place for the handles of `kinds`: the place provides none of them,
the bindings of its interfaces are within their bounds, and what fills its slots and packages keeps
to permitted names. Of a package that serves one of the kinds and does not hold it nothing is said:
no body under a package that holds the kind runs another under it. -/
structure Keeping (I : Interpretation vocabulary) (kinds : List Key) (place : Place)
    (bindings : List (List OperationKey)) (environment : Environment I) : Prop where
  provides : ∀ kind, place.provides = some kind → kind ∉ kinds
  honors : Honors place.interfaces bindings
  slots : List.Forall₂ (KeepsSlot I kinds environment.families) place.slots environment.slots
  packages : List.Forall₂ (fun signature install => signature.servesApart kinds = true →
    KeepsPackage I kinds environment.families signature install) place.packages
      environment.packages

/-! ## Processes -/

variable {α : Type} {post good : α → Prop} {process : Process I α}

/-- A process that keeps to permitted names and is safe gives a value of which both hold. -/
theorem Complies.with_safe {allowed : Operation I → Prop} (complies : Complies P post process)
    (safe : Safe I allowed good process) :
    Complies P (fun value => good value ∧ post value) process := by
  induction process using OracleComp.inductionOn with
  | pure value => exact ⟨safe, complies⟩
  | query_bind node rest after =>
    cases node with
    | inl operation =>
      exact ⟨complies.1, fun reply known => after reply (complies.2 reply known) (safe.2 reply)⟩
    | inr => trivial

/-- An operation that a body under a package that holds `holds` may perform and the package does not
provide is asked with names that are permitted around the package, where it is asked with names that
are permitted beside those of the kinds held. -/
theorem arguments_past {part : Vocabulary} {holds : List Key}
    (inside : vocabulary.holds part = true) {operation : Operation I}
    (passes : holds = [] ∨ part.passes holds operation.declaration.key = true)
    (known : Knows (beside holds P) (encodeAll I.carrier _ operation.arguments)) :
    Knows P (encodeAll I.carrier _ operation.arguments) := by
  rcases passes with rfl | passes
  · exact known.of_beside_nil
  · exact known.of_beside (Operation.arguments_apart operation inside passes)

/-- **A body under a package that keeps to permitted names**: where the body keeps to the names
permitted beside those of the kinds held, the run asks permitted names only past the package, and
its state holds permitted names only. -/
theorem Complies.underHolder {holds : List Key} {provides allowed : List OperationKey}
    {part : Vocabulary} (inside : vocabulary.holds part = true) {handler : PackageHandler I}
    {goodState : PackageState I → Prop}
    (answers : ∀ operation : Operation I, operation.declaration.key ∈ provides →
      Knows (beside holds P) (encodeAll I.carrier _ operation.arguments) →
      ∀ state, goodState state → Complies P (fun result =>
        Known (beside holds P) (encode I.carrier operation.reply result.1) ∧ goodState result.2)
        ((handler operation).run state))
    (passed : ∀ operation : Operation I, operation.declaration.key ∉ provides → ∀ state,
      (handler operation).run state = (·, state) <$> perform operation)
    (past : ∀ key ∈ allowed, key ∉ provides → holds = [] ∨ part.passes holds key = true)
    (complies : Complies (beside holds P) post process)
    (safe : Safe I (keyed I allowed) good process)
    (state : PackageState I) (start : goodState state) :
    Complies P (fun result => post result.1 ∧ goodState result.2)
      ((simulateQ (underPackage I handler) process).run state) := by
  induction process using OracleComp.inductionOn generalizing state with
  | pure value => exact Complies.done ⟨complies, start⟩
  | query_bind node rest after =>
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    cases node with
    | inl operation =>
      obtain ⟨arguments, replies⟩ := complies
      obtain ⟨isAllowed, rest⟩ := safe
      by_cases provided : operation.declaration.key ∈ provides
      · exact (answers operation provided arguments state start).bind fun result kept =>
          after result.1 (replies result.1 kept.1) (rest result.1) result.2 kept.2
      · change Complies P _ ((handler operation).run state >>= _)
        rw [passed operation provided state]
        refine ((Complies.request (arguments_past inside (past _ isAllowed provided)
          arguments)).map (g := fun reply => (reply, state)) (goal := fun result =>
            Known (beside holds P) (encode I.carrier operation.reply result.1) ∧ result.2 = state)
          fun _ known => ⟨Known.wider known fun _ _ => Or.inr, rfl⟩).bind fun result kept => ?_
        exact after result.1 (replies result.1 kept.1) (rest result.1) result.2 (kept.2 ▸ start)
    | inr which =>
      change Complies P _ ((liftM (liftM ((signature I).query (.inr which)) :
        Process I (control.Range which)) : StateT (PackageState I) (Process I) _).run state >>= _)
      rw [StateT.run_monadLift, bind_assoc]
      exact trivial

/-- A process that keeps to names of which the package made those of the kinds that it holds, and
performs beside the package's operations only those that pass it, has the handles of the kinds
confined. -/
theorem confined_of_complies {provides allowed : List OperationKey} {part : Vocabulary}
    {made : OracleLabel → Nat → Prop} (inside : vocabulary.holds part = true)
    (past : ∀ key ∈ allowed, key ∉ provides → kinds = [] ∨ part.passes kinds key = true)
    (complies : Complies (onlyMade kinds made) post process)
    (safe : Safe I (keyed I allowed) good process) :
    Confined kinds provides made (fun value => good value ∧ post value) process := by
  induction process using OracleComp.inductionOn with
  | pure value => exact ⟨safe, complies⟩
  | query_bind node rest after =>
    cases node with
    | inr => trivial
    | inl operation =>
      obtain ⟨arguments, replies⟩ := complies
      obtain ⟨isAllowed, rest⟩ := safe
      refine ⟨fun _ => ⟨arguments, fun reply known => after reply (replies reply known)
        (rest reply)⟩, fun provided => ?_⟩
      rcases past _ isAllowed provided with rfl | passes
      · have all : ∀ label name, outside [] label name := fun _ _ => List.not_mem_nil
        exact ⟨knows_all all _, fun reply => ⟨known_all all _, after reply
          (replies reply (known_all (fun _ _ => nofun) _)) (rest reply)⟩⟩
      · refine ⟨Operation.arguments_apart operation inside passes, fun reply => ?_⟩
        have none := Operation.reply_apart operation (kinds := kinds) (by
          simp only [Vocabulary.passes, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
            at passes
          exact passes.1) reply
        exact ⟨none, after reply (replies reply (none.wider fun _ _ not member =>
          absurd member not)) (rest reply)⟩

/-! ## The operations of a body under a package -/

/-- An operation that the body under a package may perform is one that the package provides, or one
that passes the package where it holds a kind: an operation that a parameter of an interface is
bound to is a query, and the query of a held kind is the package's. -/
theorem passes_of_under {place : Place} {signature : PackageSignature} {allowed : Interface}
    {bindings : List (List OperationKey)} (honors : Honors place.interfaces bindings)
    (queried : ∀ kind ∈ signature.holds, .ofKind kind .query ∈ signature.provides)
    {key : OperationKey} (member : key ∈ ((place.under signature allowed).at bindings).keys)
    (past : key ∉ signature.provides) :
    signature.holds = [] ∨ place.vocabulary.passes signature.holds key = true := by
  unfold Place.under at member
  split at member
  · rename_i none
    exact Or.inl (List.isEmpty_iff.mp none)
  · right
    simp only [Interface.at, List.mem_eraseDups, List.mem_append, List.mem_flatten,
      List.mem_map, List.mem_filter] at member
    rcases member with (inKeys | provided) | ⟨_, ⟨use, ⟨-, only⟩, rfl⟩, here⟩
    · exact inKeys.2
    · exact absurd provided past
    · cases use with
      | hear => cases only
      | direct index =>
        obtain ⟨kind, rfl⟩ : ∃ kind, key = .ofKind kind .query := by
          have admitted := honors index .queries (beq_iff_eq.mp only) key here
          cases key with
          | declared => cases admitted
          | ofKind kind action => cases action <;> first | exact ⟨kind, rfl⟩ | cases admitted
        have other : kind ∉ signature.holds := fun inside => past (queried kind inside)
        simp [Vocabulary.passes, OperationKey.kind?, Vocabulary.takesNone, other]

end

end Demonstrandum.Provenance
