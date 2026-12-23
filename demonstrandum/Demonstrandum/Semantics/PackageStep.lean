module

public import Demonstrandum.Semantics.Spec.Eval
public import Demonstrandum.Semantics.Kind
import Demonstrandum.Semantics.Signature

/-!
# One operation under a package

The handler of an installed package answers an operation by one step from its state and its table,
which is one function of the package's bodies, whatever the package holds (`packageTableStep`,
`evalPackage_tableStep`). This module says what that step is, in the readings that the laws of a
package use.

**The four cases.** What the step does at an operation is one of these, and at every operation one
of them applies:

- the package has no body for the operation: the operation is performed, and the state and the
  table stay (`packageTableStep_absent`);
- the package has a body for a query of a kind that it holds: at a name where the table has a value
  under the operation's label the body is run at the state, that value and the index, and the table
  stays; at any other name the run ends with a rejection and no body is run
  (`packageTableStep_query`);
- the package has a body for a `receive` or a `send` of a kind that it holds: the body is run at
  the state and the arguments, what it gives beside the next state goes to the end of the table
  under the operation's label, and the reply is the handle that names that place
  (`packageTableStep_maker`);
- the operation is a declared one, or of a kind that the package does not hold: the step is of the
  state alone and the table stays (`packageTableStep_unheld`).

The run of a body is written in the cases of a held kind as the interpreter's meaning of that body
(`evalBody`), and in the last case by the step of the state alone (`packageStep_body`), at
the package's naturals and then the operation's, the package's families and then the operation's
types, and the package's values and then the ones named above, the latest first. So a law of a body
is used in the same form at every case. `HeldTable.at?_eq_some` says what a table has at a name, and
`HeldTable.at?_map` says it of a table that is written item by item.

**The step of the state alone** is named (`packageStep`): it is the step of an operation whose kind
the package does not hold. A package that holds nothing takes this step at every operation, from
every table (`packageTableStep_none`, `evalPackage_none`).

**The three forms.** At any operation of any package, the step is one of three: the operation
performed with nothing changed, a rejection, or the run of the operation's body once, whose value is
read as a reply and what the package keeps next, or as an end that is no stop
(`packageTableStep_cases`). A law of a process that does not speak of the state follows from its
three forms there, with no word of the table.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} (I : Interpretation v)

/-- The step of a package of code at an operation, from a state, where the package holds no value
of the operation's kind: the operation performed and the state kept where the package has no body
for it; otherwise the body run at the package's values, the state and the arguments, giving the
next state and a reply that reads at the operation's reply type, and a fault where the body gives
anything else. -/
def packageStep (environment : Environment I) (package : Package) (naturals : List Nat)
    (values : List (Val I.carrier)) (operation : Operation I) (state : Val I.carrier) :
    Process I (El I.carrier operation.reply × Val I.carrier) :=
  stateStep I (package.body? operation.declaration.key)
    (operationBody I environment naturals values operation) operation state

end

public section

variable {v : Vocabulary} {I : Interpretation v}

/-- At an operation that the package has no body for, the step is the operation performed. -/
theorem packageStep_absent {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)} {operation : Operation I}
    (absent : package.body? operation.declaration.key = none) (state : Val I.carrier) :
    packageStep I environment package naturals values operation state =
      (·, state) <$> perform operation := by
  simp only [packageStep, stateStep, absent]

/-- At an operation that the package has a body for, the step is the body's run. -/
theorem packageStep_body {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)} {operation : Operation I} {body : Body}
    (found : package.body? operation.declaration.key = some body) (state : Val I.carrier) :
    packageStep I environment package naturals values operation state =
      evalBody I { environment with
          families := environment.families ++ operation.statics.families }
        (naturals ++ operation.naturals) body []
        (values ++ state :: encodeAll I.carrier _ operation.arguments).reverse >>= fun
        | .tuple [next, reply] =>
          (·, next) <$> orEnd (inScope (decode I.carrier operation.reply reply))
        | _ => exit .fault := by
  simp only [packageStep, stateStep, found, operationBody]
  rfl

/-! ## An installed package -/

/-- Where a package is installed, the interpretation's vocabulary holds the package's, and the
naturals and the values are as many as it declares. -/
theorem evalPackage_counted {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler) :
    v.holds package.vocabulary = true ∧ naturals.length = package.naturals ∧
      values.length = package.parameters.length := by
  unfold evalPackage at installed
  split at installed
  · rename_i held
    simp only [Bool.and_eq_true, beq_iff_eq] at held
    exact ⟨held.1.1, held.1.2, held.2⟩
  · cases installed

/-- **The handler of an installed package is the step of the package from the state and the
table**, at every operation and whatever the package holds. -/
theorem evalPackage_tableStep {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler)
    (operation : Operation I) (state : PackageState I) :
    (handler operation).run state =
      packageTableStep I environment package naturals values operation state := by
  unfold evalPackage at installed
  split at installed
  · cases installed
    rfl
  · cases installed

/-- A package is installed where the interpretation's vocabulary holds its vocabulary and the
naturals and the values are as many as it declares. -/
theorem evalPackage_installed (environment : Environment I) {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    (held : v.holds package.vocabulary = true) (counted : naturals.length = package.naturals)
    (valued : values.length = package.parameters.length) :
    ∃ handler, evalPackage I environment package naturals values = .ok handler := by
  unfold evalPackage
  simp only [held, counted, valued, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  exact ⟨_, rfl⟩

/-- The interpretation's vocabulary holds the vocabulary of a package that is installed. -/
theorem evalPackage_holds {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler) :
    v.holds package.vocabulary = true :=
  (evalPackage_counted installed).1

/-- The step reads a body by its run alone: with each body changed and run as the first one was,
the step is the same. -/
theorem tableStep_map {holds : Key → Bool} {body? : Option Body} (change : Body → Body)
    {run changed : Body → List (Val I.carrier) → Process I (Val I.carrier)}
    (same : ∀ body, body? = some body → changed (change body) = run body)
    (operation : Operation I) (state : PackageState I) :
    tableStep I holds (body?.map change) changed operation state =
      tableStep I holds body? run operation state := by
  cases body? with
  | none => rfl
  | some body =>
    simp only [Option.map_some, tableStep, stateStep, heldStep, same body rfl]

/-! ## The four cases of the step -/

section Cases

variable {environment : Environment I} {package : Package} {naturals : List Nat}
  {values : List (Val I.carrier)} {operation : Operation I}

/-- At an operation that the package has no body for, the step is the operation performed, with
the state and the table as they were, whatever the package holds. -/
theorem packageTableStep_absent (absent : package.body? operation.declaration.key = none)
    (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      (·, state) <$> perform operation := by
  simp only [packageTableStep, tableStep, absent, stateStep, Functor.map_map]

/-- At a declared operation and at an operation of a kind that the package does not hold, the step
is the step of the state alone, and the table stays as it was. -/
theorem packageTableStep_unheld
    (unheld : ∀ kind, operation.declaration.key.kind? = some kind → package.held? kind = none)
    (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      (fun result => (result.1, (result.2, state.2))) <$>
        packageStep I environment package naturals values operation state.1 := by
  unfold packageTableStep tableStep
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rename_i kind action key
      simp only [unheld kind (by rw [key]; rfl), Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      rfl

/-- The step of a package that holds nothing is the step of the state alone, at every operation. -/
theorem packageTableStep_none (none : package.holds = []) (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      (fun result => (result.1, (result.2, state.2))) <$>
        packageStep I environment package naturals values operation state.1 :=
  packageTableStep_unheld (fun kind _ => Package.held?_none none kind) state

/-- At an operation of a kind that the package holds, with a body, the step is the one that reads
or extends the table. -/
private theorem packageTableStep_held {kind : Key} {action : KindOperation} {type : Ty}
    {body : Body} (key : operation.declaration.key = .ofKind kind action)
    (held : package.held? kind = some type)
    (found : package.body? operation.declaration.key = some body) (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      heldStep I (operationBody I environment naturals values operation body) kind action operation
        state := by
  rw [packageTableStep, found]
  simp only [tableStep, key, held, Option.isSome_some, ↓reduceIte]

/-- At a query of a kind that the package holds, with a body, the step reads the table at the name
of the handle asked, under the operation's label. Where the table has no value there, past its end
or under another label, the run ends with a rejection. Where it has one, the body is run at the
state, that value and the index, and gives the next state and a reply that reads at the operation's
reply type; anything else is a fault. The table stays as it was. The arguments of a query have the
form asked for here (`Operation.query_shape`). -/
theorem packageTableStep_query {kind : Key} {type : Ty} {body : Body}
    (key : operation.declaration.key = .ofKind kind .query)
    (held : package.held? kind = some type)
    (found : package.body? operation.declaration.key = some body)
    {asked : Key} {sizes : List Nat} {types : List GroundTy} {name : Nat} {index : Val I.carrier}
    (arguments : encodeAll I.carrier _ operation.arguments =
      [.handle asked sizes types name, index])
    (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      match state.2.at? (operation.label kind) name with
      | none => exit .reject
      | some value =>
        evalBody I { environment with
            families := environment.families ++ operation.statics.families }
          (naturals ++ operation.naturals) body []
          (values ++ [state.1, value, index]).reverse >>= fun
          | .tuple [next, reply] =>
            (·, (next, state.2)) <$> orEnd (inScope (decode I.carrier operation.reply reply))
          | _ => exit .fault := by
  rw [packageTableStep_held key held found]
  simp only [heldStep, arguments]
  rfl

/-- At a `receive` or a `send` of a kind that the package holds, with a body, the body is run at the
state and the operation's arguments, and gives the next state and the value held of the new
handle; anything else is a fault. The value goes to the end of the table under the operation's
label, and the reply is the handle of that label whose name is its place there
(`Operation.made`). -/
theorem packageTableStep_maker {kind : Key} {action : KindOperation} {type : Ty} {body : Body}
    (key : operation.declaration.key = .ofKind kind action) (maker : action ≠ .query)
    (held : package.held? kind = some type)
    (found : package.body? operation.declaration.key = some body) (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      evalBody I { environment with
          families := environment.families ++ operation.statics.families }
        (naturals ++ operation.naturals) body []
        (values ++ state.1 :: encodeAll I.carrier _ operation.arguments).reverse >>= fun
        | .tuple [next, value] =>
          pure (operation.made key maker state.2.length,
            (next, state.2 ++ [(operation.label kind, value)]))
        | _ => exit .fault := by
  have reads := operation.decode_made key maker state.2.length
  rw [packageTableStep_held key held found]
  cases action with
  | query => exact absurd rfl maker
  | receive => simp only [heldStep, reads, inScope, orEnd, map_pure]; rfl
  | send => simp only [heldStep, reads, inScope, orEnd, map_pure]; rfl

end Cases

/-- **An installed package that holds nothing answers every operation by the step of the state
alone**, from every state and every table, and the table stays as it was. -/
theorem evalPackage_none {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler)
    (none : package.holds = []) (operation : Operation I) (state : PackageState I) :
    (handler operation).run state =
      (fun result => (result.1, (result.2, state.2))) <$>
        packageStep I environment package naturals values operation state.1 :=
  (evalPackage_tableStep installed operation state).trans (packageTableStep_none none state)

/-! ## The three forms of a step -/

private theorem map_orEnd {α β : Type} (change : α → β) (outcome : Except Ending α) :
    (change <$> orEnd outcome : Process I β) = orEnd (outcome.map change) := by
  cases outcome with
  | ok value => exact map_pure change value
  | error which => exact map_exit change which

/-- What a pair that a body gives is read as: a reply, by `read` of the second part, and what is
kept next, by `keep` of the two; a fault where it is no pair or the reply does not read. -/
private def readPair {ρ σ : Type} (read : Val I.carrier → Option ρ)
    (keep : Val I.carrier → Val I.carrier → σ) : Val I.carrier → Except Ending (ρ × σ)
  | .tuple [next, second] => (inScope (read second)).map (·, keep next second)
  | _ => .error .fault

private theorem readPair_noStop {ρ σ : Type} (read : Val I.carrier → Option ρ)
    (keep : Val I.carrier → Val I.carrier → σ) (value : Val I.carrier) :
    readPair read keep value ≠ .error .stop := by
  unfold readPair
  split
  · rename_i next second
    cases read second <;> exact nofun
  · exact nofun

/-- **The step of a package is one of three**: the operation performed with the state and the table
as they were; a rejection; or the operation's body run once, at the package's values and then
some others in scope, whose value is read as a reply and what is kept next or as an end that is no
stop. What holds of the three holds of every step, whatever the package holds. -/
theorem packageTableStep_cases {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)} {operation : Operation I}
    {state : PackageState I}
    {motive : Process I (El I.carrier operation.reply × PackageState I) → Prop}
    (passed : package.body? operation.declaration.key = none →
      motive ((·, state) <$> perform operation))
    (rejected : motive (exit .reject))
    (answered : ∀ body scope
      (read : Val I.carrier → Except Ending (El I.carrier operation.reply × PackageState I)),
      package.body? operation.declaration.key = some body →
      (∀ value, read value ≠ .error .stop) →
        motive (evalBody I { environment with
            families := environment.families ++ operation.statics.families }
          (naturals ++ operation.naturals) body [] (values ++ scope).reverse >>= fun value =>
            orEnd (read value))) :
    motive (packageTableStep I environment package naturals values operation state) := by
  cases found : package.body? operation.declaration.key with
  | none => rw [packageTableStep_absent found]; exact passed found
  | some body =>
    by_cases unheld : ∀ kind, operation.declaration.key.kind? = some kind →
        package.held? kind = none
    · rw [packageTableStep_unheld unheld, packageStep_body found, map_bind]
      refine Eq.mpr (congrArg motive (bind_congr fun value => ?_))
        (answered body _ (readPair (decode I.carrier operation.reply)
          fun next _ => (next, state.2)) found (readPair_noStop _ _))
      unfold readPair
      split
      · rw [Functor.map_map]
        exact map_orEnd _ _
      · rename_i other
        split
        · exact absurd rfl (other _ _)
        · exact map_exit _ _
    · simp only [not_forall] at unheld
      obtain ⟨kind, ofKind, isHeld⟩ := unheld
      obtain ⟨type, held⟩ := Option.ne_none_iff_exists'.mp isHeld
      obtain ⟨action, key⟩ : ∃ action, operation.declaration.key = .ofKind kind action := by
        cases key : operation.declaration.key with
        | declared _ => rw [key] at ofKind; cases ofKind
        | ofKind other action => rw [key] at ofKind; cases ofKind; exact ⟨action, rfl⟩
      by_cases query : action = .query
      · subst query
        obtain ⟨-, name, index, arguments⟩ := operation.query_shape key
        rw [packageTableStep_query key held found arguments]
        split
        · exact rejected
        · refine Eq.mpr (congrArg motive (bind_congr fun value => ?_))
            (answered body _ (readPair (decode I.carrier operation.reply)
              fun next _ => (next, state.2)) found (readPair_noStop _ _))
          unfold readPair
          split
          · exact map_orEnd _ _
          · rename_i other
            split
            · exact absurd rfl (other _ _)
            · rfl
      · rw [packageTableStep_maker key query held found]
        refine Eq.mpr (congrArg motive (bind_congr fun value => ?_))
          (answered body _ (readPair (fun _ => some (operation.made key query state.2.length))
            fun next second => (next, state.2 ++ [(operation.label kind, second)]))
            found (readPair_noStop _ _))
        unfold readPair
        split
        · rfl
        · rename_i other
          split
          · exact absurd rfl (other _ _)
          · rfl

end

end Demonstrandum
