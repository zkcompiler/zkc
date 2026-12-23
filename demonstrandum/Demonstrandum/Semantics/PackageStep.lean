module

public import Demonstrandum.Semantics.Spec.Eval
import Demonstrandum.Semantics.Signature

/-!
# One operation under a package

The handler of an installed package answers an operation by one step from its state and its table
(`evalPackage_run`). This module says what that step is, in the readings that the laws of a
package use.

**The step from a state and a table** (`packageTableStep`) is one function of the package's bodies,
whatever the package holds, and an installed package's handler is this function at every operation
(`evalPackage_tableStep`). What it does is said in four cases:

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

A step of the state alone is named (`packageStep`): it is the step of an operation whose kind the
package does not hold. There the package answers as this step does and the table stays as it was
(`evalPackage_unheld`), so a package that holds nothing takes this step at every operation, from
every table (`packageTableStep_none`, `evalPackage_none`).

At any operation of any package, the step is one of three: the operation performed with nothing
changed, a rejection or a fault, or the run of the operation's body once, whose value is read as a
reply and what the package keeps next, or as an end that is no stop (`tableStep_cases`). A law of
a process that does not speak of the state follows from its three cases there, with no word of the
table.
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

/-- **The step of a package of code at an operation, from a state and a table**, whatever the
package holds: `tableStep` at the kinds that the package holds, at its body for the operation and at
the meaning of that body at the package's naturals and values. -/
def packageTableStep (environment : Environment I) (package : Package) (naturals : List Nat)
    (values : List (Val I.carrier)) (operation : Operation I) (state : PackageState I) :
    Process I (El I.carrier operation.reply × PackageState I) :=
  tableStep I (fun kind => (package.held? kind).isSome) (package.body? operation.declaration.key)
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

/-- Where a package is installed, the interpretation's vocabulary holds the package's, the
naturals and the values are as many as it declares, and its handler answers each operation by its
step from the state and the table. -/
theorem evalPackage_run {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler) :
    (v.holds package.vocabulary = true ∧ naturals.length = package.naturals ∧
      values.length = package.parameters.length) ∧
    ∀ operation state, (handler operation).run state =
      tableStep I (fun kind => (package.held? kind).isSome)
        (package.body? operation.declaration.key)
        (operationBody I environment naturals values operation) operation state := by
  unfold evalPackage at installed
  split at installed
  · rename_i held
    simp only [Bool.and_eq_true, beq_iff_eq] at held
    cases installed
    exact ⟨⟨held.1.1, held.1.2, held.2⟩, fun _ _ => rfl⟩
  · cases installed

/-- **The handler of an installed package is the step of the package from the state and the
table**, at every operation and whatever the package holds. -/
theorem evalPackage_tableStep {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler)
    (operation : Operation I) (state : PackageState I) :
    (handler operation).run state =
      packageTableStep I environment package naturals values operation state :=
  (evalPackage_run installed).2 operation state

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
  (evalPackage_run installed).1.1

/-! ## A kind that is not held -/

/-- At an operation of a kind that is not held, and at a declared operation, the step is the step
of the state, and the table stays as it was. -/
theorem tableStep_unheld {holds : Key → Bool} {body? : Option Body}
    {run : Body → List (Val I.carrier) → Process I (Val I.carrier)} {operation : Operation I}
    (unheld : ∀ kind, operation.declaration.key.kind? = some kind → holds kind = false)
    (state : PackageState I) :
    tableStep I holds body? run operation state =
      (fun result => (result.1, (result.2, state.2))) <$>
        stateStep I body? run operation state.1 := by
  unfold tableStep
  dsimp only
  split
  · rfl
  · split
    · rfl
    · rename_i kind action key
      rw [unheld kind (by rw [key]; rfl)]
      rfl

/-- At an operation of a kind that is held, with a body, the step is the one that reads or
extends the table. -/
theorem tableStep_held {holds : Key → Bool} {body : Body}
    {run : Body → List (Val I.carrier) → Process I (Val I.carrier)} {operation : Operation I}
    {kind : Key} {action : KindOperation} (key : operation.declaration.key = .ofKind kind action)
    (held : holds kind = true) (state : PackageState I) :
    tableStep I holds (some body) run operation state =
      heldStep I (run body) kind action operation state := by
  unfold tableStep
  simp only [key, held, ↓reduceIte]

/-- At an operation with no body the step is the operation performed, whatever is held. -/
theorem tableStep_absent {holds : Key → Bool}
    {run : Body → List (Val I.carrier) → Process I (Val I.carrier)} {operation : Operation I}
    (state : PackageState I) :
    tableStep I holds none run operation state = (·, state) <$> perform operation := by
  simp only [tableStep, stateStep, Functor.map_map]

/-- The step reads a body by its run alone: with each body changed and run as the first one was,
the step is the same. -/
theorem tableStep_map {holds : Key → Bool} {body? : Option Body} (change : Body → Body)
    {run changed : Body → List (Val I.carrier) → Process I (Val I.carrier)}
    (same : ∀ body, body? = some body → changed (change body) = run body)
    (operation : Operation I) (state : PackageState I) :
    tableStep I holds (body?.map change) changed operation state =
      tableStep I holds body? run operation state := by
  cases body? with
  | none => rw [Option.map_none, tableStep_absent, tableStep_absent]
  | some body =>
    simp only [Option.map_some, tableStep, stateStep, heldStep, same body rfl]

/-! ## The cases of the step of a package -/

section Cases

variable {environment : Environment I} {package : Package} {naturals : List Nat}
  {values : List (Val I.carrier)} {operation : Operation I}

/-- At an operation that the package has no body for, the step is the operation performed, with
the state and the table as they were, whatever the package holds. -/
theorem packageTableStep_absent (absent : package.body? operation.declaration.key = none)
    (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      (·, state) <$> perform operation := by
  rw [packageTableStep, absent, tableStep_absent]

/-- At a declared operation and at an operation of a kind that the package does not hold, the step
is the step of the state alone, and the table stays as it was. -/
theorem packageTableStep_unheld
    (unheld : ∀ kind, operation.declaration.key.kind? = some kind → package.held? kind = none)
    (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      (fun result => (result.1, (result.2, state.2))) <$>
        packageStep I environment package naturals values operation state.1 :=
  tableStep_unheld (fun kind here => by rw [unheld kind here]; rfl) state

/-- The step of a package that holds nothing is the step of the state alone, at every operation. -/
theorem packageTableStep_none (none : package.holds = []) (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      (fun result => (result.1, (result.2, state.2))) <$>
        packageStep I environment package naturals values operation state.1 :=
  packageTableStep_unheld (fun kind _ => Package.held?_none none kind) state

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
        operationBody I environment naturals values operation body [state.1, value, index] >>= fun
          | .tuple [next, reply] =>
            (·, (next, state.2)) <$> orEnd (inScope (decode I.carrier operation.reply reply))
          | _ => exit .fault := by
  rw [packageTableStep, found, tableStep_held key (by rw [held]; rfl)]
  simp only [heldStep, arguments]
  rfl

/-- At a `receive` or a `send` of a kind that the package holds, with a body, the body is run at the
state and the operation's arguments, and gives the next state and the value held of the new
handle; anything else is a fault. The value goes to the end of the table under the operation's
label, and the reply is the handle of that label whose name is its place there. -/
theorem packageTableStep_maker {kind : Key} {action : KindOperation} {type : Ty} {body : Body}
    (key : operation.declaration.key = .ofKind kind action) (maker : action ≠ .query)
    (held : package.held? kind = some type)
    (found : package.body? operation.declaration.key = some body) (state : PackageState I) :
    packageTableStep I environment package naturals values operation state =
      operationBody I environment naturals values operation body
          (state.1 :: encodeAll I.carrier _ operation.arguments) >>= fun
        | .tuple [next, value] =>
          (·, (next, state.2 ++ [(operation.label kind, value)])) <$>
            orEnd (inScope (decode I.carrier operation.reply
              (.handle kind operation.naturals operation.types state.2.length)))
        | _ => exit .fault := by
  rw [packageTableStep, found, tableStep_held key (by rw [held]; rfl)]
  cases action with
  | query => exact absurd rfl maker
  | receive => rfl
  | send => rfl

end Cases

/-- **An operation of a kind that an installed package does not hold is answered by the step of
the state alone**, from every state and every table, and the table stays as it was. -/
theorem evalPackage_unheld {environment : Environment I} {package : Package}
    {naturals : List Nat} {values : List (Val I.carrier)}
    {handler : QueryImpl.Stateful (signature I) (operations I) (PackageState I)}
    (installed : evalPackage I environment package naturals values = .ok handler)
    {operation : Operation I}
    (unheld : ∀ kind, operation.declaration.key.kind? = some kind → package.held? kind = none)
    (state : PackageState I) :
    (handler operation).run state =
      (fun result => (result.1, (result.2, state.2))) <$>
        packageStep I environment package naturals values operation state.1 :=
  (evalPackage_tableStep installed operation state).trans (packageTableStep_unheld unheld state)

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
  | error which =>
    simp only [orEnd, Except.map, map_eq_bind_pure_comp, exit_bind]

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
as they were; an end that is no stop; or the operation's body run once, at some values after the
package's parameters, whose value is read as a reply and what is kept next or as an end that is no
stop. What holds of the three holds of every step, whatever the package holds. -/
theorem tableStep_cases {holds : Key → Bool} {body? : Option Body}
    {run : Body → List (Val I.carrier) → Process I (Val I.carrier)} {operation : Operation I}
    {state : PackageState I}
    {motive : Process I (El I.carrier operation.reply × PackageState I) → Prop}
    (passed : body? = none → motive ((·, state) <$> perform operation))
    (ended : ∀ which, which ≠ .stop → motive (exit which))
    (answered : ∀ body scope
      (read : Val I.carrier → Except Ending (El I.carrier operation.reply × PackageState I)),
      body? = some body → (∀ value, read value ≠ .error .stop) →
        motive (run body scope >>= fun value => orEnd (read value))) :
    motive (tableStep I holds body? run operation state) := by
  cases found : body? with
  | none => rw [tableStep_absent]; exact passed found
  | some body =>
    have alone : motive ((fun result => (result.1, (result.2, state.2))) <$>
        stateStep I (some body) run operation state.1) := by
      simp only [stateStep, map_bind]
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
        · simp only [exit, orEnd, map_bind]
          exact bind_congr fun impossible => nomatch impossible
    unfold tableStep
    dsimp only
    split
    · exact alone
    · rename_i kind action _
      split
      · unfold heldStep
        dsimp only
        split
        · split
          · split
            · exact ended _ nofun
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
          · exact ended _ nofun
        · refine Eq.mpr (congrArg motive (bind_congr fun value => ?_))
            (answered body _ (readPair (fun _ => decode I.carrier operation.reply
              (.handle kind operation.naturals operation.types state.2.length))
              fun next second => (next, state.2 ++ [(operation.label kind, second)]))
              found (readPair_noStop _ _))
          unfold readPair
          split
          · exact map_orEnd _ _
          · rename_i other
            split
            · exact absurd rfl (other _ _)
            · rfl
      · exact alone

end

end Demonstrandum
