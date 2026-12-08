module

public import Zkc.Core.Statements
public import Zkc.Core.Scheme.LinesQuestion
import Zkc.Core.Scheme.Identity
import Zkc.Core.Scheme.Resolve

public section

/-!
The statements about a scheme's identity and resolution that are proved.

`schemeIdentity` meets `Statements.identityReads`: it reads the declaration and the erased
definitions that the entry and the declaration reach. `Declaration.resolve` meets
`Statements.resolveKeeps`: the record that it gives holds the program and the declaration that
it was given, and its entry is the protocol that the declaration names. The record of a
derived scheme starts its transcript on the bytes of the declaration's session
(`Declaration.resolve_session`), which name the scheme (`Declaration.resolve_session_names`,
from `resolveSessionBytes_injective`); so the verifiers of two declarations, each on a path
that arrives at a coin's request, ask with the same operands only where the declarations are
one (`Declaration.question_names_scheme`). Every record meets
`Statements.completeOnARun` (`lines_completeOnARun`, by `Lines.complete_on_run`) and
`Statements.completeOnEveryPath` (`lines_completeOnEveryPath`, by `Lines.complete`).
-/

namespace Zkc.Core

variable {V : Vocabulary}

/-- `schemeIdentity` satisfies `Statements.identityReads`. -/
theorem schemeIdentity_identityReads (enc : VocabEncoder V) (c : Functions V)
    (hid : c.identity = schemeIdentity enc) : Statements.identityReads c := by
  intro a a' declaration same
  rw [hid]
  unfold schemeIdentity
  rw [same]

/-- A record that passed its checks holds the data that was checked. -/
theorem Lines.Data.checked_toData {D : Lines.Data V} {L : Lines V}
    (checked : D.checked = .ok L) : L.toData = D := by
  unfold Lines.Data.checked at checked
  split at checked
  · simp [Resolution.refuse] at checked
  · split at checked
    · split at checked
      · split at checked
        · cases checked; rfl
        · simp [Resolution.refuse] at checked
      · simp [Resolution.refuse] at checked
    · simp [Resolution.refuse] at checked

/-- The record of a scheme with a proof holds the program, the declaration and the entry that
it was resolved from. -/
theorem resolveProved_data (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (entry : ProtocolHeader V) (callee : Member a.program.headers.protocols entry)
    (tag : Option (ModuleRef × Option (List Nat) × List (Key × Nat))) {L : Lines V}
    (resolved : resolveProved enc a declaration entry callee tag = .ok L) :
    L.admitted = a ∧ L.declaration = declaration ∧ L.entry = entry := by
  unfold resolveProved at resolved
  simp only [bind, Except.bind, Resolution.refuse] at resolved
  repeat' split at resolved
  all_goals first
    | (cases resolved; done)
    | (rw [Lines.Data.checked_toData resolved]; exact ⟨rfl, rfl, rfl⟩)

/-- The entry of a declaration that is made into a scheme with a proof is the protocol that
the declaration names. -/
theorem Declaration.made_proved_key {a : Admitted V} {declaration : Declaration}
    {entry : ProtocolHeader V} {callee : Member a.program.headers.protocols entry}
    {transcript : Option (ModuleRef × Option (List Nat) × List (Key × Nat))}
    (made : declaration.made a = .ok (.proved entry callee transcript)) :
    entry.key = declaration.entry := by
  unfold Declaration.made at made
  split at made
  · simp [Resolution.refuse] at made
  · rename_i found callee' located
    have key := Typed.findProtocol_key located
    split at made
    · simp [Resolution.refuse] at made
    · split at made
      · simp [Resolution.refuse] at made
      · split at made
        · split at made
          · simp [Resolution.refuse] at made
          · split at made
            · simp [Resolution.refuse] at made
            · cases made
        · split at made
          · simp [Resolution.refuse] at made
          · cases made; exact key
        · cases made; exact key

/-- The session that the resolution names is the one that `resolveSessionBytes` gives. -/
theorem resolveSession_bytes {enc : VocabEncoder V} {a : Admitted V} {declaration : Declaration}
    {tag : Option (List Nat)} {bytes : (bs : List Nat) ×' (∀ b, b ∈ bs → b < 256)}
    (named : resolveSession enc a declaration tag = .ok bytes) :
    resolveSessionBytes enc a declaration tag = .ok bytes := by
  unfold resolveSession at named
  split at named
  · next given =>
    cases named
    exact given
  · simp [Resolution.refuse] at named
  · simp [Resolution.refuse] at named

/-- **The transcript's part that the resolution finds starts on the scheme's session**: its
bytes are those of `resolveSessionBytes` at the declaration and the tag. -/
theorem resolveDerived_session (enc : VocabEncoder V) (a : Admitted V)
    (declaration : Declaration) (entry : ProtocolHeader V) (asked : Asks V) (suite : ModuleRef)
    (tag : Option (List Nat)) (bounds : List (Key × Nat))
    {d : Lines.Derived V a.program.headers.fns (samplerOperands asked.prover entry)}
    (found : resolveDerived enc a declaration entry asked suite tag bounds = .ok d) :
    ∃ bytes, resolveSessionBytes enc a declaration tag = .ok ⟨d.session, bytes⟩ := by
  unfold resolveDerived at found
  cases named : resolveSession enc a declaration tag with
  | error refusal =>
      rw [named] at found
      cases found
  | ok bytes =>
      obtain ⟨session, sessionBytes⟩ := bytes
      have given := resolveSession_bytes named
      rw [named] at found
      simp only [bind, Except.bind, Resolution.refuse] at found
      repeat' split at found
      all_goals first
        | (cases found; done)
        | (cases found; exact ⟨sessionBytes, given⟩)

/-- Two records of one data have one session. -/
theorem Lines.Data.derived_session {D D' : Lines.Data V} (same : D = D')
    {d : Lines.Derived V D.admitted.program.headers.fns (samplerOperands D.prover D.entry)}
    {d' : Lines.Derived V D'.admitted.program.headers.fns (samplerOperands D'.prover D'.entry)}
    (at_ : D.derived = some d) (at' : D'.derived = some d') : d.session = d'.session := by
  subst same
  rw [at_] at at'
  cases at'
  rfl

/-- **The record of a derived scheme starts its transcript on the scheme's session.** -/
theorem resolveProved_session (enc : VocabEncoder V) (a : Admitted V) (declaration : Declaration)
    (entry : ProtocolHeader V) (callee : Member a.program.headers.protocols entry)
    (suite : ModuleRef) (tag : Option (List Nat)) (bounds : List (Key × Nat)) {L : Lines V}
    (resolved : resolveProved enc a declaration entry callee (some (suite, tag, bounds)) = .ok L)
    {d : L.DerivedPart} (some_ : L.derived = some d) :
    ∃ bytes, resolveSessionBytes enc a declaration tag = .ok ⟨d.session, bytes⟩ := by
  unfold resolveProved at resolved
  simp only [bind, Except.bind, Resolution.refuse] at resolved
  repeat' split at resolved
  all_goals first
    | (cases resolved; done)
    | (rename_i found given
       have same := Lines.Data.derived_session (Lines.Data.checked_toData resolved) some_ rfl
       rw [same]
       exact resolveDerived_session enc a declaration entry _ suite tag bounds given)

/-- The construction of a declaration that is made into a derived scheme with a proof is the
derivation from that suite, tag and bounds. -/
theorem Declaration.made_derived {a : Admitted V} {declaration : Declaration}
    {entry : ProtocolHeader V} {callee : Member a.program.headers.protocols entry}
    {suite : ModuleRef} {tag : Option (List Nat)} {bounds : List (Key × Nat)}
    (made : declaration.made a = .ok (.proved entry callee (some (suite, tag, bounds)))) :
    declaration.construction = .derived suite tag bounds := by
  unfold Declaration.made at made
  split at made
  · simp [Resolution.refuse] at made
  · split at made
    · simp [Resolution.refuse] at made
    · split at made
      · simp [Resolution.refuse] at made
      · split at made
        · split at made
          · simp [Resolution.refuse] at made
          · split at made
            · simp [Resolution.refuse] at made
            · cases made
        · split at made
          · simp [Resolution.refuse] at made
          · cases made
        · next construction =>
          cases made
          exact construction

/-- **The record of a declaration starts its transcript on the declaration's session**: where
the resolution gives a record of a derived scheme, the bytes that its transcript starts on are
`resolveSessionBytes` of the program, the declaration and the tag of the declaration's
construction. -/
theorem Declaration.resolve_session (enc : VocabEncoder V) {a : Admitted V}
    {declaration : Declaration} {L : Lines V}
    (resolved : declaration.resolve enc a = .ok (some L)) {d : L.DerivedPart}
    (some_ : L.derived = some d) :
    ∃ suite tag bounds bytes, declaration.construction = .derived suite tag bounds ∧
      resolveSessionBytes enc a declaration tag = .ok ⟨d.session, bytes⟩ := by
  unfold Declaration.resolve at resolved
  split at resolved
  · cases resolved
  · cases resolved
  · rename_i entry callee transcript made
    cases given : resolveProved enc a declaration entry callee transcript with
    | error refusal => rw [given] at resolved; simp [Except.map] at resolved
    | ok L' =>
        rw [given] at resolved
        simp only [Except.map, Except.ok.injEq, Option.some.injEq] at resolved
        subst resolved
        cases transcript with
        | none =>
            exfalso
            unfold resolveProved at given
            simp only [bind, Except.bind, Resolution.refuse] at given
            repeat' split at given
            all_goals first
              | (cases given; done)
              | (have same := congrArg (fun D : Lines.Data V => D.derived.isSome)
                   (Lines.Data.checked_toData given)
                 have derived : L'.toData.derived.isSome = true := by
                   rw [show L'.toData.derived = some d from some_]
                   rfl
                 exact Bool.noConfusion (show true = false from derived.symm.trans same))
        | some found =>
            obtain ⟨suite, tag, bounds⟩ := found
            obtain ⟨bytes, session⟩ :=
              resolveProved_session enc a declaration entry callee suite tag bounds given some_
            exact ⟨suite, tag, bounds, bytes, Declaration.made_derived made, session⟩

/-- **The session of a record names its scheme**: two declarations whose resolved records
start their transcripts on the same bytes are one declaration, with the same definitions
reached in the two programs. With `Lines.Derived.asksOf_session`: one request at a draw names
the scheme that asked it. -/
theorem Declaration.resolve_session_names (enc : VocabEncoder V) (injective : enc.Injective)
    {a a' : Admitted V} {declaration declaration' : Declaration} {L L' : Lines V}
    (resolved : declaration.resolve enc a = .ok (some L))
    (resolved' : declaration'.resolve enc a' = .ok (some L')) {d : L.DerivedPart}
    {d' : L'.DerivedPart} (some_ : L.derived = some d) (some_' : L'.derived = some d')
    (same : d.session = d'.session) :
    declaration = declaration' ∧
      declaration.reachedDefinitions a = declaration'.reachedDefinitions a' := by
  obtain ⟨_, tag, _, bytes, _, session⟩ := Declaration.resolve_session enc resolved some_
  obtain ⟨_, tag', _, bytes', _, session'⟩ := Declaration.resolve_session enc resolved' some_'
  obtain ⟨bytes'', session''⟩ : ∃ bytes'',
      resolveSessionBytes enc a' declaration' tag' = .ok ⟨d.session, bytes''⟩ := by
    rw [same]
    exact ⟨bytes', session'⟩
  exact (resolveSessionBytes_injective enc injective session session'').2

/-- **The question of a coin names the scheme that asks it.** Two declarations that resolve,
each against a program, to records of derived schemes; the verifier of each under its own
lines in the asked world, on a path of replies that arrives at its line's request for a
coin; the two requests with the same operands. Then the two declarations are one, with
the same definitions reached in the two programs. `Lines.Derived.verifier_asks` at the two
paths, `Lines.Derived.asksOf_session`, and `Declaration.resolve_session_names`. A request of
a program's own to the service is not the line's, and nothing is said of it. -/
theorem Declaration.question_names_scheme (enc : VocabEncoder V) (injective : enc.Injective)
    {M : Model V} {a a' : Admitted V} {declaration declaration' : Declaration} {L L' : Lines V}
    (resolved : declaration.resolve enc a = .ok (some L))
    (resolved' : declaration'.resolve enc a' = .ok (some L')) {d : L.DerivedPart}
    {d' : L'.DerivedPart} (some_ : L.derived = some d) (some_' : L'.derived = some d')
    {service service' : Key} {ins : HList (RV M L.verifier) L.entry.ins}
    {ins' : HList (RV M L'.verifier) L'.entry.ins}
    {steps steps' : List (Process.Step (RSig M))} {asked asked' : Key}
    {hearers hearers' : List Role} {at' at'' at_ at_' : Occurrence}
    {operands : List V.Ty} {payload : HList M.Val operands} {τ' τ'' : V.Ty}
    (path : Process.Path
      (L.constructedVerifier M (.asked service) ins)
      steps (.asks (.own (.request asked) hearers at' operands payload τ')))
    (path' : Process.Path
      (L'.constructedVerifier M (.asked service') ins')
      steps' (.asks (.own (.request asked') hearers' at'' operands payload τ'')))
    (draw : Lines.coinOf Lines.tells at' = some at_)
    (draw' : Lines.coinOf Lines.tells at'' = some at_') :
    declaration = declaration' ∧
      declaration.reachedDefinitions a = declaration'.reachedDefinitions a' :=
  Declaration.resolve_session_names enc injective resolved resolved' some_ some_'
    (Lines.Derived.asksOf_session draw draw'
      (Process.Follows.at_path _ (Lines.Derived.verifier_asks some_ service ins) path
        (fun _ _ => trivial))
      (Process.Follows.at_path _ (Lines.Derived.verifier_asks some_' service' ins') path'
        (fun _ _ => trivial)))

/-- `Declaration.resolve` satisfies `Statements.resolveKeeps`. -/
theorem declarationResolve_resolveKeeps (enc : VocabEncoder V) (c : Functions V)
    (hres : c.resolve = Declaration.resolve enc) : Statements.resolveKeeps c := by
  intro a declaration L resolved
  rw [hres] at resolved
  unfold Declaration.resolve at resolved
  split at resolved
  · cases resolved
  · cases resolved
  · rename_i entry callee transcript made
    cases given : resolveProved enc a declaration entry callee transcript with
    | error refusal => rw [given] at resolved; simp [Except.map] at resolved
    | ok L' =>
        rw [given] at resolved
        simp only [Except.map, Except.ok.injEq, Option.some.injEq] at resolved
        subst resolved
        obtain ⟨sameProgram, sameDeclaration, sameEntry⟩ :=
          resolveProved_data enc a declaration entry callee transcript given
        exact ⟨sameProgram, sameDeclaration, sameEntry ▸ Declaration.made_proved_key made⟩

/-- **Every resolved scheme is complete on a run**: `Lines.complete_on_run` holds of every
record, so `Statements.completeOnARun` holds of whatever resolves declarations into
records. -/
theorem lines_completeOnARun (c : Functions V) : Statements.completeOnARun c :=
  fun _ _ L _ plain M world values source k lawful within once aborts _ _ run crosses
      recovers =>
    L.complete_on_run M world values source k plain lawful within once aborts run crosses
      recovers

/-- **Every resolved scheme with no samples ends in one of the three ways of `Lines.Outcome`
where its protocol is complete on every path at each number of its attempts**:
`Lines.complete` holds of every record. -/
theorem lines_completeOnEveryPath (c : Functions V) : Statements.completeOnEveryPath c :=
  fun _ _ L _ plain M values source post lawful once statement complete =>
    L.complete M plain lawful once values source post statement complete

end Zkc.Core
