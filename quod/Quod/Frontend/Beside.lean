module

public import Quod.Frontend.File

/-!
# A value that is written beside a text

Whoever runs a scheme of a text gives a claim and a witness, and neither stands in the text. Each is
an expression of the language over the declarations of the text. `Environment.value` reads one, at a
type. A place in a refusal is a place in the expression.

**An expression has beside a text the code that it has in it** (`value_eq_last`): that of a
definition that takes nothing, has the expression as its body, and stands after the last
declaration of the tree. It is refused where this code asks an operation, or calls a definition
whose code the text does not give, at the first call that is the cause. So an accepted value asks
nothing and stands with the code of all that it calls (`of_value`). Nothing is said of a run of it:
outside the domain of a function that a unit guards, a run stops.
-/

namespace Quod.Frontend

open Quod.Datum

@[expose] public section

/-- The place in an expression of the first name of a definition with a property, and the start of
the text where there is none. In an expression that has its code, the name of a definition stands
where the definition is called: nothing else in scope has this name. -/
def Environment.firstCall (environment : Environment) (text : List Nat)
    (which : Definition → Bool) : Position :=
  let called (token : Token) : Bool :=
    environment.definitions.any fun made => token.tok = .name made.name && which made
  (((tokensOf text).toOption.bind (·.find? called)).map (·.position)).getD ⟨1, 1⟩

/-- The code, with everything that it calls, of a definition whose body is an expression, where it
asks nothing. It is refused at the first call in the expression that is the cause. -/
def Environment.alone (environment : Environment) (text : List Nat) (made : Definition) :
    Except Refusal Resolved :=
  match made.linked with
  | none => refuse (environment.firstCall text (·.linked.isNone)) .valueGiven
  | some whole =>
    if made.signature.interface.keys.isEmpty then .ok whole
    else refuse (environment.firstCall text (!·.signature.interface.keys.isEmpty)) .valueAsks

/-- The scope of an expression beside a text: that of a definition `value` with no static
natural. -/
def Environment.besideScope (environment : Environment) : Scope :=
  { naturals := [], taken := key% "value" :: environment.names }

/-- **The code of an expression that is written beside a text**, at a type: a definition with no
static natural and no parameter, over the declarations of the text, that gives a value of the
type. -/
def Environment.value (environment : Environment) (type : Ty) (text : List Nat) :
    Except Refusal Resolved := do
  let value ← parseExpression text
  let site : Site := ⟨environment, 0, none⟩
  let head : Head := ⟨⟨value.position, key% "value", false⟩, false, [], []⟩
  let made ← defineBody environment head ⟨0, [], type, ⟨[], []⟩⟩ []
    (State.start environment.besideScope []) (site.gives type value)
  environment.alone text made

/-- The declaration `def value() -> result: e`, at the place of the expression `e`. -/
def Exp.definition (value result : Exp) : DefItem where
  position := value.position
  exported := false
  name := ⟨value.position, key% "value", false⟩
  naturals := []
  parameters := []
  result := result
  asks := []
  code := .line value

end

public section

/-- The code of an expression is that of the definition `def value() -> result: e` over the same
declarations, where `result` writes the type. -/
theorem value_eq_define {environment : Environment} {type : Ty} {text : List Nat}
    {value result : Exp} (tree : parseExpression text = .ok value)
    (written : headType environment environment.besideScope 0 result = .ok type) :
    environment.value type text =
      (define environment (value.definition result)).bind (environment.alone text) := by
  have scope : environment.scope (value.definition result).name [] =
      .ok environment.besideScope := rfl
  unfold Environment.value define
  rw [tree]
  simp only [bind, Except.bind]
  rw [show (value.definition result).naturals = [] from rfl, scope]
  simp only [List.length_nil]
  rw [show (value.definition result).result = result from rfl, written]
  rfl

/-- **An expression has beside a text the code that it has in it.** Where no declaration has the
name `value`, take the tree of the text with one declaration after its last: the definition `value`
that takes nothing, whose type is written `result` and whose body is the tree of `e`. This tree says
the definition after everything that the text says, or is refused as the definition is, and the code
of `e` beside the text is the code of this definition. The positions in the added declaration are
those of the expression, and a definition that is accepted holds none. -/
theorem value_eq_last {vocabulary : Vocabulary} {units : List UnitData}
    {records : List UnitRecord} {file : File} {environment : Environment} {type : Ty}
    {text : List Nat} {value result : Exp}
    (said : Environment.ofFile vocabulary units records file = .ok environment)
    (free : environment.names.contains key% "value" = false)
    (tree : parseExpression text = .ok value)
    (written : headType environment environment.besideScope 0 result = .ok type) :
    Environment.ofFile vocabulary units records
        { file with items := file.items ++ [.definition (value.definition result)] } =
      (define environment (value.definition result)).map (fun last =>
        { environment with definitions := environment.definitions ++ [last] }) ∧
    environment.value type text =
      (define environment (value.definition result)).bind (environment.alone text) := by
  refine ⟨?_, value_eq_define tree written⟩
  rw [ofFile_append, said]
  simp only [Except.bind, declare]
  rw [show environment.names.contains
    (Item.definition (value.definition result)).name.key = false from free]
  simp only [bind, Except.bind]
  cases define environment (value.definition result) <;> rfl

/-- What a definition calls stands in the slots of its code, and nothing else is bound. -/
theorem of_link {environment : Environment} {position : Position} {code : Def}
    {calls : List Key} {whole : Resolved}
    (accepted : environment.link position code calls = .ok (some whole)) :
    ∃ slots, whole = .mk code 0 [] [] slots [] := by
  unfold Environment.link at accepted
  split at accepted
  · nomatch accepted
  · split at accepted
    · cases accepted; exact ⟨_, rfl⟩
    · nomatch accepted

theorem of_checkedDefinition {environment : Environment} {head : Head} {code : Def}
    {calls : List Key} {made : Definition}
    (accepted : checkedDefinition environment head code calls = .ok made) :
    made.signature = code.least.signature ∧
      ∀ whole, made.linked = some whole → ∃ slots, whole = .mk code.least 0 [] [] slots [] := by
  unfold checkedDefinition at accepted
  dsimp only at accepted
  split at accepted
  · nomatch accepted
  · cases linking : environment.link head.name.position code.least calls with
    | error => rw [linking] at accepted; nomatch accepted
    | ok linked =>
      rw [linking] at accepted
      cases accepted
      exact ⟨rfl, fun whole same => of_link (linking.trans (congrArg Except.ok same))⟩

/-- A definition from a body has the signature of its head, with the operations that the body asks.
Its code with everything that it calls has the slots of the code bound, and nothing else. -/
theorem of_defineBody {environment : Environment} {head : Head} {signature : Signature}
    {listed : List Name} {start : State} {body : Elab Nat} {made : Definition}
    (accepted : defineBody environment head signature listed start body = .ok made) :
    ∃ asked code, made.signature = code.signature ∧
      code.signature = { signature with interface := ⟨asked, []⟩ } ∧
        ∀ whole, made.linked = some whole → ∃ slots, whole = .mk code 0 [] [] slots [] := by
  obtain ⟨⟨level, state⟩, -, accepted⟩ := of_bind accepted
  obtain ⟨left, -, accepted⟩ := of_bind accepted
  obtain ⟨asked, -, accepted⟩ := of_bind accepted
  split at accepted
  · obtain ⟨says, whole⟩ := of_checkedDefinition accepted
    exact ⟨asked, _, says, rfl, whole⟩
  · nomatch accepted

/-- **What an accepted value is**: code in hand in the vocabulary of the text, with nothing bound
but what it calls. The code takes nothing, asks nothing and gives a value of the type.
`checked_of_ofFile` gives the premise for the declarations of a text. -/
theorem of_value {environment : Environment} {type : Ty} {text : List Nat} {whole : Resolved}
    (before : environment.Checked) (accepted : environment.value type text = .ok whole) :
    InHand environment.vocabulary whole ∧ ∃ code slots, whole = .mk code 0 [] [] slots [] ∧
      code.signature = ⟨0, [], type, ⟨[], []⟩⟩ := by
  obtain ⟨value, -, accepted⟩ := of_bind accepted
  obtain ⟨made, given, accepted⟩ := of_bind accepted
  have checked := checked_of_defineBody before given
  obtain ⟨asked, code, same, says, whole⟩ := of_defineBody given
  unfold Environment.alone at accepted
  split at accepted
  · nomatch accepted
  next linked =>
    split at accepted
    next none =>
      cases accepted
      obtain ⟨slots, whole⟩ := whole _ linked
      rw [same, says] at none
      have empty : asked = [] := List.isEmpty_iff.mp none
      exact ⟨checked.linked _ linked, code, slots, whole, by rw [says, empty]⟩
    next => nomatch accepted

end

end Quod.Frontend
