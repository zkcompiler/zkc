module

public import Zkc.Core.Scheme.Refs
public import Zkc.Core.Scheme.Declaration
public import Zkc.Core.Meaning.Events

@[expose] public section

/-!
The requests of a commit line.

A commit line of a scheme names three requests (`commit`, `opening`, `check`) and a commitment
module. A request of the entry is one of a line's where it has the line's key and the form of
that request (`CommitForm.ofRequest`): its operand is the tuple of what the module's member
takes, and its result is what the member gives, with the digest at the line's sealed type on
the program's side and at its representation on the member's. The types are read from the
shape, request by request; the requests of one line are at one instance of its module
(`CommitForm.agrees`): one type of the digest, of the kept part and of the blinding, and one
type of the proof at each number of rows.

| request | operand | result | member of the module |
|---|---|---|---|
| `commit` | `(key, data, blinding)` | `(sealed digest, state)` | `[key, data, blinding] → [(digest, state)]` |
| `opening` | `(key, state, [position; n])` | `proof` | `[key, state, [position; n]] → [proof]` |
| `check` | `(key, sealed digest, [position; n], [row; n], proof)` | the unit | `[key, digest, [position; n], [row; n], proof] → [bool]` |

The key's type is the unit: a commit line names no site of a key. A member that is generic in
the number of rows is one definition for each number, found by its signature.

`CommitForm.args` gives the member its inputs from the request's operand, and
`CommitForm.reply` the request's reply from the member's output: the output as it is, and for
a `check` the unit where the member gives `true` and a stop with the reason `reject` at the
request's occurrence where it gives `false`.
-/

namespace Zkc.Core

section
variable {V : Vocabulary}

/-- The type of a commitment's key where a commit line names no site of one: the unit. -/
abbrev commitKeyTy : V.Ty := .tuple .nil

/-- **The form of a request of a commit line**, by the types that it is at: a `commit` with the
line's sealed name; an `opening` at a number of positions; a `check` with the line's sealed
name at a number of rows. -/
inductive CommitForm (V : Vocabulary) where
  | commit (name : Key) (data blinding digest state : V.Ty)
  | opening (state position : V.Ty) (count : Nat) (proof : V.Ty)
  | check (name : Key) (digest position row : V.Ty) (count : Nat) (proof : V.Ty)

namespace CommitForm

/-- The slot of the commitment module that has the request's member. -/
def slot : CommitForm V → Key
  | .commit .. => CommitSlot.commit
  | .opening .. => CommitSlot.opening
  | .check .. => CommitSlot.check

/-- Whether the request is a `check`. -/
def isCheck : CommitForm V → Bool
  | .check .. => true
  | _ => false

/-- What the member takes. -/
def ins : CommitForm V → List V.Ty
  | .commit _ data blinding _ _ => [commitKeyTy, data, blinding]
  | .opening state position count _ => [commitKeyTy, state, .seq position (some count)]
  | .check _ digest position row count proof =>
      [commitKeyTy, digest, .seq position (some count), .seq row (some count), proof]

/-- What the member gives. -/
def out : CommitForm V → V.Ty
  | .commit _ _ _ digest state => .tuple (.cons digest (.cons state .nil))
  | .opening _ _ _ proof => proof
  | .check .. => .bool

/-- The type of the request's operand. -/
def operand : CommitForm V → V.Ty
  | .commit _ data blinding _ _ =>
      .tuple (.cons commitKeyTy (.cons data (.cons blinding .nil)))
  | .opening state position count _ =>
      .tuple (.cons commitKeyTy (.cons state (.cons (.seq position (some count)) .nil)))
  | .check name digest position row count proof =>
      .tuple (.cons commitKeyTy (.cons (.sealed name digest)
        (.cons (.seq position (some count)) (.cons (.seq row (some count)) (.cons proof .nil)))))

/-- The type of the request's result. -/
def result : CommitForm V → V.Ty
  | .commit name _ _ digest state => .tuple (.cons (.sealed name digest) (.cons state .nil))
  | .opening _ _ _ proof => proof
  | .check .. => .tuple .nil

/-- **The form of a request with a line's key, read from the types that the shape has for it**:
none where the key is no request of the line, or the types are not those of the request with
that key. -/
def ofRequest (line : Commitment) (key : Key) (ins : List V.Ty) (τ : V.Ty) :
    Option (CommitForm V) :=
  if key = line.commit then
    match ins, τ with
    | [.tuple (.cons (.tuple .nil) (.cons data (.cons blinding .nil)))],
        .tuple (.cons (.sealed name digest) (.cons state .nil)) =>
        if name = line.name then some (.commit name data blinding digest state) else none
    | _, _ => none
  else if key = line.opening then
    match ins with
    | [.tuple (.cons (.tuple .nil) (.cons state (.cons (.seq position (some count)) .nil)))] =>
        some (.opening state position count τ)
    | _ => none
  else if key = line.check then
    match ins, τ with
    | [.tuple (.cons (.tuple .nil) (.cons (.sealed name digest)
          (.cons (.seq position (some count)) (.cons (.seq row (some rows)) (.cons proof .nil)))))],
        .tuple .nil =>
        if name = line.name ∧ rows = count then
          some (.check name digest position row count proof)
        else none
    | _, _ => none
  else none

/-- **Whether a form is at the types of a kind's `answer`** (`[data, position] → [row]`): a
`commit` at its data, an `opening` at its position, a `check` at its position and its row. -/
def fits (data position row : V.Ty) : CommitForm V → Bool
  | .commit _ data' _ _ _ => decide (data' = data)
  | .opening _ position' _ _ => decide (position' = position)
  | .check _ _ position' row' _ _ => decide (position' = position ∧ row' = row)

/-- **Whether two requests of one line are at one instance of its module**: they have one
type of the digest (a `commit` and a `check`), of the kept part (a `commit` and an `opening`)
and of the blinding, and one type of the proof at one number of rows (an `opening` and a
`check`). -/
def agrees : CommitForm V → CommitForm V → Bool
  | .commit _ _ blinding digest state, .commit _ _ blinding' digest' state' =>
      decide (blinding = blinding' ∧ digest = digest' ∧ state = state')
  | .commit _ _ _ _ state, .opening state' _ _ _ => decide (state = state')
  | .opening state _ _ _, .commit _ _ _ _ state' => decide (state = state')
  | .commit _ _ _ digest _, .check _ digest' _ _ _ _ => decide (digest = digest')
  | .check _ digest _ _ _ _, .commit _ _ _ digest' _ => decide (digest = digest')
  | .opening state _ count proof, .opening state' _ count' proof' =>
      decide (state = state' ∧ (count = count' → proof = proof'))
  | .opening _ _ count proof, .check _ _ _ _ count' proof' =>
      decide (count = count' → proof = proof')
  | .check _ _ _ _ count proof, .opening _ _ count' proof' =>
      decide (count = count' → proof = proof')
  | .check _ digest _ _ count proof, .check _ digest' _ _ count' proof' =>
      decide (digest = digest' ∧ (count = count' → proof = proof'))

/-- Whether a form is a request of a line: its sealed name is the line's. -/
def ofLine (line : Commitment) : CommitForm V → Bool
  | .commit name .. => decide (name = line.name)
  | .opening .. => true
  | .check name .. => decide (name = line.name)

/-- The key of the request of a line that has a form. -/
def keyOf (line : Commitment) : CommitForm V → Key
  | .commit .. => line.commit
  | .opening .. => line.opening
  | .check .. => line.check

variable (M : Model V)

/-- The member's inputs, from the request's operand. -/
def args : (form : CommitForm V) → M.Val form.operand → HList M.Val form.ins
  | .commit .., (key, data, blinding, _) => .cons key (.cons data (.cons blinding .nil))
  | .opening .., (key, state, positions, _) => .cons key (.cons state (.cons positions .nil))
  | .check .., (key, digest, positions, rows, proof, _) =>
      .cons key (.cons digest (.cons positions (.cons rows (.cons proof .nil))))

/-- **The request's reply, from the member's output**: the output as it is; for a `check`, the
unit where the member gives `true`, and a stop with the reason `reject` at the request's
occurrence where it gives `false`. -/
def reply : (form : CommitForm V) → M.Val form.out → Occurrence → Except Stop (M.Val form.result)
  | .commit .., made, _ => .ok made
  | .opening .., proof, _ => .ok proof
  | .check .., true, _ => .ok ()
  | .check .., false, at_ => .error (.declared .reject at_)

end CommitForm

/-- **What a commit line may be**: the keys of the requests of all the lines are distinct, the
sealed names of the lines are distinct, and no line names a site of a key. -/
def checkCommitLines (declaration : Declaration) : Bool :=
  decide (declaration.commits.flatMap (fun line => [line.commit, line.opening, line.check])).Nodup &&
  decide (declaration.commits.map (·.name)).Nodup &&
  declaration.commits.all fun line => line.proverKey.isNone && line.verifierKey.isNone

end

end Zkc.Core
