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
shape, request by request; the requests of one line are at one instance of its module: one
type of the digest, of the kept part and of the blinding, and one type of the proof at each
number of rows. The instance of a line is read from its requests (`CommitInstance.of`: the
first request that names a type gives it), and each request of the line is within it
(`CommitForm.within`). It is read from the requests and not from the module, which has a
member for each number of rows and so no one header that gives it.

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
deriving DecidableEq

/-- **The instance of a commitment module that the requests of a line are at**: the types of
the digest, of the kept part and of the blinding, each where a request names it, and the type
of the proof at each number of rows that a request names. -/
structure CommitInstance (V : Vocabulary) where
  digest : Option V.Ty
  state : Option V.Ty
  blinding : Option V.Ty
  proofs : List (Nat × V.Ty)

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

/-- **Whether a request is within an instance of its line's module**: each type that it names
of the digest, of the kept part and of the blinding is the instance's, and its proof's type is
the instance's at its number of rows. -/
def within (inst : CommitInstance V) : CommitForm V → Bool
  | .commit _ _ blinding digest state =>
      decide (inst.blinding = some blinding ∧ inst.digest = some digest ∧ inst.state = some state)
  | .opening state _ count proof =>
      decide (inst.state = some state ∧ inst.proofs.lookup count = some proof)
  | .check _ digest _ _ count proof =>
      decide (inst.digest = some digest ∧ inst.proofs.lookup count = some proof)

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

/-- **The instance that requests are at**: the first request that names a type gives it. -/
def _root_.Zkc.Core.CommitInstance.of : List (CommitForm V) → CommitInstance V
  | [] => ⟨none, none, none, []⟩
  | .commit _ _ blinding digest state :: rest =>
      { CommitInstance.of rest with
        digest := some digest, state := some state, blinding := some blinding }
  | .opening state _ count proof :: rest =>
      let more := CommitInstance.of rest
      { more with state := some state, proofs := (count, proof) :: more.proofs }
  | .check _ digest _ _ count proof :: rest =>
      let more := CommitInstance.of rest
      { more with digest := some digest, proofs := (count, proof) :: more.proofs }

/-- **The instance of each line among requests**, each request with its line. -/
def _root_.Zkc.Core.CommitInstance.ofLines (lines : List Commitment)
    (requested : List (Commitment × CommitForm V)) : List (Commitment × CommitInstance V) :=
  lines.map fun line =>
    (line, CommitInstance.of ((requested.filter fun asked => decide (asked.1 = line)).map (·.2)))

/-- **Whether a request of a line is within the line's instance**, among the instances of
lines: false where the line has none. -/
def withinLine (instances : List (Commitment × CommitInstance V)) (line : Commitment)
    (form : CommitForm V) : Bool :=
  instances.any fun entry => decide (entry.1 = line) && form.within entry.2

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
