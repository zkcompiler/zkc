module

public import Demonstrandum.Source.Hearing
public import Quod.Description.Typing

/-!
# The descriptions that the hearing covers

The hearing of a description ends with no transcript at a step that its verifier cannot
hear. Whether this can happen is read off the description by a Boolean recursion of the same
shape as the walk, with one mark for each value of the joint environment: whether the hearer
knows it (`hearable`). It reads no type, no code and no message, so it is the same for every
reader of messages. A description is in the class (`Supported`) where every description of its
linked tree is typed jointly and fits where it is linked, and its public verifier, knowing the
claim, can hear it.

`Supported` reaches the joint typing of descriptions (`Quod.Description.Typing`) and the check
of code in hand, and no projection: the check of a linked description
(`ResolvedDescription.checked`) also checks the programs that projection gives, which is a
statement about the class (`coverage`) and not part of it.

The ends of a hearing are read by `Settled`: every end is a transcript or a rejection, so the
hearing never ends outside the class.

SKELETON: real. Owed, below: that the hearing of a supported description at a claim of its
type is settled, and that a supported description projects for every group of roles and for
the decision with each program checked.
-/

namespace Demonstrandum.Source

open Quod.Datum

@[expose] public section

/-! ## The class -/

/-- For each value of the joint environment, the latest first, whether the hearer knows it. -/
abbrev Marks := List Bool

mutual

/-- The marks after a step, or none where the step is outside the class. `child` says, of a
protocol slot, the roles that the hearer plays and whether the claim is known, whether the
linked child is in the class there. -/
def Step.hearable (hearer : Nat → Bool) (child : Nat → (Nat → Bool) → Bool → Bool) :
    Step → Marks → Option Marks
  | .own role _, marks => if hearer role then none else some (false :: marks)
  | .perform role _ _ _ _, marks => if hearer role then none else some (false :: marks)
  | .shared _, marks => some (false :: marks)
  | .send sender _ _, marks => if hearer sender then none else some (true :: marks)
  | .sendTo sender receiver _ _, marks =>
    if hearer sender || hearer receiver then none else some (false :: marks)
  | .sendOracle sender _ _ _, marks => if hearer sender then none else some (true :: marks)
  | .coin verifier _, marks => if hearer verifier then some (true :: marks) else none
  | .tell _ _ _, marks => some marks
  | .branch roles form subject results arms, marks =>
    match roles with
    | .roles members =>
      if members.any hearer then none else some (List.replicate results.length false ++ marks)
    | .everyone =>
      if marks[subject]?.getD false && Protocol.hearableArms hearer child form.binds arms marks
      then some (List.replicate results.length false ++ marks) else none
  | .loop _ carried over (.mk steps _), marks =>
    (Step.hearables hearer child steps
        (List.replicate carried.length false ++
          (over.map fun position => marks[position]?.getD false).reverse ++ marks)).map
      fun _ => true :: List.replicate carried.length false ++ marks
  | .invoke protocol _ players claim _ _ results _, marks =>
    if child protocol (fun role => (players[role]?).any hearer) (marks[claim]?.getD false)
    then some (List.replicate results.length false ++ false :: true :: marks) else none
termination_by structural step => step

/-- The marks after steps in order, or none where a step is outside the class. -/
def Step.hearables (hearer : Nat → Bool) (child : Nat → (Nat → Bool) → Bool → Bool) :
    List Step → Marks → Option Marks
  | [], marks => some marks
  | step :: rest, marks =>
    (Step.hearable hearer child step marks).bind (Step.hearables hearer child rest)
termination_by structural steps => steps

/-- Whether every arm of a branch is in the class, each with what it binds known. -/
def Protocol.hearableArms (hearer : Nat → Bool) (child : Nat → (Nat → Bool) → Bool → Bool)
    (payload : Nat) : List Protocol → Marks → Bool
  | [], _ => true
  | .mk steps _ :: rest, marks =>
    (Step.hearables hearer child steps (List.replicate payload true ++ marks)).isSome &&
      Protocol.hearableArms hearer child payload rest marks
termination_by structural arms => arms

end

mutual

/-- Whether a linked description is in the class at the roles that the hearer plays, with its
claim known or not: its body is, and so is every linked child where the body calls it. -/
def hearable : ResolvedDescription → (Nat → Bool) → Bool → Bool
  | .mk d _ _ _ _ _ protocols => fun hearer claimKnown =>
    match d.body with
    | .mk steps _ =>
      (Step.hearables hearer (fun index => (hearables protocols)[index]?.getD fun _ _ => false)
        steps (List.replicate d.signature.roles.length false ++ [claimKnown])).isSome

/-- Whether each linked child is in the class, at the roles that the hearer plays and with
its claim known or not. -/
def hearables : List (ResolvedDescription × List Size) → List ((Nat → Bool) → Bool → Bool)
  | [] => []
  | (child, _) :: rest => hearable child :: hearables rest

end

mutual

/-- Whether a linked description is checked jointly: as `ResolvedDescription.checked`, with
the joint typing of each description of the tree (`Description.typed`) in the place of its
check, which also checks the programs that projection gives. The vocabulary holds the
description's, the description is typed, its instance fits, and what fills its slots and
packages is checked code. -/
def typedTree (v : Vocabulary) : ResolvedDescription → Bool
  | .mk d n families bindings slots packages protocols =>
    v.holds d.vocabulary && passed d.typed &&
    d.fits v n families bindings slots packages protocols &&
    checkedAll v false slots && checkedPackages v false packages && typedTrees v protocols

/-- Whether every linked child is checked jointly. -/
def typedTrees (v : Vocabulary) : List (ResolvedDescription × List Size) → Bool
  | [] => true
  | (child, _) :: rest => typedTree v child && typedTrees v rest

end

/-- The class of a linked description: it is checked jointly, and the roles of its public
verifier, knowing the claim, can hear it. -/
def Supported (v : Vocabulary) (root : ResolvedDescription) : Prop :=
  typedTree v root = true ∧ hearable root (verifiersOf root) true = true

instance (v : Vocabulary) (root : ResolvedDescription) : Decidable (Supported v root) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-! ## The ends of a hearing -/

/-- Every end of a hearing is a transcript or a rejection: none is outside the class. -/
def Settled {Message CoinType : Type} {Coin : CoinType → Type} {Transcript : Type} :
    Hearing Message CoinType Coin (Option Transcript) → Prop
  | .done transcript => transcript.isSome
  | .reject => True
  | .hear next => ∀ message, Settled (next message)
  | .coin _ next => ∀ value, Settled (next value)


/-! ## Owed -/

set_option warn.sorry false in
/-- On the class, at all its naturals and a claim of the claim's type, the hearing of the public
verifier never ends outside the class, whatever reads its messages.

HOLE(source.settled): the induction over the steps with the invariant that every position
that `hearable` marks known holds a value of its type: a heard value is read at its type, a
coin type is positive by form at every natural, a subject selects an arm in range, and every
linked child is in the class at the roles that the hearer plays there. -/
theorem settled_of_supported {v : Vocabulary} {I : Interpretation v} {Message : Type}
    (read : Reader I Message) {root : ResolvedDescription} {sizes : List Nat}
    (supported : Supported v root) (sized : sizes.length = naturalsOf root)
    (claim : El I.carrier (claimType root sizes)) :
    Settled (publicHearing I read root sizes (encode I.carrier _ claim)) := by
  sorry

set_option warn.sorry false in
/-- On the class, projection gives the program of every group of roles, and the decision, and
each passes the ordinary check of code.

HOLE(source.coverage): that the projection of a jointly typed description succeeds and gives
code that checks: an induction over the steps relating the joint context of the typing to
the scope of each group's program and of the decision. -/
theorem coverage {v : Vocabulary} {root : ResolvedDescription} (supported : Supported v root) :
    (∀ group : List Nat, (∀ role ∈ group, role < root.source.signature.roles.length) →
      (root.program? v (.live group)).isSome = true) ∧
    (root.program? v .decide).isSome = true := by
  sorry

end

end Demonstrandum.Source
