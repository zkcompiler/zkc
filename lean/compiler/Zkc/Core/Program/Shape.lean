module

public import Zkc.Core.Program.Record
public import Zkc.Core.Program.Located

@[expose] public section

/-!
The kinds of events and the shape of a protocol.

A value flows between roles, or the world gives one. The shape of a protocol is its events by
key, with its loops, choices, applications, blocks, guards and attempts kept; it is computed
once, from the term, and its events, through applications, are what deployment reads.
-/

namespace Zkc.Core

/-- A value flows between roles: one role gives it and others get it. -/
inductive FlowKind where
  /-- A message. -/
  | message
  /-- The rows of a query: the opener gives them and the reader gets them. -/
  | rows
  /-- An opening. -/
  | opening
deriving DecidableEq, Repr

/-- The world gives a value to one role, and to those that hear it. -/
inductive GivenKind (V : Vocabulary) where
  /-- A coin of a law: a draw when some role hears it, a sample when nobody does. -/
  | coin (law : V.LawKey)
  /-- A request to a service. -/
  | request (service : Key)
deriving DecidableEq

/-- Where a role asks what it owns when its private coins are asked afresh under `frame`: a
coin that nobody hears, under the frame; a coin that some role hears and a request to a
service, which every asker asks at one occurrence, where it was. The retry of an attempt and
the numbering of attempts both place an effect by this. -/
def GivenKind.occurrenceUnder {V : Vocabulary} (frame : Frame) :
    GivenKind V → List Role → Occurrence → Occurrence
  | .coin _, [], at_ => at_.under frame
  | _, _, at_ => at_


/-! ## The shape of a protocol -/

/-- Who takes part in an event, and how. -/
inductive EventClass (V : Vocabulary) where
  | flow (kind : FlowKind) (giver : Role) (getters : List Role)
  | given (kind : GivenKind V) (owner : Role) (hearers : List Role)
deriving DecidableEq

/-- A role's part of an event, naming its peers. -/
inductive Part (V : Vocabulary) where
  | give (kind : FlowKind) (getters : List Role)
  | get (kind : FlowKind) (giver : Role)
  | own (kind : GivenKind V) (hearers : List Role)
  | hear (kind : GivenKind V) (owner : Role)
deriving DecidableEq

mutual
  /-- The events of a protocol by key, with their kinds, roles and types; loops, choices,
  applications and blocks are kept. It is computed once, from the term. -/
  inductive Shape (V : Vocabulary) where
    | nil
    | event (key : Key) (cls : EventClass V) (ins : List V.Ty) (τ : V.Ty) (rest : Shape V)
    | choice (key : Key) (participants : Holders) (arms : Shapes V) (rest : Shape V)
    | loop (key : Key) (participants : Holders) (body : Shape V) (rest : Shape V)
    | apply (key : Key) (callee : Key) (roles : List Role) (inner : Shape V) (rest : Shape V)
    | block (key : Key) (number : Nat) (body : Shape V) (rest : Shape V)
    | guard (key : Key) (who : Holders) (why : Reason) (rest : Shape V)
    | attempt (key : Key) (owner : Holders) (body : Shape V) (rest : Shape V)
  inductive Shapes (V : Vocabulary) where
    | nil
    | cons (arm : Shape V) (rest : Shapes V)
end

/-- Whether an event has a field in the record of a run: a coin that nobody hears has
none. -/
def EventClass.recorded {V : Vocabulary} : EventClass V → Bool
  | .flow .. => true
  | .given (.coin ..) _ [] => false
  | .given (.coin ..) _ (_ :: _) => true
  | .given (.request _) _ _ => true

mutual
  /-- The record of a run: a field per event, an option per field of an arm, a collection
  per field of a loop, the callee's record for an application, the body's record for a
  block. -/
  def Shape.fields {V : Vocabulary} : Shape V → Fields V
    | .nil => .nil
    | .event key cls _ τ rest =>
        if cls.recorded then .cons (.key key) (.val τ) rest.fields else rest.fields
    | .choice _ _ arms rest => arms.fields.append rest.fields
    | .loop _ _ body rest => (body.fields.map .many).append rest.fields
    | .apply key _ _ inner rest => .cons (.key key) (.record inner.fields) rest.fields
    | .block key number body rest => .cons (.step key number) (.record body.fields) rest.fields
    | .guard _ _ _ rest => rest.fields
    | .attempt _ _ body rest => body.fields.append rest.fields
  def Shapes.fields {V : Vocabulary} : Shapes V → Fields V
    | .nil => .nil
    | .cons arm rest => (arm.fields.map .opt).append rest.fields
end

/-- An event of a shape: its site, its class, the types of its operands and its type. -/
structure ShapeEvent (V : Vocabulary) where
  site : Site
  cls : EventClass V
  ins : List V.Ty
  τ : V.Ty

/-- The class of an event, with every role that takes part renamed. -/
def EventClass.rename {V : Vocabulary} (ρ : Role → Role) : EventClass V → EventClass V
  | .flow kind giver getters => .flow kind (ρ giver) (getters.map ρ)
  | .given kind owner hearers => .given kind (ρ owner) (hearers.map ρ)

mutual
  /-- The events of a shape in order, through its applications: each with its site (the keys
  of the applications that reach it, then its key), its class with the roles renamed by
  `rename` (the roles of a callee by the application's roles), and its type. Who proves, the
  heard coins, what deployment decides and the clauses that it makes read this list. -/
  def Shape.events {V : Vocabulary} (through : List Key) (rename : Role → Role) :
      Shape V → List (ShapeEvent V)
    | .nil => []
    | .event key cls ins τ rest =>
        ⟨⟨through, key⟩, cls.rename rename, ins, τ⟩ :: Shape.events through rename rest
    | .choice _ _ arms rest => Shapes.events through rename arms ++ Shape.events through rename rest
    | .loop _ _ body rest => Shape.events through rename body ++ Shape.events through rename rest
    | .apply key _ roles inner rest =>
        Shape.events (through ++ [key]) (fun j => rename ((RoleMap.ofRoles roles).to j)) inner ++
          Shape.events through rename rest
    | .block _ _ body rest => Shape.events through rename body ++ Shape.events through rename rest
    | .guard _ _ _ rest => Shape.events through rename rest
    | .attempt _ _ body rest => Shape.events through rename body ++ Shape.events through rename rest
  def Shapes.events {V : Vocabulary} (through : List Key) (rename : Role → Role) :
      Shapes V → List (ShapeEvent V)
    | .nil => []
    | .cons arm rest => Shape.events through rename arm ++ Shapes.events through rename rest
end

mutual
  /-- **Who may abort, and where an attempt may be.** Whether, in a shape, every guard of the
  reason `abort` inside an attempt is performed by the owner of that attempt alone, of every
  attempt around it, and no attempt is inside an attempt at its own site; through an
  application that is inside an attempt, the callee's roles renamed as its events are.
  `around` is the sites and the owners of the attempts around. An application outside every
  attempt is not entered: its callee is a protocol of its own, which meets the condition by
  itself, and nothing of the caller is around it. So the check of a definition reads its own
  body and what its attempts hold, and not every callee below it again.

  The reason `abort` is the report of the role whose attempt may be made again. Another role
  that stops with it in that body stops while the owner goes on; and an attempt inside one at
  the same site would be closed with it, since an attempt is closed by its site
  (`Numbering.onRole`, `Program.retry`). -/
  def Shape.attemptsOwned {V : Vocabulary} (rename : Role → Role) (through : List Key)
      (around : List (Site × Holders)) : Shape V → Bool
    | .nil => true
    | .event _ _ _ _ rest => Shape.attemptsOwned rename through around rest
    | .choice _ _ arms rest =>
        Shapes.attemptsOwned rename through around arms &&
          Shape.attemptsOwned rename through around rest
    | .loop _ _ body rest =>
        Shape.attemptsOwned rename through around body &&
          Shape.attemptsOwned rename through around rest
    | .apply key _ roles inner rest =>
        (around.isEmpty ||
          Shape.attemptsOwned (fun j => rename ((RoleMap.ofRoles roles).to j)) (through ++ [key]) around
            inner) &&
          Shape.attemptsOwned rename through around rest
    | .block _ _ body rest =>
        Shape.attemptsOwned rename through around body &&
          Shape.attemptsOwned rename through around rest
    | .guard _ who why rest =>
        (decide (why ≠ .abort) || around.all fun open_ => decide (who.map rename = open_.2)) &&
          Shape.attemptsOwned rename through around rest
    | .attempt key owner body rest =>
        !(around.any fun open_ => decide (open_.1 = ⟨through, key⟩)) &&
          Shape.attemptsOwned rename through ((⟨through, key⟩, owner.map rename) :: around)
            body &&
          Shape.attemptsOwned rename through around rest
  def Shapes.attemptsOwned {V : Vocabulary} (rename : Role → Role) (through : List Key)
      (around : List (Site × Holders)) : Shapes V → Bool
    | .nil => true
    | .cons arm rest =>
        Shape.attemptsOwned rename through around arm &&
          Shapes.attemptsOwned rename through around rest
end

/-- Whether a shape is straight: it has no choice and no loop, so its events are a list in
one order, each at most once in a run. -/
def Shape.isStraightLine {V : Vocabulary} : Shape V → Bool
  | .nil => true
  | .event _ _ _ _ rest => rest.isStraightLine
  | .choice _ _ _ _ => false
  | .loop _ _ _ _ => false
  | .apply _ _ _ inner rest => inner.isStraightLine && rest.isStraightLine
  | .block _ _ body rest => body.isStraightLine && rest.isStraightLine
  | .guard _ _ _ rest => rest.isStraightLine
  | .attempt _ _ body rest => body.isStraightLine && rest.isStraightLine

end Zkc.Core
