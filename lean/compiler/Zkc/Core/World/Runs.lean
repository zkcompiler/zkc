module

public import Zkc.Core.World.Network
public import Zkc.Core.Process.Each

@[expose] public section

/-!
Runs: of a protocol against what the world gives, and of one role alone.

A property of a protocol on every path names the replies of its paths: `Source.Replies` (a
coin that a role hears is any value that its law allows, and every other given value is a
source's answer) and `Source.Gives` (every given value is the source's, the replies of a run
against it). `Lawful` is that each of the source's answers is one that the world may give,
on every path of its replies. A run against a source is the only one (`GRun.unique`).
-/

namespace Zkc.Core

section
variable {V : Vocabulary} (M : Model V)

/-- How a run of a protocol ends. -/
inductive GEnd (A : Type) where
  | returned (a : A)
  | stopped (who : List Role) (why : Stop)

/-- An event of a run of a protocol: a value that flows, or what the world gives, with its
occurrence, its type and its value. -/
inductive Event where
  | flow (kind : FlowKind) (giver : Role) (getters : List Role) (at_ : Occurrence) (τ : V.Ty)
      (value : M.Val τ)
  | given (kind : GivenKind V) (owner : Role) (hearers : List Role) (at_ : Occurrence)
      (τ : V.Ty) (value : M.Val τ)

/-- What was sent in a run, in order. -/
def Event.sent : List (Event M) → List (Sent M)
  | [] => []
  | .flow kind giver getters at_ τ value :: rest =>
      ⟨giver, kind, getters, at_, τ, value⟩ :: Event.sent rest
  | .given .. :: rest => Event.sent rest

/-- A run of a protocol against what the world gives, with its events in order. -/
inductive GRun (source : Source M) {A : Type} :
    Protocol M A → List (Event M) → GEnd A → Prop where
  | done {a} : GRun source (.done a) [] (.returned a)
  | halt {who why} : GRun source (.halt (who, why)) [] (.stopped who why)
  | flow {kind giver getters at_ τ x} {k : Unit → Protocol M A} {events e} :
      GRun source (k ()) events e →
      GRun source (.call (.flow kind giver getters at_ τ x) k)
        (.flow kind giver getters at_ τ x :: events) e
  | given {kind owner hearers at_ ins payload τ v} {k : M.Val τ → Protocol M A} {events e} :
      source at_ τ = some v → GRun source (k v) events e →
      GRun source (.call (.given kind owner hearers at_ ins payload τ) k)
        (.given kind owner hearers at_ τ v :: events) e

/-- A run of a protocol against what the world gives. -/
def GExec (source : Source M) {A : Type} (p : Protocol M A) (e : GEnd A) : Prop :=
  ∃ events, GRun M source p events e

/-- **The replies of a world whose private answers are a source's**: at a coin that a role
hears, any value that its law allows; at every other value that the world gives, the source's
answer. -/
def Source.Replies (source : Source M) : (op : GOp M) → (GSig M).Reply op → Prop
  | .flow .., _ => True
  | .given (.coin law) _ (_ :: _) _ ins payload τ, v => Allows M (.coin law) ins payload τ v
  | .given _ _ _ at_ _ _ τ, v => source at_ τ = some v

/-- **The replies of a world whose every answer is a source's**: at every value that the
world gives, the source's answer. What a run against the source is a path of. -/
def Source.Gives (source : Source M) : (op : GOp M) → (GSig M).Reply op → Prop
  | .flow .., _ => True
  | .given _ _ _ at_ _ _ τ, v => source at_ τ = some v

/-- What the source gives at an event is what the world may give there. -/
def Source.Allowed (source : Source M) : GOp M → Prop
  | .flow .. => True
  | .given kind _ _ at_ ins payload τ => ∀ v, source at_ τ = some v → Allows M kind ins payload τ v

/-- Every answer that the source gives along a run of the protocol is one that the world may
give there: on every path of the source's replies, at each event. -/
def Lawful (source : Source M) {A : Type} (p : Protocol M A) : Prop :=
  p.Each (Source.Gives M source) (Source.Allowed M source) (fun _ => True) (fun _ => True)

/-- At a value that the world gives: each answer of the source is one that the world may give
there, and the rest is lawful after it. -/
theorem Lawful.given_iff (source : Source M) {A : Type} {kind : GivenKind V} {owner : Role}
    {hearers : List Role} {at_ : Occurrence} {ins : List V.Ty} {payload : HList M.Val ins}
    {τ : V.Ty} {k : M.Val τ → Protocol M A} :
    Lawful M source (.call (.given kind owner hearers at_ ins payload τ) k) ↔
      ∀ v, source at_ τ = some v → Allows M kind ins payload τ v ∧ Lawful M source (k v) :=
  ⟨fun lawful v given => ⟨lawful.1 v given, lawful.2 v given⟩,
    fun each => ⟨fun v given => (each v given).1, fun v given => (each v given).2⟩⟩

/-- **A run of a protocol against a source is the only one**: the source is a function, so
the events and the end of two runs of one process are the same. -/
theorem GRun.unique {source : Source M} {A : Type} :
    ∀ {p : Protocol M A} {events events' : List (Event M)} {e e' : GEnd A},
      GRun M source p events e → GRun M source p events' e' → events = events' ∧ e = e'
  | _, _, _, _, _, .done, .done => ⟨rfl, rfl⟩
  | _, _, _, _, _, .halt, .halt => ⟨rfl, rfl⟩
  | _, _, _, _, _, .flow first, .flow second => by
      obtain ⟨same, ends⟩ := GRun.unique first second
      exact ⟨by rw [same], ends⟩
  | _, _, _, _, _, .given answered first, .given answered' second => by
      cases answered.symm.trans answered'
      obtain ⟨same, ends⟩ := GRun.unique first second
      exact ⟨by rw [same], ends⟩

/-- Two events at the same occurrence, alike but for their values, which differ. -/
def Event.Diverge : Event M → Event M → Prop
  | .flow kind giver getters at_ τ x, .flow kind' giver' getters' at' τ' x' =>
      kind = kind' ∧ giver = giver' ∧ getters = getters' ∧ at_ = at' ∧
        ∃ h : τ = τ', cast (congrArg M.Val h) x ≠ x'
  | .given kind owner hearers at_ τ x, .given kind' owner' hearers' at' τ' x' =>
      kind = kind' ∧ owner = owner' ∧ hearers = hearers' ∧ at_ = at' ∧
        ∃ h : τ = τ', cast (congrArg M.Val h) x ≠ x'
  | _, _ => False

/-- Two runs, as their events in order, fork: an equal prefix, then two events at the same
occurrence with different values. -/
def Fork (first second : List (Event M)) : Prop :=
  ∃ before x y rest₁ rest₂, first = before ++ x :: rest₁ ∧ second = before ++ y :: rest₂ ∧
    Event.Diverge M x y

/-- The network has ended as the protocol's run did: where the run returned, every role has
returned its part; where it stopped, the roles that stop have stopped with its reason. -/
def Ended {A : Type} {B : Role → Type} (post : ∀ r, A → B r → Prop)
    (net : Net M (fun _ => Stop) B) : GEnd A → Prop
  | .returned a => ∀ r, ∃ b, net r = .done b ∧ post r a b
  | .stopped who why => ∀ r, r ∈ who → net r = .halt why

/-- How the run of one role ends. -/
inductive Ending (B H : Type) where
  | returned (b : B)
  | stopped (payload : H)
  /-- It waits for a message that nothing below it gives. -/
  | blocked (at_ : Occurrence)

/-- The run of one role alone: the world gives it coins, what it gives goes out, and nothing
gives it a message. What answers its other effects (its lines) is above this, in the process. The beginning of an attempt is answered `0`. The
record is what the role did, in order. -/
inductive Alone (source : Source M) (r : Role) {H B : Type} :
    Process (RSig M) H B → List (Happened M) → Ending B H → Prop where
  | done {b} : Alone source r (.done b) [] (.returned b)
  | halt {payload} : Alone source r (.halt payload) [] (.stopped payload)
  | give {kind getters at_ τ x} {k : Unit → Process (RSig M) H B} {record e} :
      Alone source r (k ()) record e →
      Alone source r (.call (.give kind getters at_ τ x) k)
        (.gave r kind getters at_ τ x :: record) e
  | waits {kind giver at_ τ} {k : M.Val τ → Process (RSig M) H B} :
      Alone source r (.call (.get kind giver at_ τ) k) [] (.blocked at_)
  | own {kind hearers at_ ins payload τ v} {k : M.Val τ → Process (RSig M) H B} {record e} :
      source at_ τ = some v → Alone source r (k v) record e →
      Alone source r (.call (.own kind hearers at_ ins payload τ) k)
        (.owned r kind at_ τ v :: record) e
  | hear {kind owner at_ τ v} {k : M.Val τ → Process (RSig M) H B} {record e} :
      source at_ τ = some v → Alone source r (k v) record e →
      Alone source r (.call (.hear kind owner at_ τ) k) (.heard r kind owner at_ τ v :: record) e
  | begin {at_} {k : Nat → Process (RSig M) H B} {record e} :
      Alone source r (k 0) record e →
      Alone source r (.call (.begin at_) k) (.began r at_ :: record) e
  | settle {at_} {k : Unit → Process (RSig M) H B} {record e} :
      Alone source r (k ()) record e →
      Alone source r (.call (.settle at_) k) (.settled r at_ :: record) e

/-- A legal prefix of a run of one role alone: what the role did so far, by the same steps as
`Alone`, stopping anywhere. -/
inductive AlonePrefix (source : Source M) (r : Role) {H B : Type} :
    Process (RSig M) H B → List (Happened M) → Prop where
  | start {p} : AlonePrefix source r p []
  | give {kind getters at_ τ x} {k : Unit → Process (RSig M) H B} {record} :
      AlonePrefix source r (k ()) record →
      AlonePrefix source r (.call (.give kind getters at_ τ x) k)
        (.gave r kind getters at_ τ x :: record)
  | own {kind hearers at_ ins payload τ v} {k : M.Val τ → Process (RSig M) H B} {record} :
      source at_ τ = some v → AlonePrefix source r (k v) record →
      AlonePrefix source r (.call (.own kind hearers at_ ins payload τ) k)
        (.owned r kind at_ τ v :: record)
  | hear {kind owner at_ τ v} {k : M.Val τ → Process (RSig M) H B} {record} :
      source at_ τ = some v → AlonePrefix source r (k v) record →
      AlonePrefix source r (.call (.hear kind owner at_ τ) k) (.heard r kind owner at_ τ v :: record)
  | begin {at_} {k : Nat → Process (RSig M) H B} {record} :
      AlonePrefix source r (k 0) record →
      AlonePrefix source r (.call (.begin at_) k) (.began r at_ :: record)
  | settle {at_} {k : Unit → Process (RSig M) H B} {record} :
      AlonePrefix source r (k ()) record →
      AlonePrefix source r (.call (.settle at_) k) (.settled r at_ :: record)

end

/-! ## A run alone, through sequencing, recovery and a change of stops -/

section
variable {V : Vocabulary} {M : Model V} {source : Source M} {r : Role}

/-- A run alone of a sequence: a returning run of the first part, then a run of the rest. -/
theorem Alone.bind {H A B : Type} {p : Process (RSig M) H A} {f : A → Process (RSig M) H B}
    {a : A} {first rest : List (Happened M)} {e : Ending B H}
    (h : Alone M source r p first (.returned a)) (next : Alone M source r (f a) rest e) :
    Alone M source r (p.bind f) (first ++ rest) e := by
  generalize ended : Ending.returned a = end_ at h
  induction h with
  | done => cases ended; exact next
  | halt => cases ended
  | waits => cases ended
  | give _ ih => exact .give (ih ended)
  | own from_ _ ih => exact .own from_ (ih ended)
  | hear from_ _ ih => exact .hear from_ (ih ended)
  | «begin» _ ih => exact .begin (ih ended)
  | settle _ ih => exact .settle (ih ended)

/-- A returning run alone, under a map of the results. -/
theorem Alone.map {H A B : Type} {p : Process (RSig M) H A} {f : A → B} {a : A}
    {record : List (Happened M)} (h : Alone M source r p record (.returned a)) :
    Alone M source r (p.map f) record (.returned (f a)) := by
  rw [Process.map_eq_bind, ← List.append_nil record]
  exact h.bind .done

/-- A returning run alone, under a change of the stops. -/
theorem Alone.mapHalt {H H' A : Type} {p : Process (RSig M) H A} {g : H → H'} {a : A}
    {record : List (Happened M)} (h : Alone M source r p record (.returned a)) :
    Alone M source r (p.mapHalt g) record (.returned a) := by
  generalize ended : Ending.returned a = end_ at h
  induction h with
  | done => cases ended; exact .done
  | halt => cases ended
  | waits => cases ended
  | give _ ih => exact .give (ih ended)
  | own from_ _ ih => exact .own from_ (ih ended)
  | hear from_ _ ih => exact .hear from_ (ih ended)
  | «begin» _ ih => exact .begin (ih ended)
  | settle _ ih => exact .settle (ih ended)

theorem Alone.recover_returned {H H' A : Type} {p : Process (RSig M) H A}
    {f : H → Process (RSig M) H' A} {record : List (Happened M)} {b : A}
    (h : Alone M source r p record (.returned b)) :
    Alone M source r (p.recover f) record (.returned b) := by
  generalize e : Ending.returned b = end_ at h
  induction h with
  | done => cases e; exact .done
  | halt => cases e
  | waits => cases e
  | give _ ih => exact .give (ih e)
  | own from_ _ ih => exact .own from_ (ih e)
  | hear from_ _ ih => exact .hear from_ (ih e)
  | «begin» _ ih => exact .begin (ih e)
  | settle _ ih => exact .settle (ih e)

theorem Alone.recover_stopped {H H' A : Type} {p : Process (RSig M) H A}
    {f : H → Process (RSig M) H' A} {why : H} {first rest : List (Happened M)}
    {e : Ending A H'} (h : Alone M source r p first (.stopped why))
    (next : Alone M source r (f why) rest e) :
    Alone M source r (p.recover f) (first ++ rest) e := by
  generalize e' : Ending.stopped why = end_ at h
  induction h with
  | done => cases e'
  | halt => cases e'; exact next
  | waits => cases e'
  | give _ ih => exact .give (ih e')
  | own from_ _ ih => exact .own from_ (ih e')
  | hear from_ _ ih => exact .hear from_ (ih e')
  | «begin» _ ih => exact .begin (ih e')
  | settle _ ih => exact .settle (ih e')

/-- A run alone that returns, under a change of the stops. -/
theorem Alone.of_mapHalt_returned {H H' A : Type} (f : H → H') :
    ∀ (p : Process (RSig M) H A) {record : List (Happened M)} {b : A},
      Alone M source r (p.mapHalt f) record (.returned b) →
      Alone M source r p record (.returned b)
  | .done _, _, _, h => by cases h; exact .done
  | .halt _, _, _, h => by cases h
  | .call (.give ..) k, _, _, h => by
      cases h with | give rest => exact .give (Alone.of_mapHalt_returned f (k ()) rest)
  | .call (.get ..) _, _, _, h => by cases h
  | .call (.own ..) k, _, _, h => by
      cases h with | own from_ rest => exact .own from_ (Alone.of_mapHalt_returned f (k _) rest)
  | .call (.hear ..) k, _, _, h => by
      cases h with | hear from_ rest => exact .hear from_ (Alone.of_mapHalt_returned f (k _) rest)
  | .call (.begin _) k, _, _, h => by
      cases h with | «begin» rest => exact .begin (Alone.of_mapHalt_returned f (k 0) rest)
  | .call (.settle _) k, _, _, h => by
      cases h with | settle rest => exact .settle (Alone.of_mapHalt_returned f (k ()) rest)

/-- A run alone that stops, under a change of the stops: the stop is the change of a stop of
the process. -/
theorem Alone.of_mapHalt_stopped {H H' A : Type} (f : H → H') :
    ∀ (p : Process (RSig M) H A) {record : List (Happened M)} {why' : H'},
      Alone M source r (p.mapHalt f) record (.stopped why') →
      ∃ why, f why = why' ∧ Alone M source r p record (.stopped why)
  | .done _, _, _, h => by cases h
  | .halt why, _, _, h => by cases h; exact ⟨why, rfl, .halt⟩
  | .call (.give ..) k, _, _, h => by
      cases h with
      | give rest =>
          obtain ⟨why, same, alone⟩ := Alone.of_mapHalt_stopped f (k ()) rest
          exact ⟨why, same, .give alone⟩
  | .call (.get ..) _, _, _, h => by cases h
  | .call (.own ..) k, _, _, h => by
      cases h with
      | own from_ rest =>
          obtain ⟨why, same, alone⟩ := Alone.of_mapHalt_stopped f (k _) rest
          exact ⟨why, same, .own from_ alone⟩
  | .call (.hear ..) k, _, _, h => by
      cases h with
      | hear from_ rest =>
          obtain ⟨why, same, alone⟩ := Alone.of_mapHalt_stopped f (k _) rest
          exact ⟨why, same, .hear from_ alone⟩
  | .call (.begin _) k, _, _, h => by
      cases h with
      | «begin» rest =>
          obtain ⟨why, same, alone⟩ := Alone.of_mapHalt_stopped f (k 0) rest
          exact ⟨why, same, .begin alone⟩
  | .call (.settle _) k, _, _, h => by
      cases h with
      | settle rest =>
          obtain ⟨why, same, alone⟩ := Alone.of_mapHalt_stopped f (k ()) rest
          exact ⟨why, same, .settle alone⟩

/-- A run alone that stops, of a process whose every stop meets a condition: its stop meets
it. -/
theorem Alone.stop_meets {H A : Type} {P : H → Prop} :
    ∀ {p : Process (RSig M) H A} {record : List (Happened M)} {why : H},
      p.Stops P → Alone M source r p record (.stopped why) → P why
  | .done _, _, _, _, h => by cases h
  | .halt _, _, _, stops, h => by cases h; exact stops
  | .call (.give ..) _, _, _, stops, h => by
      cases h with | give rest => exact Alone.stop_meets (stops () trivial) rest
  | .call (.get ..) _, _, _, _, h => by cases h
  | .call (.own ..) _, _, _, stops, h => by
      cases h with | own _ rest => exact Alone.stop_meets (stops _ trivial) rest
  | .call (.hear ..) _, _, _, stops, h => by
      cases h with | hear _ rest => exact Alone.stop_meets (stops _ trivial) rest
  | .call (.begin _) _, _, _, stops, h => by
      cases h with | «begin» rest => exact Alone.stop_meets (stops 0 trivial) rest
  | .call (.settle _) _, _, _, stops, h => by
      cases h with | settle rest => exact Alone.stop_meets (stops () trivial) rest

end

end Zkc.Core
