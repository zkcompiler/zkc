module

public import QuodLibrary.Provers
import Demonstrandum.Publication.Services
import DemonstrandumTests.Support.Sources
import QuodLibraryTests.Transport.Programs

/-!
# What makes provers beside a catalogue, one part at a time

What the transport makes of the program that speaks is what is asked of it
(`QuodLibrary.Transport.lawful_proves`). Here one differs from it in one thing, and the part that
speaks of this thing is false of it:

- `alone`: it gives the program that speaks as the prover, which says a message to a verifier;
- `asks`: it stands beside the record of a unit that declares nothing, and its provers ask the hash
  of a line.

**A prover that a deployment makes** speaks to nobody, and it asks the services and what the program
that speaks asks (`Catalogue.alone_of_prover`, `Catalogue.asks_of_prover`): of a program that says a
message and draws a sample, the hash of the line and the sample.

**The list and the catalogue make provers and verifiers at the same uses** (`proves_iff`). With no
list, and with one that has a second version of the transport alone (`second`), the catalogue makes
verifiers where nothing makes provers.
-/

namespace QuodLibraryTests.Provers

open Quod.Datum Demonstrandum QuodLibrary

/-- What makes provers of a second version of the transport, as the first does. -/
@[expose] public def second : ProvingUnit where
  record := { Transport.record with name := ⟨Transport.record.name.key, 2⟩ }
  proves := Transport.provesAt
  lawful use capacity made makes :=
    have lawful := Transport.proving.lawful use capacity made makes
    ⟨lawful.alone, lawful.asks⟩

/-- A use of the transport with slots of a number of bytes. -/
def use (width : Nat) : UnitUse :=
  ⟨key% "line", Transport.record.name, [width], [.named key% "shake128"]⟩

/-- A program that takes a claim and a witness, draws a sample and says the witness. -/
def speaking : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .bool], Core.unit, [Core.sample.key, Core.send.key]⟩
  body := .mk [
    .op .bool Core.sample.key ⟨[], [.bool]⟩ [],
    .op Core.unit Core.send.key ⟨[], [.bool]⟩ [1]] 0

/-- The program, the decision beside it and the signature of the stage that they are of. -/
def speaker : Resolved := .mk speaking 0 [] [] [] []
def decision : Resolved := .mk Transport.Programs.decision 0 [] [] [] []
def signature : DescriptionSignature := DemonstrandumTests.Sources.rounds.signature

/-! ## What is asked of what makes a prover -/

example : (Transport.proves 1 1).Lawful Transport.record (use 1) 1 :=
  Transport.lawful_proves rfl one_ne_zero

/-- The transport, where it gives the program that speaks as the prover. -/
def bare : Proves := { Transport.proves 1 1 with prover := fun _ _ _ _ _ _ speaker => some speaker }

example : ¬ bare.Lawful Transport.record (use 1) 1 := fun lawful =>
  absurd (lawful.alone .none [] [] 0 signature decision speaker _ rfl Core.send.key
    (by decide +kernel)) (by decide +kernel)

example : ¬ (Transport.proves 1 1).Lawful Clear.record ⟨key% "line", Clear.record.name, [], []⟩ 1 :=
  fun lawful => by
    rcases lawful.asks .none [] [] 0 signature decision speaker _ rfl (Transport.hash 1 1).key
      (by decide +kernel) with ⟨_, declares, own⟩ | ⟨_, none, _⟩ | spoken
    · cases declares
      cases own
    · cases none
    · exact absurd spoken (by decide +kernel)

/-! ## A prover that a deployment makes -/

/-- A deployment over a line and nothing beside, with slots of one byte. -/
def choices : DeploymentChoices := ⟨0, .line [7] (use 1), [], []⟩

/-- What a list of what makes provers gives there of the program that speaks, at blocks of one
coin. -/
def proverBeside (provers : Provers) : Option Resolved :=
  catalogue.prover provers choices 1 signature decision speaker

example : (proverBeside provers).map (·.signature.interface.keys) =
    some [(Transport.hash 1 1).key, Core.sample.key] := by decide +kernel

example {made : Resolved} (makes : proverBeside provers = some made) : made.alone = true :=
  Catalogue.alone_of_prover makes

/-- It asks the services, and beside them what the program that speaks asks: nothing is committed
to. -/
example {v : Vocabulary} {a : Assembly v} (means : catalogue.assembly choices 1 = some ⟨v, a⟩)
    {made : Resolved} (makes : proverBeside provers = some made) :
    ∀ key ∈ made.signature.interface.keys,
      key ∈ a.model.ideals.flatMap (·.provides) ∨ key ∈ speaker.signature.interface.keys := by
  intro key asked
  rcases Catalogue.asks_of_prover provers_beside means makes key asked with
    served | ⟨_, commits, _, inside, _⟩ | spoken
  · exact .inl served
  · cases commits
    cases inside
  · exact .inr spoken

/-! ## The list beside the catalogue -/

-- With no list, and with one that has another version of the transport, no prover is made.
example : [provers, [], [second], [second, Transport.proving]].map (fun provers =>
    (proverBeside provers).isSome) = [true, false, false, true] := by decide +kernel

/-- Whether a list makes provers at a use where the library's catalogue makes verifiers, and not
where it makes none. -/
def agrees (provers : Provers) (use : UnitUse) : Bool :=
  (provers.place 1 use).isSome == ((catalogue.place 1 use).bind (·.wraps)).isSome

example (use : UnitUse) : agrees provers use = true := beq_iff_eq.mpr (proves_iff use 1)

example : [[], [second]].map (agrees · (use 1)) = [false, false] := by decide +kernel

-- Both take the use at one byte and at two, and neither at none.
example : [1, 2, 0].map (fun width => (provers.place 1 (use width)).isSome) =
    [true, true, false] := by decide +kernel

/-- The second version is no unit of the catalogue. -/
example : ¬ Provers.Beside [second] catalogue := fun beside =>
  absurd (congrArg Option.isSome (beside second List.mem_cons_self)) (by decide +kernel)

end QuodLibraryTests.Provers
