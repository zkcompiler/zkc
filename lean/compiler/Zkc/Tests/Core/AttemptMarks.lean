import Zkc.Core.Projection.AtAttemptFacts
import Zkc.Tests.Core.Shapes
import Zkc.Core.Program.Conditions
import Zkc.Core.Meaning.Occurrences
import Zkc.Core.World.Retry
import Zkc.Core.Program.OccurrenceLemmas

/-!
The marks of an attempt, on typed protocols.

The first protocol is the attempt of `Shapes.lean`, as the only definition of a program of two
roles: the first role's attempt asks a service with the attempt's number and aborts unless the
answer is below the number; the second role takes no part. Its marked process begins the
attempt as an event, and at every number the request carries that number
(`number_reaches_request`); so does the owner's program (`number_reaches_owner`). Both roles are
projections of the marked process (`owner_projects`, `other_projects`), and resolved as written
it is the protocol's meaning (`resolved_as_written`). At a numbering of the attempt, the request
carries the attempt's number (`request_at`), the owner's process at the numbering is its
projection (`owner_at`) and so is the other role (`other_at`). What a retry puts under an
attempt's frame is no occurrence of the protocol as written (`framed_occurrence_new`).

The second protocol has the attempt in a loop of two iterations, with a private coin in its
body: the attempt begins twice in a run, at two occurrences of one site. At a numbering that
gives the two beginnings different numbers, each iteration's coin is under the frame of its own
number, in the protocol (`loop_at`, `loop_at_every_reply`) and in the owner's process
(`loop_owner_at`), and the
projections hold (`loop_owner_projects`, `loop_other_projects`). The retry that exists asks the
coins at those occurrences: on this program, where no attempt aborts, at the number `0` of both
(`loop_retry_draws`, `loop_numbering_draws`); and on a process written by hand whose first
attempt aborts below the number 2 and whose second aborts below 1, the retry draws at the
attempts `0, 1, 2` and `0, 1`, and the process at the numbering `2, 1` draws at the last of each
(`retry_draws`, `numbering_draws`).

The third protocol has a private coin of the owner before the attempt, one in its body and one
after its end. Only the one in the body is under the frame of the attempt's number: in the
protocol (`around_at`), in the owner's process (`around_owner_at`), and under the retry
(`around_retry_draws`). A resolution that did not close the body at its end would frame the
third coin.

At every numbering the first protocol has the three facts of the protocol as written (its
events are the shape's, in the shape's order, and no occurrence is asked twice:
`facts_at_a_number`), and the looped one, whose attempt begins twice, the two that do not need
a straight shape (`loop_facts_at_numbers`).
-/

namespace Zkc.Core.AttemptMarksTests
open Zkc.Core Zkc.Core.Shapes

unseal Zkc.Core.roleMeaning Zkc.Core.protocolMeaning Zkc.Core.protocolMarked

abbrev header : ProtocolHeader plain := ⟨⟨0⟩, 2, [], [nat [0]], shapeOf attempt⟩

def defs : Defs plain ⟨[], [header]⟩ :=
  .protocol header .nil attempt
    ⟨by simp [Within, ProtocolOp.Within, attempt, header],
     by decide,
     by simp [Enclosed, attempt],
     (Term.repeatedAddress_eq_none _).mp (by decide +kernel),
     rfl,
     by decide +kernel,
     by unfold Term.UsedOnce; decide +kernel,
     by unfold Term.UsedJointly; decide +kernel,
     by unfold Term.KeepsSeals; decide +kernel,
     by decide +kernel,
     (Term.rebound_eq_none _ _).mp (by decide +kernel)⟩
    .nil

def program : Typed plain := ⟨⟨[], [header]⟩, defs, by decide⟩

/-- **The number reaches the body, in the protocol's marked process**: the first effect is the
beginning of the first role's attempt, and at every number the body's request to the service
carries that number. -/
theorem number_reaches_request (n : Nat) :
    ∃ k k', protocolMarked plainModel program Member.head [] .nil =
        .call (.begin 0 ⟨[], ⟨1⟩⟩) k ∧
      k n = .call (.event (.given (.request ⟨9⟩) 0 [] ⟨[], ⟨2⟩⟩ [.nat] (.cons n .nil) .nat)) k' :=
  ⟨_, _, rfl, rfl⟩

/-- And in the owner's program: it begins the attempt, and at every number it asks the service
with that number. -/
theorem number_reaches_owner (n : Nat) :
    ∃ k k', roleMeaning plainModel program Member.head 0 [] .nil = .call (.begin ⟨[], ⟨1⟩⟩) k ∧
      k n = .call (.own (.request ⟨9⟩) [] ⟨[], ⟨2⟩⟩ [.nat] (.cons n .nil) .nat) k' :=
  ⟨_, _, rfl, rfl⟩

/-- **The projection theorem with marks, applied**: the owner's program is a projection of the
marked process, the two beginnings related at every number. -/
theorem owner_projects :
    MProj plainModel 0 (fun out mine => mine = hideAll plainModel 0 out)
      (protocolMarked plainModel program Member.head [] .nil)
      (roleMeaning plainModel program Member.head 0 [] .nil) :=
  projectionMarked plainModel program Member.head 0 [] .nil

/-- The role that takes no part is a projection of it as well. -/
theorem other_projects :
    MProj plainModel 1 (fun out mine => mine = hideAll plainModel 1 out)
      (protocolMarked plainModel program Member.head [] .nil)
      (roleMeaning plainModel program Member.head 1 [] .nil) :=
  projectionMarked plainModel program Member.head 1 [] .nil

/-- **Resolved as the protocol as written does, the marked process is the protocol's meaning**:
the request then carries the number `0`. -/
theorem resolved_as_written :
    Marked.plain plainModel (protocolMarked plainModel program Member.head [] .nil) =
      (protocolMeaning plainModel program Member.head [] .nil).map Prod.fst :=
  protocolMarked_plain plainModel program Member.head [] .nil

/-- The site of the attempt. -/
def site : Site := ⟨[], ⟨1⟩⟩

/-- **The protocol at a numbering of the attempt**: its first event is the request with the
number of the attempt that begins there. -/
theorem request_at (ν : Occurrence → Nat) :
    ∃ k, Marked.atAttempts plainModel site 0 ν
        (protocolMarked plainModel program Member.head [] .nil) =
      .call (.given (.request ⟨9⟩) 0 [] ⟨[], ⟨2⟩⟩ [.nat] (.cons (ν ⟨[], ⟨1⟩⟩) .nil) .nat) k :=
  ⟨_, rfl⟩

/-- **The owner's process at the numbering is a projection of the protocol at the numbering**,
for this body that reads its number, at every numbering. -/
theorem owner_at (ν : Occurrence → Nat) :
    Proj plainModel 0 (fun out mine => mine = hideAll plainModel 0 out)
      (Marked.atAttempts plainModel site 0 ν
        (protocolMarked plainModel program Member.head [] .nil))
      (Program.atAttempts plainModel site ν (roleMeaning plainModel program Member.head 0 [] .nil)) :=
  projectionAt plainModel program Member.head site 0 ν [] .nil

/-- And the role that takes no part, as it is. -/
theorem other_at (ν : Occurrence → Nat) :
    Proj plainModel 1 (fun out mine => mine = hideAll plainModel 1 out)
      (Marked.atAttempts plainModel site 0 ν
        (protocolMarked plainModel program Member.head [] .nil))
      (roleMeaning plainModel program Member.head 1 [] .nil) :=
  projectionAtOther plainModel program Member.head site (by decide) ν [] .nil

/-- **What a retry puts under an attempt's frame is no occurrence of the protocol as written**:
from the empty path every occurrence of the protocol's meaning is one of a program
(`protocolMeaning_occsOfProgram`), so none of them is an occurrence under the frame of an
attempt, whatever the attempt and its number. This is about the meaning as written, not about
the protocol at a numbering. -/
theorem framed_occurrence_new (attempt : Key) (number : Nat) (at_ : Occurrence) :
    Protocol.OccsIn plainModel (fun occ => at_.under (.attempt attempt number) ≠ occ)
      (protocolMeaning plainModel program Member.head [] .nil) :=
  Protocol.occsIn_mono plainModel
    (fun _ made => Occurrence.under_ne_ofProgram rfl at_ made)
    (protocolMeaning_occsOfProgram plainModel program Member.head []
      (fun _ here => nomatch here) _)

/-- Under two attempts, or two numbers of one, or at two occurrences, the framed occurrences
differ. -/
theorem framed_occurrences_differ {first second : Key} {i j : Nat} {a b : Occurrence}
    (same : a.under (.attempt first i) = b.under (.attempt second j)) :
    first = second ∧ i = j ∧ a = b :=
  let ⟨frames, occurrences⟩ := Occurrence.under_inj same
  ⟨(Frame.attempt.inj frames).1, (Frame.attempt.inj frames).2, occurrences⟩

/-- **What a line of a scheme adds under its key is no occurrence of the protocol as written**,
and no occurrence of the protocol is read as added by a line: from the empty path every
occurrence of the protocol's meaning is one of a program. So a value that a transcript tells
under its key is told apart from every event of the program by its occurrence alone. -/
theorem line_occurrence_new (line : Key) (at_ : Occurrence) :
    Protocol.OccsIn plainModel
      (fun occ => at_.under (.line line) ≠ occ ∧ occ.addedBy line = false)
      (protocolMeaning plainModel program Member.head [] .nil) :=
  Protocol.occsIn_mono plainModel
    (fun _ made => ⟨Occurrence.under_ne_ofProgram rfl at_ made,
      Occurrence.addedBy_ofProgram line made⟩)
    (protocolMeaning_occsOfProgram plainModel program Member.head []
      (fun _ here => nomatch here) _)

/-- Under two keys, or at two occurrences, what lines add differs; and what a line adds is read
as added by it. -/
theorem line_occurrences_differ {first second : Key} {a b : Occurrence}
    (same : a.under (.line first) = b.under (.line second)) :
    first = second ∧ a = b ∧ (a.under (.line first)).addedBy first = true :=
  let ⟨frames, occurrences⟩ := Occurrence.under_inj same
  ⟨Frame.line.inj frames, occurrences, Occurrence.addedBy_under first a⟩

/-- Every occurrence of the protocol is at a slot of the program and without every line: what
a table of a scheme by slot says of the program's sites is not said of what a line adds. -/
theorem program_slots (key : Key) :
    Protocol.OccsIn plainModel (fun occ => occ.slot = Slot.ofSite occ.site ∧ occ.Without key)
      (protocolMeaning plainModel program Member.head [] .nil) :=
  Protocol.occsIn_mono plainModel
    (fun _ made => ⟨Occurrence.slot_ofProgram made, Occurrence.without_of_program made key⟩)
    (protocolMeaning_occsOfProgram plainModel program Member.head []
      (fun _ here => nomatch here) _)

/-- A seed under one key and a nonce under another, added at a coin: at the coin's site, at
two slots that are not the coin's and not each other's, and the nonce is without the seed's
key, so a line below with the seed's key finds it new. -/
theorem added_slots :
    let coin : Occurrence := ⟨[], ⟨13⟩⟩
    let seed := coin.under (.line ⟨900⟩)
    let nonce := coin.under (.line ⟨901⟩)
    seed.site = coin.site ∧ nonce.site = coin.site ∧
      seed.slot ≠ Slot.ofSite coin.site ∧ nonce.slot ≠ Slot.ofSite coin.site ∧
      seed.slot ≠ nonce.slot ∧ nonce.Without ⟨900⟩ :=
  ⟨rfl, rfl, Occurrence.slot_under_line_ne _ _ _, Occurrence.slot_under_line_ne _ _ _, by decide,
    Occurrence.without_under_line (by decide) (by intro here; cases here)⟩

/-! ## An attempt in a loop -/

/-- The body of the attempt: the first role draws a private natural. -/
def coinBody : Term (protocolDialect plain none)
    (((Ctx.positional []).extend (.cons 0 .nil : Names [LTy.index (V := plain) [0]])).extend
      (.cons 1 .nil : Names [LTy.index (V := plain) [0]])) [] :=
  .op ⟨3⟩ (.given (.coin ()) 0 [] [] .nat ⟨_, rfl, rfl, rfl⟩ (fun _ here => nomatch here)
    (by decide)) .nil (.cons 2 .nil) <|
  .ret .nil

/-- A loop of two iterations by the first role; each iteration is the attempt `2`. -/
def looped : Term (protocolDialect plain none) (Ctx.positional []) [] :=
  .loop (carried := []) (each := []) ⟨1⟩ [0] (.fixed 2)
    (fun _ here => nomatch here)
    .nil (.cons 0 .nil)
    (.attempt ⟨2⟩ [0] ⟨0, rfl⟩ (.cons 1 .nil) coinBody .nil (.ret .nil))
    .nil <|
  .ret .nil

abbrev loopHeader : ProtocolHeader plain := ⟨⟨0⟩, 2, [], [], shapeOf looped⟩

def loopDefs : Defs plain ⟨[], [loopHeader]⟩ :=
  .protocol loopHeader .nil looped
    ⟨by simp [Within, ProtocolOp.Within, looped, coinBody, loopHeader],
     by decide,
     by simp [Enclosed, Within, ProtocolOp.Within, looped, coinBody],
     (Term.repeatedAddress_eq_none _).mp (by decide +kernel),
     rfl,
     by decide +kernel,
     by unfold Term.UsedOnce; decide +kernel,
     by unfold Term.UsedJointly; decide +kernel,
     by unfold Term.KeepsSeals; decide +kernel,
     by decide +kernel,
     (Term.rebound_eq_none _ _).mp (by decide +kernel)⟩
    .nil

def loopProgram : Typed plain := ⟨⟨[], [loopHeader]⟩, loopDefs, by decide⟩

/-- The site of the attempt in the loop: one site, whatever the iteration. -/
def loopSite : Site := ⟨[], ⟨2⟩⟩

/-- A numbering: the attempt of the first iteration has the number 2, any other the number 1. -/
def numbers : Occurrence → Nat
  | ⟨[.iteration _ 0], _⟩ => 2
  | _ => 1

/-- **The attempt begins twice, at two occurrences of one site**: the marked process begins the
attempt of the first iteration, and after its coin and its end, that of the second. -/
theorem loop_begins_twice : ∃ k,
    protocolMarked plainModel loopProgram Member.head [] .nil =
        .call (.begin 0 ⟨[.iteration ⟨1⟩ 0], ⟨2⟩⟩) k ∧
      ∀ n, ∃ c, k n =
          .call (.event (.given (.coin ()) 0 [] ⟨[.iteration ⟨1⟩ 0], ⟨3⟩⟩ [] .nil .nat)) c ∧
        ∀ v, ∃ c', c v = .call (.settle 0 ⟨[.iteration ⟨1⟩ 0], ⟨2⟩⟩) c' ∧
          ∃ k', c' () = .call (.begin 0 ⟨[.iteration ⟨1⟩ 1], ⟨2⟩⟩) k' ∧
            ∀ m, ∃ d, k' m =
              .call (.event (.given (.coin ()) 0 [] ⟨[.iteration ⟨1⟩ 1], ⟨3⟩⟩ [] .nil .nat)) d :=
  ⟨_, rfl, fun _ => ⟨_, rfl, fun _ => ⟨_, rfl, _, rfl, fun _ => ⟨_, rfl⟩⟩⟩⟩

/-- The occurrences at which a protocol draws coins that nobody hears, while every coin is `0`,
and whether it returns. -/
def drawn {A : Type} : Protocol plainModel A → List Occurrence × Bool
  | .call (.given (.coin _) _ [] at_ _ _ .nat) k =>
      let rest := drawn (k (0 : Nat)); (at_ :: rest.1, rest.2)
  | .done _ => ([], true)
  | _ => ([], false)

/-- **The protocol at the numbering**: the coin of each iteration is under the frame of the
number of that iteration's attempt. -/
theorem loop_at :
    drawn (Marked.atAttempts plainModel loopSite 0 numbers
        (protocolMarked plainModel loopProgram Member.head [] .nil)) =
      ([⟨[.attempt ⟨2⟩ 2, .iteration ⟨1⟩ 0], ⟨3⟩⟩, ⟨[.attempt ⟨2⟩ 1, .iteration ⟨1⟩ 1], ⟨3⟩⟩],
       true) := by
  decide +kernel

/-- **And at every reply**: the first coin under the frame of the number 2, and whatever it is
answered, the second under the frame of the number 1. By the lemmas that say how the protocol
at a numbering steps. -/
theorem loop_at_every_reply : ∃ k,
    Marked.atAttempts plainModel loopSite 0 numbers
        (protocolMarked plainModel loopProgram Member.head [] .nil) =
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨2⟩ 2, .iteration ⟨1⟩ 0], ⟨3⟩⟩ [] .nil .nat) k ∧
    ∀ v, ∃ k', k v =
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨2⟩ 1, .iteration ⟨1⟩ 1], ⟨3⟩⟩ [] .nil .nat) k' := by
  obtain ⟨k, begins, rest⟩ := loop_begins_twice
  obtain ⟨c, coin, after⟩ := rest (numbers ⟨[.iteration ⟨1⟩ 0], ⟨2⟩⟩)
  rw [Marked.atAttempts_eq_from, begins, Marked.atAttemptsFrom_begin k (by decide), coin,
    Marked.atAttemptsFrom_given c]
  refine ⟨_, rfl, fun v => ?_⟩
  obtain ⟨c', ends, k', again, second⟩ := after v
  obtain ⟨d, coin'⟩ := second (numbers ⟨[.iteration ⟨1⟩ 1], ⟨2⟩⟩)
  show ∃ k'', Marked.atAttemptsFrom plainModel loopSite 0 numbers (some _) (c v) = _
  rw [ends, Marked.atAttemptsFrom_settle c' (by decide), again,
    Marked.atAttemptsFrom_begin k' (by decide), coin',
    Marked.atAttemptsFrom_given d]
  exact ⟨_, rfl⟩

/-- **The owner's process at the numbering** asks the two coins at the same occurrences. -/
theorem loop_owner_at : ∃ k,
    Program.atAttempts plainModel loopSite numbers
        (roleMeaning plainModel loopProgram Member.head 0 [] .nil) =
      .call (.own (.coin ()) [] ⟨[.attempt ⟨2⟩ 2, .iteration ⟨1⟩ 0], ⟨3⟩⟩ [] .nil .nat) k ∧
    ∀ v, ∃ k', k v =
      .call (.own (.coin ()) [] ⟨[.attempt ⟨2⟩ 1, .iteration ⟨1⟩ 1], ⟨3⟩⟩ [] .nil .nat) k' :=
  ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩

/-- It is a projection of the protocol at the numbering. -/
theorem loop_owner_projects :
    Proj plainModel 0 (fun out mine => mine = hideAll plainModel 0 out)
      (Marked.atAttempts plainModel loopSite 0 numbers
        (protocolMarked plainModel loopProgram Member.head [] .nil))
      (Program.atAttempts plainModel loopSite numbers
        (roleMeaning plainModel loopProgram Member.head 0 [] .nil)) :=
  projectionAt plainModel loopProgram Member.head loopSite 0 numbers [] .nil

/-- And so is the role that takes no part, as it is. -/
theorem loop_other_projects :
    Proj plainModel 1 (fun out mine => mine = hideAll plainModel 1 out)
      (Marked.atAttempts plainModel loopSite 0 numbers
        (protocolMarked plainModel loopProgram Member.head [] .nil))
      (roleMeaning plainModel loopProgram Member.head 1 [] .nil) :=
  projectionAtOther plainModel loopProgram Member.head loopSite (by decide) numbers [] .nil

/-! ## Beside the retry -/

/-- The occurrences at which a process asks for private coins, while every coin is `0`, and
whether it returns. -/
def sampled {H A : Type} : Process (RSig plainModel) H A → List Occurrence × Bool
  | .call (.own (.coin _) [] at_ _ _ .nat) k =>
      let rest := sampled (k (0 : Nat)); (at_ :: rest.1, rest.2)
  | .done _ => ([], true)
  | _ => ([], false)

/-- The retry of three attempts at a site, on a process. -/
def retried {A : Type} (at_ : Site) (q : Program plainModel A) : Program plainModel A :=
  Program.retry plainModel at_ 3 q

/-- **The retry retries the attempt of each iteration**: on the loop, where no attempt aborts,
it asks each iteration's coin under the frame of the number `0`. -/
theorem loop_retry_draws :
    sampled (retried loopSite (roleMeaning plainModel loopProgram Member.head 0 [] .nil)) =
      ([⟨[.attempt ⟨2⟩ 0, .iteration ⟨1⟩ 0], ⟨3⟩⟩, ⟨[.attempt ⟨2⟩ 0, .iteration ⟨1⟩ 1], ⟨3⟩⟩],
       true) := by
  decide +kernel

/-- The owner's process at the numbering of the attempts that returned, the number `0` of both,
asks them at the same occurrences. -/
theorem loop_numbering_draws :
    sampled (Program.atAttempts plainModel loopSite (fun _ => 0)
        (roleMeaning plainModel loopProgram Member.head 0 [] .nil)) =
      ([⟨[.attempt ⟨2⟩ 0, .iteration ⟨1⟩ 0], ⟨3⟩⟩, ⟨[.attempt ⟨2⟩ 0, .iteration ⟨1⟩ 1], ⟨3⟩⟩],
       true) := by
  decide +kernel

/-- A role's process written by hand, since the plain vocabulary has no literal of a number to
compare an attempt's number with: the attempt of `loopSite` twice, as the two iterations begin
it. Each draws a private coin and then
decides by its number: the first aborts below the number 2, the second below the number 1. -/
def twice : Program plainModel Unit :=
  .call (.begin ⟨[.iteration ⟨1⟩ 0], ⟨2⟩⟩) fun n =>
  .call (.own (.coin ()) [] ⟨[.iteration ⟨1⟩ 0], ⟨3⟩⟩ [] .nil .nat) fun _ =>
  if n < 2 then .halt (.declared .abort ⟨[.iteration ⟨1⟩ 0], ⟨4⟩⟩) else
  .call (.settle ⟨[.iteration ⟨1⟩ 0], ⟨2⟩⟩) fun _ =>
  .call (.begin ⟨[.iteration ⟨1⟩ 1], ⟨2⟩⟩) fun m =>
  .call (.own (.coin ()) [] ⟨[.iteration ⟨1⟩ 1], ⟨3⟩⟩ [] .nil .nat) fun _ =>
  if m < 1 then .halt (.declared .abort ⟨[.iteration ⟨1⟩ 1], ⟨4⟩⟩) else
  .call (.settle ⟨[.iteration ⟨1⟩ 1], ⟨2⟩⟩) fun _ => .done ()

/-- **The retry, with attempts that abort**: the first attempt is run at the numbers 0, 1, 2
and the second at 0, 1, each time with its coin under the frame of that number, and the run
returns. -/
theorem retry_draws :
    sampled (retried loopSite twice) =
      ([⟨[.attempt ⟨2⟩ 0, .iteration ⟨1⟩ 0], ⟨3⟩⟩, ⟨[.attempt ⟨2⟩ 1, .iteration ⟨1⟩ 0], ⟨3⟩⟩,
        ⟨[.attempt ⟨2⟩ 2, .iteration ⟨1⟩ 0], ⟨3⟩⟩,
        ⟨[.attempt ⟨2⟩ 0, .iteration ⟨1⟩ 1], ⟨3⟩⟩, ⟨[.attempt ⟨2⟩ 1, .iteration ⟨1⟩ 1], ⟨3⟩⟩],
       true) := by
  decide

/-- **The process at the numbering of the attempts that returned** asks their two coins at the
occurrences at which the retry asked them, and returns. -/
theorem numbering_draws :
    sampled (Program.atAttempts plainModel loopSite numbers twice) =
      ([⟨[.attempt ⟨2⟩ 2, .iteration ⟨1⟩ 0], ⟨3⟩⟩, ⟨[.attempt ⟨2⟩ 1, .iteration ⟨1⟩ 1], ⟨3⟩⟩],
       true) := by
  decide

/-- At a numbering that gives the first attempt a number at which it aborts, the process stops
there. -/
theorem numbering_below_stops :
    sampled (Program.atAttempts plainModel loopSite (fun _ => 1) twice) =
      ([⟨[.attempt ⟨2⟩ 1, .iteration ⟨1⟩ 0], ⟨3⟩⟩], false) := by
  decide

/-! ## Coins before an attempt, in its body, and after its end -/

/-- The first role draws a private natural, then in an attempt, then after it. -/
def around : Term (protocolDialect plain none) (Ctx.positional []) [] :=
  .op ⟨1⟩ (.given (.coin ()) 0 [] [] .nat ⟨_, rfl, rfl, rfl⟩ (fun _ here => nomatch here)
    (by decide)) .nil (.cons 0 .nil) <|
  .attempt ⟨2⟩ [0] ⟨0, rfl⟩ (.cons 1 .nil)
    (.op ⟨3⟩ (.given (.coin ()) 0 [] [] .nat ⟨_, rfl, rfl, rfl⟩ (fun _ here => nomatch here)
      (by decide)) .nil (.cons 2 .nil) <|
     .ret .nil) .nil <|
  .op ⟨5⟩ (.given (.coin ()) 0 [] [] .nat ⟨_, rfl, rfl, rfl⟩ (fun _ here => nomatch here)
    (by decide)) .nil (.cons 3 .nil) <|
  .ret .nil

abbrev aroundHeader : ProtocolHeader plain := ⟨⟨0⟩, 2, [], [], shapeOf around⟩

def aroundDefs : Defs plain ⟨[], [aroundHeader]⟩ :=
  .protocol aroundHeader .nil around
    ⟨by simp [Within, ProtocolOp.Within, around, aroundHeader],
     by decide,
     by simp [Enclosed, around],
     (Term.repeatedAddress_eq_none _).mp (by decide +kernel),
     rfl,
     by decide +kernel,
     by unfold Term.UsedOnce; decide +kernel,
     by unfold Term.UsedJointly; decide +kernel,
     by unfold Term.KeepsSeals; decide +kernel,
     by decide +kernel,
     (Term.rebound_eq_none _ _).mp (by decide +kernel)⟩
    .nil

def aroundProgram : Typed plain := ⟨⟨[], [aroundHeader]⟩, aroundDefs, by decide⟩

/-- The site of the attempt between the coins. -/
def aroundSite : Site := ⟨[], ⟨2⟩⟩

/-- **The protocol at a numbering**: of the three coins only the one in the body is under the
frame of the attempt's number; the end of the body closes it. -/
theorem around_at (ν : Occurrence → Nat) : ∃ k,
    Marked.atAttempts plainModel aroundSite 0 ν
        (protocolMarked plainModel aroundProgram Member.head [] .nil) =
      .call (.given (.coin ()) 0 [] ⟨[], ⟨1⟩⟩ [] .nil .nat) k ∧
    ∀ v, ∃ k', k v =
      .call (.given (.coin ()) 0 [] ⟨[.attempt ⟨2⟩ (ν ⟨[], ⟨2⟩⟩)], ⟨3⟩⟩ [] .nil .nat) k' ∧
    ∀ w, ∃ k'', k' w = .call (.given (.coin ()) 0 [] ⟨[], ⟨5⟩⟩ [] .nil .nat) k'' :=
  ⟨_, rfl, fun _ => ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩⟩

/-- **The owner's process at the numbering**, likewise. -/
theorem around_owner_at (ν : Occurrence → Nat) : ∃ k,
    Program.atAttempts plainModel aroundSite ν
        (roleMeaning plainModel aroundProgram Member.head 0 [] .nil) =
      .call (.own (.coin ()) [] ⟨[], ⟨1⟩⟩ [] .nil .nat) k ∧
    ∀ v, ∃ k', k v =
      .call (.own (.coin ()) [] ⟨[.attempt ⟨2⟩ (ν ⟨[], ⟨2⟩⟩)], ⟨3⟩⟩ [] .nil .nat) k' ∧
    ∀ w, ∃ k'', k' w = .call (.own (.coin ()) [] ⟨[], ⟨5⟩⟩ [] .nil .nat) k'' :=
  ⟨_, rfl, fun _ => ⟨_, rfl, fun _ => ⟨_, rfl⟩⟩⟩

/-- **The retry frames the same coin and no other**, and returns. -/
theorem around_retry_draws :
    sampled (retried aroundSite (roleMeaning plainModel aroundProgram Member.head 0 [] .nil)) =
      ([⟨[], ⟨1⟩⟩, ⟨[.attempt ⟨2⟩ 0], ⟨3⟩⟩, ⟨[], ⟨5⟩⟩], true) := by
  decide +kernel

/-- And so does the owner's process at the numbering of the attempt that returned. -/
theorem around_numbering_draws :
    sampled (Program.atAttempts plainModel aroundSite (fun _ => 0)
        (roleMeaning plainModel aroundProgram Member.head 0 [] .nil)) =
      ([⟨[], ⟨1⟩⟩, ⟨[.attempt ⟨2⟩ 0], ⟨3⟩⟩, ⟨[], ⟨5⟩⟩], true) := by
  decide +kernel

/-! ## The facts of a protocol at a number of its attempt -/

/-- **At every numbering of its attempt, the first protocol has the facts of the protocol as
written**: every event is an event of the header's shape, the events are the shape's in order
(the shape is straight), and no occurrence is asked twice. At the number `1` the body's request
carries `1`, which the protocol as written never asks (`request_at`): the facts are of that
process too, and not only of the one that resolves a beginning as `0`. -/
theorem facts_at_a_number (ν : Occurrence → Nat) :
    Protocol.MatchesShape plainModel (header.shape.events [] id)
      (Marked.atAttempts plainModel site 0 ν
        (protocolMarked plainModel program Member.head [] .nil)) ∧
    Protocol.FollowsEvents plainModel (header.shape.events [] id)
      (Marked.atAttempts plainModel site 0 ν
        (protocolMarked plainModel program Member.head [] .nil)) ∧
    Protocol.UniqueOccs plainModel
      (Marked.atAttempts plainModel site 0 ν
        (protocolMarked plainModel program Member.head [] .nil)) :=
  ⟨protocolMarked_atAttempts_matchesShape plainModel program Member.head [] .nil site 0 ν,
    protocolMarked_atAttempts_followsEvents plainModel program Member.head [] .nil
      (by decide +kernel) site 0 ν,
    protocolMarked_atAttempts_uniqueOccs plainModel program Member.head []
      (fun _ here => nomatch here) .nil site 0 ν⟩

/-- **Where the attempt begins twice, at two numbers, no occurrence is asked twice**: the
looped protocol at the numbering that gives its two beginnings different numbers, whose two
coins are under the frames of those numbers (`loop_at`). Its shape has a loop, so the order of
its events is not a list, and only the other two facts are stated. -/
theorem loop_facts_at_numbers :
    Protocol.MatchesShape plainModel (loopHeader.shape.events [] id)
      (Marked.atAttempts plainModel loopSite 0 numbers
        (protocolMarked plainModel loopProgram Member.head [] .nil)) ∧
    Protocol.UniqueOccs plainModel
      (Marked.atAttempts plainModel loopSite 0 numbers
        (protocolMarked plainModel loopProgram Member.head [] .nil)) :=
  ⟨protocolMarked_atAttempts_matchesShape plainModel loopProgram Member.head [] .nil loopSite 0
      numbers,
    protocolMarked_atAttempts_uniqueOccs plainModel loopProgram Member.head []
      (fun _ here => nomatch here) .nil loopSite 0 numbers⟩

/-- **Where the numbering moves a coin**: the third protocol has a private coin of the owner
before the attempt, one in its body and one after it, and at a numbering the one in the body
is under the frame of the attempt's number (`around_at`). Its shape is straight, and at every
numbering its events are the shape's in order and no occurrence is asked twice. -/
theorem around_facts_at_a_number (ν : Occurrence → Nat) :
    Protocol.FollowsEvents plainModel (aroundHeader.shape.events [] id)
      (Marked.atAttempts plainModel aroundSite 0 ν
        (protocolMarked plainModel aroundProgram Member.head [] .nil)) ∧
    Protocol.UniqueOccs plainModel
      (Marked.atAttempts plainModel aroundSite 0 ν
        (protocolMarked plainModel aroundProgram Member.head [] .nil)) :=
  ⟨protocolMarked_atAttempts_followsEvents plainModel aroundProgram Member.head [] .nil
      (by decide +kernel) aroundSite 0 ν,
    protocolMarked_atAttempts_uniqueOccs plainModel aroundProgram Member.head []
      (fun _ here => nomatch here) .nil aroundSite 0 ν⟩

/-- The shape of the looped protocol is not straight, and that of the first is: the fact about
the order applies to the first alone. -/
theorem which_shapes_are_straight :
    header.shape.isStraightLine = true ∧ loopHeader.shape.isStraightLine = false := by
  decide +kernel

end Zkc.Core.AttemptMarksTests
