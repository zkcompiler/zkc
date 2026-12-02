import Zkc.Tests.Core.Deployment.LineHelpers
import Zkc.Tests.Core.Deployment.LineGrind
import Zkc.Core.Program.OccurrenceLemmas
import Zkc.Core.Program.LineTag

/-!
A list of lines that is not a scheme's own.

A line is added to a scheme by putting it into the list: `Lines.provesUnder` and
`Lines.verifiesUnder` take any list of the roles' sides, and the statements of
`Scheme/Lines.lean` are for any list of lines. The line of these tests is a grind's nonce
(`LineGrind`), with its law: before a guarded coin of the verifier that the prover hears, the
prover draws a coin of its own and gives it to the verifier, both at the coin's occurrence under
the line's key. The check of the work is not in it.

What the tests hold. The statements for any list apply to the list with the grind above the
scheme's telling line, in each world. A scheme with the grind above its lines does not run to
its end: the grind's message and its coin are at a slot of the line, where no table of the
scheme has an entry, so the transport stops `undefined` at the message, and where the scheme
derives its samples the sampler stops `undefined` at the coin before it; neither is taken for
the program's event at that site, which a table by site did (the sample is also asked
directly at a line's coin, since the run does not tell which of the two stopped). The
transport hears a told value by its form, under whatever key; and no mark of an attempt
leaves a role. The keys of the lines are apart by the theorem.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

noncomputable section

/-- The key of the tests' grind: that of the first grind of a scheme. -/
def grindKey : Key := LineTag.key (.grind 0) .line

/-- The Schnorr fixtures' challenge is guarded. -/
def guardedChallenge (site : Site) : Bool := decide (site = ⟨[], ⟨13⟩⟩)

/-- The grind of the tests, for a scheme. -/
def grindOf (L : Lines deployVocab) : Line deployModel L.prover L.verifier :=
  Grind.line guardedChallenge () dScalar grindKey L.apart

/-- A world that gives `2` at the grind's coin and `5` at every other scalar coin. -/
def nonceWorld : Source deployModel := fun at_ τ =>
  match τ with
  | .nominal .scalar => some ((if at_.addedBy grindKey then 2 else 5 : Nat))
  | _ => none

/-- How the prover of a scheme ends with the grind above its own lines, in a world, with what it
asked of the world before. -/
def grindEnds (declaration : Declaration) (world : Source deployModel) :
    Option (List (Option Key × Occurrence) × Option Stop × Option (List Nat)) :=
  (linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins 7 13).map fun ins =>
      let mine := hideAll deployModel L.prover ins
      let run := runProcess deployModel world L.prover
        (L.underSampler deployModel mine (L.provesUnder deployModel mine
          ((grindOf L).onProver :: L.proverLines deployModel .derived mine))) 512
      (askedOfWorld run.2,
        match run.1 with
        | .ended (.stopped why) => (some why, none)
        | .ended (.returned out) => (none, unitsOf deployModel L out.2)
        | _ => (none, none))

/-- **The statements for any list, at the list with the grind above the scheme's telling
line**, in each world: each role under its sides of the two lines is a projection of the
protocol under the two. No proof is made for the combination. -/
example (world : Challenge) (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.prover_projects deployModel
    (grindOf schnorrLines :: schnorrLines.lines deployModel world values) values

example (world : Challenge) (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.verifier_projects deployModel
    (grindOf schnorrLines :: schnorrLines.lines deployModel world values) values

/-- The two roles of the Schnorr scheme are roles of its entry. -/
theorem schnorr_roles_of_entry :
    schnorrLines.prover < schnorrLines.entry.roles ∧
      schnorrLines.verifier < schnorrLines.entry.roles := by
  decide +kernel

/-- **And the protocol under any list of lines of the Schnorr scheme stops naming a role of the
protocol**: its own stops name one (a typed protocol's do, `protocolMarked_blames`), and each
line blames the prover or the verifier, which are roles of the Schnorr entry. Stated for
every list, the grind above the scheme's telling line among them: what the theorem asks of
the scheme is the two bounds, and at one written list its elaboration unfolds the lines. -/
example (ls : List (Line deployModel schnorrLines.prover schnorrLines.verifier))
    (values : HList (LVal deployModel) schnorrLines.entry.ins) :=
  schnorrLines.protocol_blames deployModel ls schnorr_roles_of_entry.1 schnorr_roles_of_entry.2
    values

/-- What the prover asks of the world with the grind above its lines, in the world of the
grind: its own nonce, then the grind's coin under the line's frame. -/
def grindAsked : List (Option Key × Occurrence) :=
  [(none, ⟨[], ⟨10⟩⟩), (none, ⟨[.line grindKey], ⟨13⟩⟩)]

/-- **What a line adds is at a slot of no table.** With the grind above its lines, the prover of
the Schnorr scheme draws its own nonce and the grind's coin, the one under the line's frame,
and stops `undefined` where the grind's message meets the transport: under a layout read as it
comes, with the challenge carried, and under a layout that recovers a message. No proof is
returned. With the transport's tables read by site the last two return a proof, the layout
having a member for the challenge's site; the first has none there and stops alike, so it
holds only that the member is not found by the type. -/
theorem grind_message_has_no_entry :
    grindEnds schnorrDecl nonceWorld = some (grindAsked, some .undefined, none) ∧
    grindEnds schnorrCarriedDecl nonceWorld = some (grindAsked, some .undefined, none) ∧
    grindEnds schnorrCompactDecl nonceWorld = some (grindAsked, some .undefined, none) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Whether the sample of a scheme that derives its samples is defined at an occurrence: `none`
where it is, its stop where it is not. -/
def sampleAt (declaration : Declaration) (at_ : Occurrence) : Option (Option Stop) :=
  (linesOf declaration).bind fun L =>
    match L.derived, schnorrInputs L.entry.ins 7 13 with
    | some d, some ins =>
        some (match d.sample deployModel L (hideAll deployModel L.prover ins) at_ dScalar with
          | .ok _ => none
          | .error why => some why)
    | _, _ => none

/-- **A coin that a line asks has no sample.** The sample of the scheme that derives its samples
is defined at the prover's own coin, and stops `undefined` at a coin under a line's frame: at
the site of that same coin, where a table by site would give the declared definition, and at
the site where the tests' grind asks. With the grind above its lines the prover then asks the
world for nothing and stops `undefined`; the run alone does not tell the sampler's stop from
the transport's, which the first three conjuncts do. -/
theorem line_coin_has_no_sample :
    sampleAt schnorrSamplesDecl ⟨[], ⟨10⟩⟩ = some none ∧
    sampleAt schnorrSamplesDecl ⟨[.line grindKey], ⟨10⟩⟩ = some (some .undefined) ∧
    sampleAt schnorrSamplesDecl ⟨[.line grindKey], ⟨13⟩⟩ = some (some .undefined) ∧
    grindEnds schnorrSamplesDecl noCoins = some ([], some .undefined, none) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- A key of another line than the scheme's telling line, for each role. -/
def otherTeller : Key := LineTag.key (.grind 1) .prover
def otherTellerOfVerifier : Key := LineTag.key (.grind 1) .verifier

/-- Each role's side of a telling line that asks the service and tells under other keys than
the scheme's. -/
def tellsElsewhere (L : Lines deployVocab) : RoleLine deployModel :=
  (Lines.asking deployModel idealServiceKey).proverLine L.verifier otherTeller (.ok ())

def tellsElsewhereOfVerifier (L : Lines deployVocab) : RoleLine deployModel :=
  (Lines.asking deployModel idealServiceKey).verifierLine L.prover otherTellerOfVerifier (.ok ())

/-- The proof of a scheme's prover under one line, with the messages to nobody that reached
the world. -/
def provesWith (declaration : Declaration) (world : Source deployModel)
    (line : Lines deployVocab → RoleLine deployModel) :
    Option (Option (List Nat) × List Occurrence) :=
  (linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins 7 13).map fun ins =>
      let mine := hideAll deployModel L.prover ins
      let run := runProcess deployModel world L.prover
        (L.provesUnder deployModel mine [line L]) 512
      (match run.1 with
        | .ended (.returned out) => unitsOf deployModel L out.2
        | _ => none,
        run.2.filterMap fun
          | .gave _ _ [] at_ _ _ => some at_
          | _ => none)

/-- How a scheme's verifier ends on a proof under one line: `none` where it returns. -/
def verifiesWith (declaration : Declaration) (world : Source deployModel) (proof : List Nat)
    (line : Lines deployVocab → RoleLine deployModel) : Option (Option Stop) :=
  (linesOf declaration).bind fun L =>
    match schnorrInputs L.entry.ins 0 13, asUnits deployModel L proof with
    | some ins, some units =>
        match (runProcess deployModel world L.verifier
            ((L.verifiesUnder deployModel (hideAll deployModel L.verifier ins) units
              [line L]).map fun out => (out, ())) 512).1 with
        | .ended (.returned _) => some none
        | .ended (.stopped why) => some (some why)
        | _ => none
    | _, _ => none

/-- **A told value is known by its form, not by a key.** The scheme with its challenge carried,
under one telling line that asks the service and tells under other keys than the scheme's:
the told challenge is written, the proof is the one that the scheme's own line gives in that
world, and no message to nobody reaches the world; the verifier under its side of that line
returns on the proof. Before, the transport heard one key, and then a list of keys that each
line wrote for itself: a value told under a key that was not named went past the transport
to the world and the proof lacked the challenge. -/
theorem told_by_its_form :
    provesWith schnorrCarriedDecl (challenged 3) tellsElsewhere = some (some [9, 3, 4], []) ∧
    (linesOf schnorrCarriedDecl).map (fun L =>
      linedProve deployModel 512 schnorrInputs (challenged 3) L 7 13
        (.asked idealServiceKey)) = some (some [9, 3, 4]) ∧
    verifiesWith schnorrCarriedDecl (challenged 3) [9, 3, 4] tellsElsewhereOfVerifier =
      some none :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The retried Schnorr fixture with no retry declared: one attempt. -/
def oneAttemptDecl : Declaration :=
  { retryPlainDecl with key := ⟨86⟩, retry := none }

/-- The marks of an attempt that a role's run asked of the world. -/
def marksAsked (declaration : Declaration) : Option (List Occurrence) :=
  (linesOf declaration).bind fun L =>
    (schnorrInputs L.entry.ins 7 13).map fun ins =>
      (runProcess deployModel (fixedNonceSource 5) L.prover
        (L.proves deployModel .derived (hideAll deployModel L.prover ins)) 512).2.filterMap fun
        | .began _ at_ => some at_
        | .settled _ at_ => some at_
        | _ => none

/-- The exchange in an attempt of the verifier, with no retry. -/
def verifierAttemptDecl : Declaration :=
  { schnorrDecl with key := ⟨89⟩, entry := ⟨208⟩ }

/-- How the verifier ends on its prover's proof, with the marks of an attempt that its run
asked of the world. -/
def verifierMarksAsked (declaration : Declaration) :
    Option (Option (Option Stop) × List Occurrence) :=
  (linesOf declaration).bind fun L =>
    (linedProve deployModel 512 schnorrInputs (fixedNonceSource 5) L 7 13).bind fun proof =>
      match schnorrInputs L.entry.ins 0 13, asUnits deployModel L proof with
      | some ins, some units =>
          let run := runProcess deployModel (fixedNonceSource 5) L.verifier
            ((L.verifies deployModel .derived (hideAll deployModel L.verifier ins) units).map
              fun out => (out, ())) 512
          some
            (match run.1 with
              | .ended (.returned _) => some none
              | .ended (.stopped why) => some (some why)
              | _ => none,
              run.2.filterMap fun
                | .began _ at_ => some at_
                | .settled _ at_ => some at_
                | _ => none)
      | _, _ => none

/-- **No mark of an attempt leaves a role.** A scheme whose protocol has an attempt and that
declares no retry: its prover asks the world for no beginning, as the retried one does not
(the run stops inside the attempt, so it reaches no end). And the verifier of a scheme whose
attempt is the verifier's, on its prover's proof, runs through the attempt's beginning and its
end, returns, and asks the world for neither. Before, the marks of an attempt that no retry
takes went to the world, which may answer a beginning with any number. -/
theorem no_mark_leaves_a_role :
    marksAsked oneAttemptDecl = some [] ∧ marksAsked retryPlainDecl = some [] ∧
    verifierMarksAsked verifierAttemptDecl = some (some none, []) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- **The keys of the lines are apart, by the theorem**: the grind's key and the second
teller's are none of the scheme's three. -/
theorem line_keys_apart :
    grindKey ≠ Lines.tellsProver ∧ grindKey ≠ Lines.tellsVerifier ∧
      grindKey ≠ Lines.transports ∧ otherTeller ≠ Lines.tellsProver ∧ otherTeller ≠ grindKey :=
  ⟨fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide),
    fun same => absurd (LineTag.key_injective same).1 (by decide)⟩

end

end Zkc.Core.Tests.Deployment
