import Zkc.Tests.Core.Deployment.LineComplete

/-!
Completeness from the protocol on every path, at records of the fixtures.

`Lines.complete` takes the completeness of the protocol as written against a source
(`Lines.CompleteFor`): on every path whose coins that a role hears range over their laws and
whose other given values are the source's, the protocol never stops, each event meets what
completeness asks there, and where it returns the recovery computes the recovered messages of
the path's wire. Here that hypothesis is proved of four protocols of the fixtures by an
evaluation in the kernel (`Process.followsBy`, sound by `Process.followsBy_sound`): at a
scalar coin that a role hears the replies are the eleven scalars, the support of the fixtures'
scalar law, and at every other given value the one reply is the source's.

- The Schnorr scheme read as it comes (`schnorr_complete_on_every_path`): eleven paths, one a
  challenge. The record recovers nothing.
- The Schnorr scheme with its challenge carried and its commitment recovered
  (`compact_complete_on_every_path`): at each of the eleven paths the recovery computes the
  path's commitment from the statement, the challenge and the response
  (`Lines.recoversBy`).
- The authored scheme (`authored_complete_on_every_path`): no coin is heard, so one path, and
  no line.
- The scheme whose entry applies a callee of two blocks (`blocks_complete_on_every_path`): two
  coins that the prover hears, so a hundred and twenty-one paths, with four messages at two
  slots and two told coins at one slot, under the application's and the blocks' frames,
  against a source whose nonce differs by the block.

Each protocol has no output, and the condition on its results is the trivial one: what these
instances exercise is the condition at each event, the recovery's and that the protocol never
stops.

The theorem gives that the scheme is accepted or that a coin's draws run out. A run against a
source is the only one, and the protocol under each scheme's lines returns (the runs of
`LineComplete.lean`), so each instance concludes that the scheme is accepted
(`Lines.accepted_of_run`): there is a run of the protocol under its lines that returns, on
which the prover alone returns its part with a proof and the verifier alone on that proof
returns its part.

The second conclusion is met too (`rejecting_draws_run_out`): at the Schnorr scheme over a
suite whose decoder gives nothing for most bytes, every hypothesis holds, a coin's draws run
out, and the scheme is not accepted (`rejecting_is_not_accepted`). The hypothesis does not
read the suite's decoder, so only the run tells the two conclusions apart.

Two controls, each by one walked path (`Process.walk`). `other_recovery_is_not_complete`: the
scheme whose recovery gives the statement's point fails the hypothesis by the recovery's
condition (its protocol is Schnorr's and returns at every challenge): on the path whose
challenge is `10` the commitment is `2` and the recovery gives `13`.
`wrong_witness_is_not_complete`: at a witness that is not the statement's, the protocol stops
on the path whose challenge is `1`, and the hypothesis asks that it never stops.
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 16000

/-! ## The replies and the condition, decided at the fixtures' model -/

/-- The values of a type that a scalar coin's law allows: the eleven scalars. -/
def scalars : (τ : deployVocab.Ty) → List (deployModel.Val τ)
  | .nominal .scalar => (List.range 11 : List Nat)
  | _ => []

/-- **The replies at an event of a protocol of the fixtures, against a source**: each scalar
at a coin that a role hears; the source's answer at every other value that the world gives. -/
def repliesAt (source : Source deployModel) :
    (op : GOp deployModel) → List ((GSig deployModel).Reply op)
  | .flow .. => [()]
  | .given kind _ hearers at_ _ _ τ =>
      match kind, hearers with
      | .coin _, _ :: _ => scalars τ
      | _, _ => (source at_ τ).toList

/-- Whether a law is the scalar law. -/
def isScalarLaw : deployVocab.LawKey → Bool
  | .scalar => true
  | _ => false

/-- Whether a type is the scalar type. -/
def isScalarTy : deployVocab.Ty → Bool
  | .nominal .scalar => true
  | _ => false

theorem isScalarLaw_eq : ∀ law : deployVocab.LawKey, isScalarLaw law = true → law = .scalar
  | .scalar, _ => rfl
  | .pair, ok => nomatch ok
  | .units, ok => nomatch ok

theorem isScalarTy_eq : ∀ τ : deployVocab.Ty, isScalarTy τ = true → τ = dScalar
  | .nominal .scalar, _ => rfl
  | .nominal .point, ok => nomatch ok
  | .bool, ok => nomatch ok
  | .nat, ok => nomatch ok
  | .fin _, ok => nomatch ok
  | .seq _ _, ok => nomatch ok
  | .tuple _, ok => nomatch ok
  | .record _ _ _, ok => nomatch ok
  | .variant _ _, ok => nomatch ok

/-- A value of a scalar or of a point crosses, decided. -/
def crossesB : (τ : deployVocab.Ty) → deployModel.Val τ → Bool
  | .nominal .scalar, x => Nat.blt x 11
  | .nominal .point, x => Nat.blt x 23
  | _, _ => false

/-- **What completeness asks of an event, decided**: a message of the prover is a scalar or a
point in its range; a coin that a role hears is of the scalar law, with no input and of the
scalar type; the source answers every other value. -/
def meetsB (prover : Role) (source : Source deployModel) : GOp deployModel → Bool
  | .flow _ giver _ _ τ x => giver != prover || crossesB τ x
  | .given kind _ hearers at_ ins _ τ =>
      match kind, hearers with
      | .coin law, _ :: _ => isScalarLaw law && ins.isEmpty && isScalarTy τ
      | _, _ => (source at_ τ).isSome

theorem crossesB_sound : ∀ (τ : deployVocab.Ty) (x : deployModel.Val τ),
    crossesB τ x = true → Ty.Crosses deployModel.toCarriers τ x
  | .nominal .scalar, _, ok => Nat.blt_eq.mp ok
  | .nominal .point, _, ok => Nat.blt_eq.mp ok
  | .bool, _, ok => nomatch ok
  | .nat, _, ok => nomatch ok
  | .fin _, _, ok => nomatch ok
  | .seq _ _, _, ok => nomatch ok
  | .tuple _, _, ok => nomatch ok
  | .record _ _ _, _, ok => nomatch ok
  | .variant _ _, _, ok => nomatch ok

/-- Every valid scalar is one that the scalar law allows, with no input, and crosses. -/
theorem scalar_supported (payload : HList deployModel.Val []) (v : Nat) (valid : v < 11) :
    Allows deployModel (.coin .scalar) [] payload dScalar v ∧
      Ty.Crosses deployModel.toCarriers dScalar v :=
  ⟨⟨valid, ⟨[], dScalar⟩, rfl, rfl, rfl, valid⟩, valid⟩

/-- Where the decision passes, the event meets what completeness asks. -/
theorem meetsB_sound (L : Lines deployVocab) (source : Source deployModel)
    (op : GOp deployModel) (ok : meetsB L.prover source op = true) :
    L.Meets deployModel source op := by
  cases op with
  | flow kind giver getters at_ τ x =>
      intro same
      have either : (giver != L.prover || crossesB τ x) = true := ok
      rw [same, bne_self_eq_false, Bool.false_or] at either
      exact crossesB_sound τ x either
  | given kind owner hearers at_ ins payload τ =>
      cases kind with
      | request service => exact ok
      | coin law =>
          cases hearers with
          | nil => exact ok
          | cons first rest =>
              have all : (isScalarLaw law && ins.isEmpty && isScalarTy τ) = true := ok
              simp only [Bool.and_eq_true, List.isEmpty_iff] at all
              obtain ⟨⟨scalar, rfl⟩, type⟩ := all
              cases isScalarLaw_eq law scalar
              cases isScalarTy_eq τ type
              exact fun v valid => scalar_supported payload v valid

/-- Where the decision passes, every permitted reply is among the replies listed. -/
theorem repliesAt_hold (prover : Role) (source : Source deployModel) (op : GOp deployModel)
    (ok : meetsB prover source op = true) (reply : (GSig deployModel).Reply op)
    (permitted : Source.Replies deployModel source op reply) : reply ∈ repliesAt source op := by
  cases op with
  | flow kind giver getters at_ τ x => exact List.mem_singleton.mpr rfl
  | given kind owner hearers at_ ins payload τ =>
      cases kind with
      | request service =>
          have given : source at_ τ = some reply := permitted
          show reply ∈ (source at_ τ).toList
          rw [given]
          exact List.mem_singleton.mpr rfl
      | coin law =>
          cases hearers with
          | nil =>
              have given : source at_ τ = some reply := permitted
              show reply ∈ (source at_ τ).toList
              rw [given]
              exact List.mem_singleton.mpr rfl
          | cons first rest =>
              have all : (isScalarLaw law && ins.isEmpty && isScalarTy τ) = true := ok
              simp only [Bool.and_eq_true, List.isEmpty_iff] at all
              obtain ⟨⟨scalar, rfl⟩, type⟩ := all
              cases isScalarLaw_eq law scalar
              cases isScalarTy_eq τ type
              have allowed : Allows deployModel (.coin .scalar) [] payload dScalar reply :=
                permitted
              exact List.mem_range.mpr allowed.1

/-- **The completeness of a protocol of the fixtures against a source, by evaluation**: where
the check passes to a depth, with a decision of the recovery's condition on the wire of a
path. -/
theorem completeFor_by (L : Lines deployVocab) (values : HList (LVal deployModel) L.entry.ins)
    (source : Source deployModel) (depth : Nat)
    (recovers : Transport.Wire deployModel → Bool)
    (sound : ∀ wire, recovers wire = true → L.Recovers deployModel values wire)
    (checked : Process.followsBy (repliesAt source) (fun _ op => meetsB L.prover source op)
      (fun wire op reply =>
        wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
      (fun wire _ => recovers wire)
      (protocolMeaning deployModel L.admitted.program L.callee [] values) depth [] = true) :
    L.CompleteFor deployModel values source (fun _ => True) :=
  Process.followsBy_sound
    (fun _ op ok reply permitted => repliesAt_hold L.prover source op ok reply permitted)
    (fun _ op ok => meetsB_sound L source op ok) (fun wire _ ok => ⟨trivial, sound wire ok⟩) _
    depth [] checked

/-- The equality of two scalars or two points, decided. -/
def sameValue : (τ : deployVocab.Ty) → deployModel.Val τ → deployModel.Val τ → Bool
  | .nominal .scalar, x, y => Nat.beq x y
  | .nominal .point, x, y => Nat.beq x y
  | _, _, _ => false

theorem sameValue_sound : ∀ (τ : deployVocab.Ty) (x y : deployModel.Val τ),
    sameValue τ x y = true → x = y
  | .nominal .scalar, _, _, ok => Nat.eq_of_beq_eq_true ok
  | .nominal .point, _, _, ok => Nat.eq_of_beq_eq_true ok
  | .bool, _, _, ok => nomatch ok
  | .nat, _, _, ok => nomatch ok
  | .fin _, _, _, ok => nomatch ok
  | .seq _ _, _, _, ok => nomatch ok
  | .tuple _, _, _, ok => nomatch ok
  | .record _ _ _, _, _, ok => nomatch ok
  | .variant _ _, _, _, ok => nomatch ok

/-! ## The Schnorr scheme, read as it comes -/

/-- **The Schnorr protocol as written is complete against the source of the nonce `5`**: at
each of the eleven challenges it returns, its messages cross, and the source answers the
nonce. -/
theorem schnorr_completeFor :
    schnorrLines.CompleteFor deployModel schnorrValues (fixedNonceSource 5) (fun _ => True) :=
  completeFor_by schnorrLines schnorrValues (fixedNonceSource 5) 64 (fun _ => true)
    (fun wire _ => schnorrLines.recovers_of_none deployModel schnorr_plain.2.2 _ wire)
    (by kernel_rfl)

/-- The statement of the Schnorr scheme's inputs is the point `13`. -/
theorem schnorr_statement :
    inputsStatement deployModel schnorrLines.prover schnorrLines.verifier schnorrValues =
      [⟨dPoint, (13 : Nat)⟩] := by
  kernel_rfl

/-- **The Schnorr scheme is accepted, from its protocol's completeness on every path**: the
theorem gives that it is accepted or a coin's draws run out, and the protocol under its lines
returns (`schnorr_run`), so it is accepted. -/
theorem schnorr_complete_on_every_path :
    schnorrLines.Accepted deployModel schnorrValues (fixedNonceSource 5) (fun _ => True) := by
  obtain ⟨_, _, run, _⟩ := schnorr_run
  exact schnorrLines.accepted_of_run deployModel
    (schnorrLines.complete deployModel schnorr_plain.2.1 schnorr_plain.1 schnorr_layout_lawful
      schnorrValues (fixedNonceSource 5) (fun _ => True)
      (fun input inside => by
        rw [schnorr_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (13 : Nat) < 23))
      schnorr_completeFor)
    run

/-! ## The Schnorr scheme with its commitment recovered -/

/-- **The Schnorr protocol as written is complete against the source of the nonce `5`, for the
record that recovers the commitment**: at each of the eleven challenges, the recovery computes
the path's commitment from the statement, the challenge and the response. -/
theorem compact_completeFor :
    compactLines.CompleteFor deployModel compactValues (fixedNonceSource 5) (fun _ => True) :=
  completeFor_by compactLines compactValues (fixedNonceSource 5) 64
    (compactLines.recoversBy deployModel sameValue compactValues)
    (fun wire ok =>
      compactLines.recovers_of_by deployModel sameValue sameValue_sound compactValues wire ok)
    (by kernel_rfl)

/-- The statement of that scheme's inputs is the point `13`. -/
theorem compact_statement :
    inputsStatement deployModel compactLines.prover compactLines.verifier compactValues =
      [⟨dPoint, (13 : Nat)⟩] := by
  kernel_rfl

/-- **The scheme whose layout is read whole is accepted, from its protocol's completeness on
every path.** -/
theorem compact_complete_on_every_path :
    compactLines.Accepted deployModel compactValues (fixedNonceSource 5) (fun _ => True) := by
  obtain ⟨_, _, run, _⟩ := compact_run
  exact compactLines.accepted_of_run deployModel
    (compactLines.complete deployModel compact_plain.2.1 compact_plain.1 (toyLayout_lawful compactLines compact_over_the_fixtures.1 compact_over_the_fixtures.2)
      compactValues (fixedNonceSource 5) (fun _ => True)
      (fun input inside => by
        rw [compact_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (13 : Nat) < 23))
      compact_completeFor)
    run

/-! ## The authored scheme -/

/-- **The authored scheme's protocol as written is complete against the source of the nonce
`5`**: no coin is heard, so there is one path. -/
theorem authored_completeFor :
    authoredLines.CompleteFor deployModel authoredValues (fixedNonceSource 5) (fun _ => True) :=
  completeFor_by authoredLines authoredValues (fixedNonceSource 5) 64 (fun _ => true)
    (fun wire _ => authoredLines.recovers_of_none deployModel authored_plain.2.2.2.1 _ wire)
    (by kernel_rfl)

/-- The statement of the authored scheme's inputs is the point `13`. -/
theorem authored_statement :
    inputsStatement deployModel authoredLines.prover authoredLines.verifier authoredValues =
      [⟨dPoint, (13 : Nat)⟩] := by
  kernel_rfl

/-- **The authored scheme is accepted, from its protocol's completeness on every path.** -/
theorem authored_complete_on_every_path :
    authoredLines.Accepted deployModel authoredValues (fixedNonceSource 5) (fun _ => True) := by
  obtain ⟨_, _, run, _⟩ := authored_run
  exact authoredLines.accepted_of_run deployModel
    (authoredLines.complete deployModel authored_plain.2.2.1 authored_plain.2.1 (toyLayout_lawful authoredLines authored_plain.2.2.2.2.1 authored_plain.2.2.2.2.2)
      authoredValues (fixedNonceSource 5) (fun _ => True)
      (fun input inside => by
        rw [authored_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (13 : Nat) < 23))
      authored_completeFor)
    run

/-! ## Blocks under an application -/

/-- **The protocol of the scheme with two blocks under an application is complete against the
source whose nonce differs by the block**: at each of the hundred and twenty-one pairs of
challenges both rounds' checks pass and the four messages cross. -/
theorem blocks_completeFor :
    blocksLines.CompleteFor deployModel blocksValues (noncesByBlock [10, 6])
      (fun _ => True) :=
  completeFor_by blocksLines blocksValues (noncesByBlock [10, 6]) 64 (fun _ => true)
    (fun wire _ => blocksLines.recovers_of_none deployModel blocks_plain.2.2.1 _ wire)
    (by kernel_rfl)

/-- The statement of that scheme's inputs is the point `16`. -/
theorem blocks_statement :
    inputsStatement deployModel blocksLines.prover blocksLines.verifier blocksValues =
      [⟨dPoint, (16 : Nat)⟩] := by
  kernel_rfl

/-- **The scheme with blocks under an application is accepted, from its protocol's completeness
on every path.** -/
theorem blocks_complete_on_every_path :
    blocksLines.Accepted deployModel blocksValues (noncesByBlock [10, 6]) (fun _ => True) := by
  obtain ⟨_, _, run, _⟩ := blocks_run
  exact blocksLines.accepted_of_run deployModel
    (blocksLines.complete deployModel blocks_plain.2.1 blocks_plain.1 (toyLayout_lawful blocksLines blocks_plain.2.2.2.1 blocks_plain.2.2.2.2)
      blocksValues (noncesByBlock [10, 6]) (fun _ => True)
      (fun input inside => by
        rw [blocks_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (16 : Nat) < 23))
      blocks_completeFor)
    run

/-! ## The second conclusion: a suite whose decoder gives nothing -/

/-- The Schnorr scheme over the suite whose decoder of a scalar gives nothing for a byte from
`88` on, with one draw: a coin's draws run out where the suite squeezes such a byte. -/
def rejectingDecl : Declaration :=
  { schnorrDecl with key := ⟨77⟩, construction := .derived rejectingSuite none }

theorem rejecting_resolves : (linesOf rejectingDecl).isSome = true := by decide +kernel

/-- The record of that scheme. -/
@[irreducible] noncomputable def rejectingLines : Lines deployVocab :=
  (linesOf rejectingDecl).get rejecting_resolves

/-- Its inputs at the witness `7` and the statement `13`. -/
noncomputable def rejectingValues : HList (LVal deployModel) rejectingLines.entry.ins :=
  (schnorrInputs rejectingLines.entry.ins 7 13).get (by decide +kernel)

theorem rejecting_plain :
    rejectingLines.declaration.retry = none ∧
      rejectingLines.declaration.samples.isEmpty = true ∧ rejectingLines.recovered = [] ∧
      rejectingLines.admitted = admittedSuite ∧
      rejectingLines.layout.module = toyLayoutModule ∧ rejectingLines.derived.isSome = true :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- Its protocol is Schnorr's, and is complete against the source of the nonce `1`: the
hypothesis does not read the suite's decoder. -/
theorem rejecting_completeFor :
    rejectingLines.CompleteFor deployModel rejectingValues (fixedNonceSource 1)
      (fun _ => True) :=
  completeFor_by rejectingLines rejectingValues (fixedNonceSource 1) 64 (fun _ => true)
    (fun wire _ => rejectingLines.recovers_of_none deployModel rejecting_plain.2.2.1 _ wire)
    (by kernel_rfl)

theorem rejecting_statement :
    inputsStatement deployModel rejectingLines.prover rejectingLines.verifier
        rejectingValues = [⟨dPoint, (13 : Nat)⟩] := by
  kernel_rfl

/-- **Every hypothesis of the theorem is met at that scheme, and a coin's draws run out**:
against the nonce `1` the protocol under its lines stops at the challenge, whose one draw the
decoder refuses. The theorem's second conclusion is not empty. -/
theorem rejecting_draws_run_out :
    rejectingLines.DrawsRunOut deployModel rejectingValues (fixedNonceSource 1) := by
  have either := rejectingLines.complete deployModel rejecting_plain.2.1 rejecting_plain.1
    (toyLayout_lawful rejectingLines rejecting_plain.2.2.2.1 rejecting_plain.2.2.2.2.1)
    rejectingValues (fixedNonceSource 1) (fun _ => True)
    (fun input inside => by
      rw [rejecting_statement] at inside
      cases List.mem_singleton.mp inside
      exact (by decide : (13 : Nat) < 23))
    rejecting_completeFor
  obtain ⟨events, who, why, stopped, _⟩ :=
    grun_stopped_of_run (source := fixedNonceSource 1)
      (rejectingLines.protocolAt deployModel .derived rejectingValues 0) 512
      (fun _ _ why =>
        if why = Telling.exhaustedAt Lines.tells ⟨[], ⟨13⟩⟩ then some () else none)
      (a := ()) (by kernel_rfl)
  rcases either with ⟨_, _, returned, _⟩ | runsOut
  · cases (GRun.unique deployModel returned stopped).2
  · exact runsOut

/-- So that scheme is not accepted at these inputs against this source: its run is the only
one, and it stops. -/
theorem rejecting_is_not_accepted :
    ¬rejectingLines.Accepted deployModel rejectingValues (fixedNonceSource 1)
      (fun _ => True) := by
  intro ⟨_, _, returned, _⟩
  obtain ⟨_, _, _, _, stopped, _⟩ := rejecting_draws_run_out
  cases (GRun.unique deployModel returned stopped).2

/-! ## A control: a recovery that gives the statement's point -/

/-- The scalar `c` as a value of the scalar type, and nothing at another type. -/
def scalarAt (c : Nat) : (τ : deployVocab.Ty) → Option (deployModel.Val τ)
  | .nominal .scalar => some (c : Nat)
  | _ => none

/-- A reply at each event along one path: the scalar `c` at a scalar coin that a role hears,
the source's answer at every other value. -/
def replyAt (c : Nat) (source : Source deployModel) :
    (op : GOp deployModel) → Option ((GSig deployModel).Reply op)
  | .flow .. => some ()
  | .given kind _ hearers at_ ins _ τ =>
      match kind, hearers with
      | .coin law, _ :: _ =>
          if isScalarLaw law && ins.isEmpty then scalarAt c τ else none
      | _, _ => source at_ τ

/-- Such a reply is a permitted one, where the scalar is in range. -/
theorem replyAt_permitted (c : Nat) (below : c < 11) (source : Source deployModel)
    (op : GOp deployModel) (reply : (GSig deployModel).Reply op)
    (chosen : replyAt c source op = some reply) :
    Source.Replies deployModel source op reply := by
  cases op with
  | flow kind giver getters at_ τ x => trivial
  | given kind owner hearers at_ ins payload τ =>
      cases kind with
      | request service => exact chosen
      | coin law =>
          cases hearers with
          | nil => exact chosen
          | cons first rest =>
              have picked : (if (isScalarLaw law && ins.isEmpty) = true then scalarAt c τ
                else none) = some reply := chosen
              by_cases scalar : (isScalarLaw law && ins.isEmpty) = true
              · rw [ite_eq_left scalar] at picked
                simp only [Bool.and_eq_true, List.isEmpty_iff] at scalar
                obtain ⟨law_, rfl⟩ := scalar
                cases isScalarLaw_eq law law_
                cases τ with
                | nominal key =>
                    cases key with
                    | scalar =>
                        cases picked
                        exact (scalar_supported payload c below).1
                    | point => cases picked
                | _ => cases picked
              · rw [ite_eq_right scalar] at picked
                cases picked

/-- **The hypothesis fails at the scheme whose recovery gives the statement's point, by the
recovery's condition**: the scheme's protocol is Schnorr's, which returns at every challenge,
and on the path whose challenge is `10`, against the nonce `1`, the wire is
`otherRecoverySent`, whose commitment is `2`, where the recovery gives the point `13`. So
`Lines.complete` says nothing of this scheme at these inputs; on its run the verifier refuses
the prover's proof (the native row `lines_other_recovery_refuses_its_own_proof`). -/
theorem other_recovery_is_not_complete :
    ¬otherRecoveryLines.CompleteFor deployModel otherRecoveryValues (fixedNonceSource 1)
      (fun _ => True) := by
  intro complete
  have walked : (Process.walk (replyAt 10 (fixedNonceSource 1))
      (fun wire op reply =>
        wire ++ Telling.wireStep otherRecoveryLines.prover otherRecoveryLines.verifier
          Lines.tellsProver op reply)
      (protocolMeaning deployModel otherRecoveryLines.admitted.program otherRecoveryLines.callee
        [] otherRecoveryValues) 64 []).map (fun out => (out.1, out.2.toBool)) =
        some (otherRecoverySent, true) := by
    kernel_rfl
  cases path : Process.walk (replyAt 10 (fixedNonceSource 1))
      (fun wire op reply =>
        wire ++ Telling.wireStep otherRecoveryLines.prover otherRecoveryLines.verifier
          Lines.tellsProver op reply)
      (protocolMeaning deployModel otherRecoveryLines.admitted.program otherRecoveryLines.callee
        [] otherRecoveryValues) 64 [] with
  | none => rw [path] at walked; cases walked
  | some out =>
      rw [path] at walked
      obtain ⟨wire, returned⟩ := Prod.mk.inj (Option.some.inj walked)
      have done := Process.Follows.walked
        (replyAt_permitted 10 (by decide) (fixedNonceSource 1)) _ 64 [] complete out path
      obtain ⟨state, ended⟩ := out
      cases ended with
      | error _ => cases returned
      | ok result =>
          cases wire
          exact other_recovery_fails done.2

/-! ## A control: a witness that is not the statement's -/

/-- The inputs of the Schnorr scheme's entry at the witness `6` and the statement `13`, which
is the point of the witness `7`. -/
noncomputable def wrongWitnessValues : HList (LVal deployModel) schnorrLines.entry.ins :=
  (schnorrInputs schnorrLines.entry.ins 6 13).get (by decide +kernel)

/-- **The hypothesis fails where the protocol stops**: at a witness that is not the
statement's the verifier's check fails on the path whose challenge is `1`, and the protocol
as written stops there. The hypothesis asks that it never stops. -/
theorem wrong_witness_is_not_complete :
    ¬schnorrLines.CompleteFor deployModel wrongWitnessValues (fixedNonceSource 5)
      (fun _ => True) := by
  intro complete
  have walked : (Process.walk (replyAt 1 (fixedNonceSource 5))
      (fun wire op reply =>
        wire ++ Telling.wireStep schnorrLines.prover schnorrLines.verifier Lines.tellsProver op
          reply)
      (protocolMeaning deployModel schnorrLines.admitted.program schnorrLines.callee []
        wrongWitnessValues) 64 []).map (fun out => out.2.toBool) = some false := by
    kernel_rfl
  cases path : Process.walk (replyAt 1 (fixedNonceSource 5))
      (fun wire op reply =>
        wire ++ Telling.wireStep schnorrLines.prover schnorrLines.verifier Lines.tellsProver op
          reply)
      (protocolMeaning deployModel schnorrLines.admitted.program schnorrLines.callee []
        wrongWitnessValues) 64 [] with
  | none => rw [path] at walked; cases walked
  | some out =>
      rw [path] at walked
      have stopped : out.2.toBool = false := Option.some.inj walked
      have done := Process.Follows.walked
        (replyAt_permitted 1 (by decide) (fixedNonceSource 5)) _ 64 [] complete out path
      obtain ⟨state, ended⟩ := out
      cases ended with
      | error _ => exact done
      | ok _ => cases stopped

end Zkc.Core.Tests.Deployment
