import Zkc.Tests.Core.Deployment.LineComplete

/-!
Completeness from the protocol on every path, at records of the fixtures.

`Lines.complete` takes the completeness of the protocol as written against a source
(`Lines.CompleteFor`): at each number below the scheme's attempts, on every path whose coins
that a role hears range over their laws and whose other given values are the source's, each
event meets what completeness asks there, where the protocol returns the recovery computes the
recovered messages of the path's wire, and it stops only where the scheme declares a retry,
naming the prover with the reason `abort`. Here that hypothesis is proved of protocols of the
fixtures by an evaluation in the kernel (`Process.followsBy`, sound by
`Process.followsBy_sound`), at every number: at a scalar coin that a role hears the replies are
the eleven scalars, the support of the fixtures' scalar law, and at every other given value
the one reply is the source's. Each protocol has no output, and the condition on its results
is the trivial one.

The theorem gives the scheme's outcome (`Lines.Outcome`), one of three cases. A run against a
source at a number is the only one, so the accepted case follows from the outcome and the
runs of `LineComplete.lean` (`Lines.Outcome.accepted`): there the theorem gives that the two
roles do their parts. The other two cases are statements about runs, and are shown from runs
at records where the theorem's hypotheses are met. Each case is met.

**Accepted**, at the number `0` of a scheme with no retry:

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

**Accepted at a later number**, of a retried scheme, the numbers before it aborting:

- The retried scheme (`retry_complete_on_every_path`): at the number `1`. Its protocol at the
  number `0` aborts at every challenge, and at the three other numbers returns at every
  challenge (`retry_paths`); the hypothesis is evaluated at the four numbers, the two that
  the run does not reach among them.
- The retried scheme whose abort reads the public coin
  (`coin_abort_complete_on_every_path`): at the number `2`. At every number its protocol
  aborts on the path whose challenge is `2` and returns on the ten others
  (`coin_abort_paths`), so no number of it is complete without the stop that the hypothesis
  allows.

**A coin's draws run out**:

- At a scheme with no retry (`rejecting_draws_run_out`): the Schnorr scheme over a suite whose
  decoder gives nothing for most bytes. Every hypothesis holds, a coin's draws run out at the
  number `0`, and the scheme is not accepted (`rejecting_is_not_accepted`). The hypothesis
  does not read the suite's decoder, so only the run tells the two apart.
- At a retried scheme, after an abort (`retry_rejecting_draws_run_out`): the retried scheme
  over that suite, against the nonces `4` and `5`. The number `0` aborts
  (`retry_rejecting_aborts_first`: the challenge `10` is decoded), and at the number `1` the
  one draw of the challenge is refused.

**Every number aborts** (`coin_abort_every_number_aborts`): the scheme whose abort reads the
public coin, against the nonces `6`, `5`, `8`, `9`, `4`, the first four of which abort. Every
hypothesis holds (`coin_abort_exhausts_outcome`), the four numbers have the commitments `18`,
`9`, `3` and `6`, each followed by the challenge `2`, and the scheme is accepted at none
(`coin_abort_exhausts_is_not_accepted`). Against that source the retried prover stops
`exhausted` (the native row `lines_abort_on_the_public_coin_exhausts`); the theorem does not
state that stop.

Four controls, each by one walked path (`Process.walk`). `other_recovery_is_not_complete`:
the scheme whose recovery gives the statement's point fails the hypothesis by the recovery's
condition (its protocol is Schnorr's and returns at every challenge): on the path whose
challenge is `10` the commitment is `2` and the recovery gives `13`.
`wrong_witness_is_not_complete`: at a witness that is not the statement's, the protocol stops
on the path whose challenge is `1`, and the hypothesis allows a scheme with no retry no stop.
`retry_wrong_witness_is_not_complete`: at the retried scheme and such a witness, the protocol
at the number `1` stops on that path with a stop that is no abort of the prover's, which the
hypothesis does not allow a retried scheme either. `abort_without_retry_is_not_complete`: the
protocol whose abort reads the public coin, under a scheme that declares no retry, stops on
the path whose challenge is `2` naming the prover with the reason `abort`; of the three parts
of the allowed stop, the declared retry alone is missing.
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

/-- Whether a stop is one that completeness allows a path of a scheme (`Lines.AbortStop`),
decided: the scheme declares a retry, and the stop names the prover with the reason
`abort`. -/
def abortStopB (L : Lines deployVocab) (stop : List Role × Stop) : Bool :=
  L.declaration.retry.isSome && decide (L.prover ∈ stop.1) && stop.2.isAbort

theorem abortStopB_iff (L : Lines deployVocab) (stop : List Role × Stop) :
    abortStopB L stop = true ↔ L.AbortStop stop := by
  simp only [abortStopB, Bool.and_eq_true, decide_eq_true_eq, Lines.AbortStop, and_assoc]

/-- **The completeness of a protocol of the fixtures against a source, by evaluation**: where
the check passes to a depth at every number below the scheme's attempts, with a decision of
the recovery's condition on the wire of a path. -/
theorem completeFor_by (L : Lines deployVocab) (values : HList (LVal deployModel) L.entry.ins)
    (source : Source deployModel) (depth : Nat)
    (recovers : Transport.Wire deployModel → Bool)
    (sound : ∀ wire, recovers wire = true → L.Recovers deployModel values wire)
    (checked : ((List.range L.attempts).all fun j =>
      Process.followsBy (repliesAt source) (fun _ op => meetsB L.prover source op)
        (fun wire op reply =>
          wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
        (fun wire _ => recovers wire) (fun _ stop => abortStopB L stop)
        (L.writtenAt deployModel values j) depth []) = true) :
    L.CompleteFor deployModel values source (fun _ => True) := fun j below =>
  Process.followsBy_sound
    (fun _ op ok reply permitted => repliesAt_hold L.prover source op ok reply permitted)
    (fun _ op ok => meetsB_sound L source op ok) (fun wire _ ok => ⟨trivial, sound wire ok⟩)
    (fun _ stop ok => (abortStopB_iff L stop).mp ok) _ depth []
    (List.all_eq_true.mp checked j (List.mem_range.mpr below))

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
theorem gives its outcome, and the protocol under its lines returns at the number `0`
(`schnorr_run`), so it is accepted there. -/
theorem schnorr_complete_on_every_path :
    schnorrLines.Accepted deployModel schnorrValues (fixedNonceSource 5) (fun _ => True) 0 := by
  obtain ⟨_, _, run, _⟩ := schnorr_run
  exact (schnorrLines.complete deployModel schnorr_plain.2.1
      schnorr_layout_lawful
      (fun bound site declared => by rw [schnorr_plain.1] at declared; cases declared)
      schnorrValues (fixedNonceSource 5) (fun _ => True)
      (fun input inside => by
        rw [schnorr_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (13 : Nat) < 23))
      schnorr_completeFor).accepted (by decide +kernel)
    (fun j before => absurd before (Nat.not_lt_zero j)) run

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
    compactLines.Accepted deployModel compactValues (fixedNonceSource 5) (fun _ => True) 0 := by
  obtain ⟨_, _, run, _⟩ := compact_run
  exact (compactLines.complete deployModel compact_plain.2.1
      (toyLayout_lawful compactLines compact_over_the_fixtures.1 compact_over_the_fixtures.2)
      (fun bound site declared => by rw [compact_plain.1] at declared; cases declared)
      compactValues (fixedNonceSource 5) (fun _ => True)
      (fun input inside => by
        rw [compact_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (13 : Nat) < 23))
      compact_completeFor).accepted (by decide +kernel)
    (fun j before => absurd before (Nat.not_lt_zero j)) run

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
    authoredLines.Accepted deployModel authoredValues (fixedNonceSource 5) (fun _ => True) 0 := by
  obtain ⟨_, _, run, _⟩ := authored_run
  exact (authoredLines.complete deployModel authored_plain.2.2.1
      (toyLayout_lawful authoredLines authored_plain.2.2.2.2.1 authored_plain.2.2.2.2.2)
      (fun bound site declared => by rw [authored_plain.2.1] at declared; cases declared)
      authoredValues (fixedNonceSource 5) (fun _ => True)
      (fun input inside => by
        rw [authored_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (13 : Nat) < 23))
      authored_completeFor).accepted (by decide +kernel)
    (fun j before => absurd before (Nat.not_lt_zero j)) run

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
    blocksLines.Accepted deployModel blocksValues (noncesByBlock [10, 6]) (fun _ => True) 0 := by
  obtain ⟨_, _, run, _⟩ := blocks_run
  exact (blocksLines.complete deployModel blocks_plain.2.1
      (toyLayout_lawful blocksLines blocks_plain.2.2.2.1 blocks_plain.2.2.2.2)
      (fun bound site declared => by rw [blocks_plain.1] at declared; cases declared)
      blocksValues (noncesByBlock [10, 6]) (fun _ => True)
      (fun input inside => by
        rw [blocks_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (16 : Nat) < 23))
      blocks_completeFor).accepted (by decide +kernel)
    (fun j before => absurd before (Nat.not_lt_zero j)) run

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
decoder refuses. That case of the outcome is not empty. -/
theorem rejecting_draws_run_out :
    rejectingLines.DrawsRunOut deployModel rejectingValues (fixedNonceSource 1) 0 := by
  have either := (rejectingLines.complete deployModel rejecting_plain.2.1
    (toyLayout_lawful rejectingLines rejecting_plain.2.2.2.1 rejecting_plain.2.2.2.2.1)
    (fun bound site declared => by rw [rejecting_plain.1] at declared; cases declared)
    rejectingValues (fixedNonceSource 1) (fun _ => True)
    (fun input inside => by
      rw [rejecting_statement] at inside
      cases List.mem_singleton.mp inside
      exact (by decide : (13 : Nat) < 23))
    rejecting_completeFor).single rejecting_plain.1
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
      (fun _ => True) 0 := by
  intro ⟨_, _, returned, _⟩
  obtain ⟨_, _, _, _, stopped, _⟩ := rejecting_draws_run_out
  cases (GRun.unique deployModel returned stopped).2

/-! ## The retried scheme: accepted at the number `1` -/

/-- **The retried protocol as written is complete against the source of the nonces `3` and
`4`**: at each of its four numbers and each of the eleven challenges it returns, or stops
naming the prover with the reason `abort`. -/
theorem retry_completeFor :
    retryLines.CompleteFor deployModel retryValues (noncesByAttempt [3, 4]) (fun _ => True) :=
  completeFor_by retryLines retryValues (noncesByAttempt [3, 4]) 64 (fun _ => true)
    (fun wire _ => retryLines.recovers_of_none deployModel retry_plain.2.1 _ wire)
    (by kernel_rfl)

theorem retry_statement :
    inputsStatement deployModel retryLines.prover retryLines.verifier retryValues =
      [⟨dPoint, (13 : Nat)⟩] := by
  kernel_rfl

/-- **The retried scheme is accepted at the number `1`, from its protocol's completeness on
every path**: the theorem gives its outcome, the number `0` aborts (`retry_aborts_first`) and
the run at the number `1` returns (`retry_second_run_returns`). -/
theorem retry_complete_on_every_path :
    retryLines.Accepted deployModel retryValues (noncesByAttempt [3, 4]) (fun _ => True) 1 := by
  obtain ⟨_, _, run, _⟩ := retry_second_run_returns
  exact (retryLines.complete deployModel retry_plain.1
      (toyLayout_lawful retryLines retry_plain.2.2.1 retry_plain.2.2.2)
      (fun bound site declared => by
        rw [retry_declared] at declared
        cases declared
        exact retry_once)
      retryValues (noncesByAttempt [3, 4]) (fun _ => True)
      (fun input inside => by
        rw [retry_statement] at inside
        cases List.mem_singleton.mp inside
        exact (by decide : (13 : Nat) < 23))
      retry_completeFor).accepted (by decide +kernel)
    (fun j before => by
      obtain rfl : j = 0 := Nat.lt_one_iff.mp before
      exact retry_aborts_first)
    run

/-! ## The abort that reads the public coin: accepted at the number `2`, and never -/

theorem coin_abort_statement :
    inputsStatement deployModel coinAbortLines.prover coinAbortLines.verifier coinAbortValues =
      [⟨dPoint, (12 : Nat)⟩] := by
  kernel_rfl

/-- The outcome of the scheme whose abort reads the public coin, against a source for which
its protocol is complete. -/
theorem coin_abort_outcome (source : Source deployModel)
    (complete : coinAbortLines.CompleteFor deployModel coinAbortValues source (fun _ => True)) :
    coinAbortLines.Outcome deployModel coinAbortValues source (fun _ => True) :=
  coinAbortLines.complete deployModel coin_abort_plain.2.1
    (toyLayout_lawful coinAbortLines coin_abort_plain.2.2.2.1 coin_abort_plain.2.2.2.2)
    (fun bound site declared => by
      rw [coin_abort_plain.1] at declared
      cases declared
      exact coin_abort_once)
    coinAbortValues source (fun _ => True)
    (fun input inside => by
      rw [coin_abort_statement] at inside
      cases List.mem_singleton.mp inside
      exact (by decide : (12 : Nat) < 23))
    complete

/-- **Its protocol as written is complete against the source of the nonces `6`, `5` and
`4`**: at each of its four numbers it returns on ten of the eleven paths and, on the path
whose challenge is `2`, stops naming the prover with the reason `abort`. -/
theorem coin_abort_completeFor :
    coinAbortLines.CompleteFor deployModel coinAbortValues (noncesByAttempt [6, 5, 4])
      (fun _ => True) :=
  completeFor_by coinAbortLines coinAbortValues (noncesByAttempt [6, 5, 4]) 64 (fun _ => true)
    (fun wire _ => coinAbortLines.recovers_of_none deployModel coin_abort_plain.2.2.1 _ wire)
    (by kernel_rfl)

/-- **That scheme is accepted at the number `2`, from its protocol's completeness on every
path**: the numbers `0` and `1` abort (`coin_abort_first_runs`) and the run at the number `2`
returns. -/
theorem coin_abort_complete_on_every_path :
    coinAbortLines.Accepted deployModel coinAbortValues (noncesByAttempt [6, 5, 4])
      (fun _ => True) 2 := by
  obtain ⟨_, _, run, _⟩ := coin_abort_third_run_returns
  exact (coin_abort_outcome _ coin_abort_completeFor).accepted (by decide +kernel)
    coin_abort_first_runs run

/-- Its protocol as written is complete against the nonces `6`, `5`, `8`, `9`, `4` too: the
hypothesis does not say which path a run takes. -/
theorem coin_abort_exhausts_completeFor :
    coinAbortLines.CompleteFor deployModel coinAbortValues (noncesByAttempt [6, 5, 8, 9, 4])
      (fun _ => True) :=
  completeFor_by coinAbortLines coinAbortValues (noncesByAttempt [6, 5, 8, 9, 4]) 64
    (fun _ => true)
    (fun wire _ => coinAbortLines.recovers_of_none deployModel coin_abort_plain.2.2.1 _ wire)
    (by kernel_rfl)

/-- Every hypothesis of the theorem is met at that source. -/
theorem coin_abort_exhausts_outcome :
    coinAbortLines.Outcome deployModel coinAbortValues (noncesByAttempt [6, 5, 8, 9, 4])
      (fun _ => True) :=
  coin_abort_outcome _ coin_abort_exhausts_completeFor

/-- **And every number below the scheme's attempts aborts**: the nonces `6`, `5`, `8` and `9`
give the commitments `18`, `9`, `3` and `6`, after each of which the challenge is `2`. That
case of the outcome is not empty, at four runs no two of which have one wire. -/
theorem coin_abort_every_number_aborts (j : Nat) (below : j < coinAbortLines.attempts) :
    coinAbortLines.AbortsAt deployModel .derived coinAbortValues
      (noncesByAttempt [6, 5, 8, 9, 4]) j := by
  have four : coinAbortLines.attempts = 4 := by
    unfold Lines.attempts
    rw [coin_abort_plain.1]
  rw [four] at below
  have which : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases which with rfl | rfl | rfl | rfl
  · exact coin_abort_run_aborts _ 0 18 (by decide)
      (grun_stopped_of_run (source := noncesByAttempt [6, 5, 8, 9, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues 0) 512
        (fun events who why =>
          if coinAbortLines.prover ∈ who ∧ why.isAbort = true then
            some (coinAbortLines.sent events)
          else none)
        (a := coinAbortTried 18 2) (by kernel_rfl))
  · exact coin_abort_run_aborts _ 1 9 (by decide)
      (grun_stopped_of_run (source := noncesByAttempt [6, 5, 8, 9, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues 1) 512
        (fun events who why =>
          if coinAbortLines.prover ∈ who ∧ why.isAbort = true then
            some (coinAbortLines.sent events)
          else none)
        (a := coinAbortTried 9 2) (by kernel_rfl))
  · exact coin_abort_run_aborts _ 2 3 (by decide)
      (grun_stopped_of_run (source := noncesByAttempt [6, 5, 8, 9, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues 2) 512
        (fun events who why =>
          if coinAbortLines.prover ∈ who ∧ why.isAbort = true then
            some (coinAbortLines.sent events)
          else none)
        (a := coinAbortTried 3 2) (by kernel_rfl))
  · exact coin_abort_run_aborts _ 3 6 (by decide)
      (grun_stopped_of_run (source := noncesByAttempt [6, 5, 8, 9, 4])
        (coinAbortLines.protocolAt deployModel .derived coinAbortValues 3) 512
        (fun events who why =>
          if coinAbortLines.prover ∈ who ∧ why.isAbort = true then
            some (coinAbortLines.sent events)
          else none)
        (a := coinAbortTried 6 2) (by kernel_rfl))

/-- So the scheme is accepted at no number below its attempts against that source: the run at
a number is the only one, and it stops. -/
theorem coin_abort_exhausts_is_not_accepted (k : Nat) (below : k < coinAbortLines.attempts) :
    ¬coinAbortLines.Accepted deployModel coinAbortValues (noncesByAttempt [6, 5, 8, 9, 4])
      (fun _ => True) k := by
  intro ⟨_, _, returned, _⟩
  obtain ⟨_, _, _, stopped, _⟩ := coin_abort_every_number_aborts k below
  cases (GRun.unique deployModel returned stopped).2

/-! ## A retried scheme over the suite whose decoder gives nothing -/

/-- The retried scheme over the suite whose decoder of a scalar gives nothing for a byte from
`88` on, with one draw. -/
def retryRejectingDecl : Declaration :=
  { retryPlainDecl with key := ⟨78⟩, construction := .derived rejectingSuite none }

theorem retry_rejecting_resolves : (linesOf retryRejectingDecl).isSome = true := by
  decide +kernel

/-- The record of that scheme. -/
@[irreducible] noncomputable def retryRejectingLines : Lines deployVocab :=
  (linesOf retryRejectingDecl).get retry_rejecting_resolves

/-- Its inputs at the witness `7` and the statement `13`. -/
noncomputable def retryRejectingValues :
    HList (LVal deployModel) retryRejectingLines.entry.ins :=
  (schnorrInputs retryRejectingLines.entry.ins 7 13).get (by decide +kernel)

theorem retry_rejecting_plain :
    retryRejectingLines.declaration.retry = some (4, retrySite) ∧
      retryRejectingLines.declaration.samples.isEmpty = true ∧
      retryRejectingLines.recovered = [] ∧ retryRejectingLines.admitted = admittedSuite ∧
      retryRejectingLines.layout.module = toyLayoutModule ∧
      retryRejectingLines.derived.isSome = true :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

/-- Its protocol is the retried scheme's, and is complete against the source of the nonces `4`
and `5`: the hypothesis does not read the suite's decoder. -/
theorem retry_rejecting_completeFor :
    retryRejectingLines.CompleteFor deployModel retryRejectingValues (noncesByAttempt [4, 5])
      (fun _ => True) :=
  completeFor_by retryRejectingLines retryRejectingValues (noncesByAttempt [4, 5]) 64
    (fun _ => true)
    (fun wire _ =>
      retryRejectingLines.recovers_of_none deployModel retry_rejecting_plain.2.2.1 _ wire)
    (by kernel_rfl)

theorem retry_rejecting_statement :
    inputsStatement deployModel retryRejectingLines.prover retryRejectingLines.verifier
        retryRejectingValues = [⟨dPoint, (13 : Nat)⟩] := by
  kernel_rfl

/-- Every hypothesis of the theorem is met at that scheme. -/
theorem retry_rejecting_outcome :
    retryRejectingLines.Outcome deployModel retryRejectingValues (noncesByAttempt [4, 5])
      (fun _ => True) :=
  retryRejectingLines.complete deployModel retry_rejecting_plain.2.1
    (toyLayout_lawful retryRejectingLines retry_rejecting_plain.2.2.2.1
      retry_rejecting_plain.2.2.2.2.1)
    (fun bound site declared => by
      rw [retry_rejecting_plain.1] at declared
      cases declared
      decide +kernel)
    retryRejectingValues (noncesByAttempt [4, 5]) (fun _ => True)
    (fun input inside => by
      rw [retry_rejecting_statement] at inside
      cases List.mem_singleton.mp inside
      exact (by decide : (13 : Nat) < 23))
    retry_rejecting_completeFor

/-- **The number `0` aborts**: against the nonce `4` the commitment is `16`, the line derives
the challenge `10`, which the decoder gives, and the attempt aborts. -/
theorem retry_rejecting_aborts_first :
    retryRejectingLines.AbortsAt deployModel .derived retryRejectingValues
      (noncesByAttempt [4, 5]) 0 := by
  obtain ⟨events, who, why, run, read⟩ :=
    grun_stopped_of_run (source := noncesByAttempt [4, 5])
      (retryRejectingLines.protocolAt deployModel .derived retryRejectingValues 0) 512
      (fun events who why =>
        if retryRejectingLines.prover ∈ who ∧ why.isAbort = true then
          some (retryRejectingLines.sent events)
        else none)
      (a := [.message ⟨[], ⟨412⟩⟩ dPoint (16 : Nat),
        .told ((⟨[], ⟨413⟩⟩ : Occurrence).under (.line Lines.tellsProver)) dScalar (10 : Nat)])
      (by kernel_rfl)
  by_cases named : retryRejectingLines.prover ∈ who ∧ why.isAbort = true
  · rw [ite_eq_left named] at read
    refine ⟨events, who, why, run, named.1, named.2, ?_⟩
    rw [Option.some.inj read]
    exact ⟨(by decide : (16 : Nat) < 23), (by decide : (10 : Nat) < 11), trivial⟩
  · rw [ite_eq_right named] at read
    cases read

/-- **And at the number `1` a coin's draws run out**: against the nonce `5` the commitment is
`9`, and the decoder refuses the one draw of the challenge. A retried scheme meets that case
of the outcome after an abort. -/
theorem retry_rejecting_draws_run_out :
    retryRejectingLines.DrawsRunOut deployModel retryRejectingValues (noncesByAttempt [4, 5])
      1 := by
  obtain ⟨events, who, why, stopped, read⟩ :=
    grun_stopped_of_run (source := noncesByAttempt [4, 5])
      (retryRejectingLines.protocolAt deployModel .derived retryRejectingValues 1) 512
      (fun _ _ why =>
        if why = Telling.exhaustedAt Lines.tells ⟨[], ⟨413⟩⟩ then some () else none)
      (a := ()) (by kernel_rfl)
  refine ⟨retry_rejecting_plain.2.2.2.2.2, events, who, why, stopped, ⟨[], ⟨413⟩⟩, ?_⟩
  by_cases same : why = Telling.exhaustedAt Lines.tells ⟨[], ⟨413⟩⟩
  · exact same
  · rw [ite_eq_right same] at read
    cases read

/-- So that scheme is not accepted at the number `1` against this source. -/
theorem retry_rejecting_is_not_accepted :
    ¬retryRejectingLines.Accepted deployModel retryRejectingValues (noncesByAttempt [4, 5])
      (fun _ => True) 1 := by
  intro ⟨_, _, returned, _⟩
  obtain ⟨_, _, _, _, stopped, _⟩ := retry_rejecting_draws_run_out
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
      (otherRecoveryLines.writtenAt deployModel otherRecoveryValues 0) 64 []).map (fun out => (out.1, out.2.toBool)) =
        some (otherRecoverySent, true) := by
    kernel_rfl
  cases path : Process.walk (replyAt 10 (fixedNonceSource 1))
      (fun wire op reply =>
        wire ++ Telling.wireStep otherRecoveryLines.prover otherRecoveryLines.verifier
          Lines.tellsProver op reply)
      (otherRecoveryLines.writtenAt deployModel otherRecoveryValues 0) 64 [] with
  | none => rw [path] at walked; cases walked
  | some out =>
      rw [path] at walked
      obtain ⟨wire, returned⟩ := Prod.mk.inj (Option.some.inj walked)
      have done := Process.Follows.walked
        (replyAt_permitted 10 (by decide) (fixedNonceSource 1)) _ 64 []
        (complete 0 (by decide +kernel)) out path
      obtain ⟨state, ended⟩ := out
      cases ended with
      | error _ => cases returned
      | ok result =>
          cases wire
          exact other_recovery_fails done.2

/-! ## The end of each path at each number -/

/-- How the path of a challenge ends at a number of a scheme's attempts, against a source: `1`
where it returns, `2` where it stops with a stop that the hypothesis allows the scheme, `3`
at another stop, `0` where the walk does not end. -/
noncomputable def endOf (L : Lines deployVocab) (values : HList (LVal deployModel) L.entry.ins)
    (source : Source deployModel) (j c : Nat) : Nat :=
  match Process.walk (replyAt c source)
      (fun wire op reply =>
        wire ++ Telling.wireStep L.prover L.verifier Lines.tellsProver op reply)
      (L.writtenAt deployModel values j) 64 [] with
  | some (_, .ok _) => 1
  | some (_, .error stop) => if abortStopB L stop then 2 else 3
  | none => 0

/-- **The retried protocol aborts on all eleven paths at the number `0` and returns on all
eleven at the numbers `1` to `3`.** -/
theorem retry_paths :
    (List.range 4).map (fun j =>
        (List.range 11).map (endOf retryLines retryValues (noncesByAttempt [3, 4]) j)) =
      [List.replicate 11 2, List.replicate 11 1, List.replicate 11 1, List.replicate 11 1] := by
  kernel_rfl

/-- **The protocol whose abort reads the public coin, at each of its four numbers, aborts on
the path whose challenge is `2` and returns on the ten others.** -/
theorem coin_abort_paths :
    (List.range 4).map (fun j =>
        (List.range 11).map (endOf coinAbortLines coinAbortValues (noncesByAttempt [6, 5, 4]) j)) =
      List.replicate 4 [1, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1] := by
  kernel_rfl

/-! ## A control: a witness that is not the statement's -/

/-- The inputs of the Schnorr scheme's entry at the witness `6` and the statement `13`, which
is the point of the witness `7`. -/
noncomputable def wrongWitnessValues : HList (LVal deployModel) schnorrLines.entry.ins :=
  (schnorrInputs schnorrLines.entry.ins 6 13).get (by decide +kernel)

/-- **The hypothesis fails where the protocol stops**: at a witness that is not the
statement's the verifier's check fails on the path whose challenge is `1`, and the protocol
as written stops there. The hypothesis allows a scheme with no retry no stop. -/
theorem wrong_witness_is_not_complete :
    ¬schnorrLines.CompleteFor deployModel wrongWitnessValues (fixedNonceSource 5)
      (fun _ => True) := by
  intro complete
  have walked : (Process.walk (replyAt 1 (fixedNonceSource 5))
      (fun wire op reply =>
        wire ++ Telling.wireStep schnorrLines.prover schnorrLines.verifier Lines.tellsProver op
          reply)
      (schnorrLines.writtenAt deployModel wrongWitnessValues 0) 64 []).map (fun out => out.2.toBool) = some false := by
    kernel_rfl
  cases path : Process.walk (replyAt 1 (fixedNonceSource 5))
      (fun wire op reply =>
        wire ++ Telling.wireStep schnorrLines.prover schnorrLines.verifier Lines.tellsProver op
          reply)
      (schnorrLines.writtenAt deployModel wrongWitnessValues 0) 64 [] with
  | none => rw [path] at walked; cases walked
  | some out =>
      rw [path] at walked
      have stopped : out.2.toBool = false := Option.some.inj walked
      have done := Process.Follows.walked
        (replyAt_permitted 1 (by decide) (fixedNonceSource 5)) _ 64 []
        (complete 0 (by decide +kernel)) out path
      obtain ⟨state, ended⟩ := out
      cases ended with
      | error _ =>
          have retried := done.1
          rw [schnorr_plain.1] at retried
          cases retried
      | ok _ => cases stopped

/-! ## A control: a stop of a retried scheme that is no abort -/

/-- The inputs of the retried scheme's entry at the witness `6` and the statement `13`. -/
noncomputable def retryWrongValues : HList (LVal deployModel) retryLines.entry.ins :=
  (schnorrInputs retryLines.entry.ins 6 13).get (by decide +kernel)

/-- Whether a path's end is one that the hypothesis allows a scheme: a result, or a stop that
names the prover with the reason `abort` where the scheme declares a retry. -/
def endAllowed (L : Lines deployVocab) {A : Type} : Except (List Role × Stop) A → Bool
  | .ok _ => true
  | .error stop => abortStopB L stop

/-- **The hypothesis fails at a retried scheme whose protocol stops for another reason**: at a
witness that is not the statement's, the protocol at the number `1` stops on the path whose
challenge is `1` with the verifier's refusal, which is no abort of the prover's. The stop that
the hypothesis allows a retried scheme is that one alone. -/
theorem retry_wrong_witness_is_not_complete :
    ¬retryLines.CompleteFor deployModel retryWrongValues (noncesByAttempt [3, 4])
      (fun _ => True) := by
  intro complete
  have walked : (Process.walk (replyAt 1 (noncesByAttempt [3, 4]))
      (fun wire op reply =>
        wire ++ Telling.wireStep retryLines.prover retryLines.verifier Lines.tellsProver op
          reply)
      (retryLines.writtenAt deployModel retryWrongValues 1) 64 []).map
        (fun out => endAllowed retryLines out.2) = some false := by
    kernel_rfl
  cases path : Process.walk (replyAt 1 (noncesByAttempt [3, 4]))
      (fun wire op reply =>
        wire ++ Telling.wireStep retryLines.prover retryLines.verifier Lines.tellsProver op
          reply)
      (retryLines.writtenAt deployModel retryWrongValues 1) 64 [] with
  | none => rw [path] at walked; cases walked
  | some out =>
      rw [path] at walked
      have refused : endAllowed retryLines out.2 = false := Option.some.inj walked
      have done := Process.Follows.walked
        (replyAt_permitted 1 (by decide) (noncesByAttempt [3, 4])) _ 64 []
        (complete 1 (by decide +kernel)) out path
      obtain ⟨state, ended⟩ := out
      cases ended with
      | error stop =>
          have allowed : abortStopB retryLines stop = true :=
            (abortStopB_iff retryLines stop).mpr done
          have refused' : abortStopB retryLines stop = false := refused
          rw [allowed] at refused'
          cases refused'
      | ok _ => cases refused

/-! ## A control: an abort of the prover under a scheme that declares no retry -/

/-- The scheme of the protocol whose abort reads the public coin, with no retry declared. -/
def abortWithoutRetryDecl : Declaration :=
  { coinAbortDecl with key := ⟨79⟩, retry := none }

theorem abort_without_retry_resolves : (linesOf abortWithoutRetryDecl).isSome = true := by
  decide +kernel

/-- The record of that scheme. -/
@[irreducible] noncomputable def abortWithoutRetryLines : Lines deployVocab :=
  (linesOf abortWithoutRetryDecl).get abort_without_retry_resolves

/-- Its inputs at the witness `10` and the statement `12`. -/
noncomputable def abortWithoutRetryValues :
    HList (LVal deployModel) abortWithoutRetryLines.entry.ins :=
  (schnorrInputs abortWithoutRetryLines.entry.ins 10 12).get (by decide +kernel)

/-- Whether a path's end is a stop that names the prover with the reason `abort`. -/
def proverAborts (L : Lines deployVocab) {A : Type} : Except (List Role × Stop) A → Bool
  | .ok _ => false
  | .error stop => decide (L.prover ∈ stop.1) && stop.2.isAbort

/-- **The hypothesis fails where the prover aborts and no retry is declared**: on the path
whose challenge is `2` the protocol stops naming the prover with the reason `abort`, which is
the stop that the hypothesis allows a retried scheme; this scheme declares no retry. So of the
three parts of the allowed stop the declared retry alone decides here. -/
theorem abort_without_retry_is_not_complete :
    ¬abortWithoutRetryLines.CompleteFor deployModel abortWithoutRetryValues
      (noncesByAttempt [6, 5, 4]) (fun _ => True) := by
  intro complete
  have walked : (Process.walk (replyAt 2 (noncesByAttempt [6, 5, 4]))
      (fun wire op reply =>
        wire ++ Telling.wireStep abortWithoutRetryLines.prover abortWithoutRetryLines.verifier
          Lines.tellsProver op reply)
      (abortWithoutRetryLines.writtenAt deployModel abortWithoutRetryValues 0) 64 []).map
        (fun out => (endAllowed abortWithoutRetryLines out.2,
          proverAborts abortWithoutRetryLines out.2)) = some (false, true) := by
    kernel_rfl
  cases path : Process.walk (replyAt 2 (noncesByAttempt [6, 5, 4]))
      (fun wire op reply =>
        wire ++ Telling.wireStep abortWithoutRetryLines.prover abortWithoutRetryLines.verifier
          Lines.tellsProver op reply)
      (abortWithoutRetryLines.writtenAt deployModel abortWithoutRetryValues 0) 64 [] with
  | none => rw [path] at walked; cases walked
  | some out =>
      rw [path] at walked
      have refused : endAllowed abortWithoutRetryLines out.2 = false :=
        (Prod.mk.inj (Option.some.inj walked)).1
      have done := Process.Follows.walked
        (replyAt_permitted 2 (by decide) (noncesByAttempt [6, 5, 4])) _ 64 []
        (complete 0 (by decide +kernel)) out path
      obtain ⟨state, ended⟩ := out
      cases ended with
      | error stop =>
          have allowed : abortStopB abortWithoutRetryLines stop = true :=
            (abortStopB_iff abortWithoutRetryLines stop).mpr done
          have refused' : abortStopB abortWithoutRetryLines stop = false := refused
          rw [allowed] at refused'
          cases refused'
      | ok _ => cases refused

end Zkc.Core.Tests.Deployment
