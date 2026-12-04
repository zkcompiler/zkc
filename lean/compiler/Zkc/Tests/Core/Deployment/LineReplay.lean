import Zkc.Tests.Core.Deployment.LineQuestion
import Zkc.Core.Scheme.LinesReplay

/-!
The verifier that deploys against the asked verifier under the service that replays, at two
records of the fixtures.

`Lines.Derived.verifier_derived_within` has no hypothesis beyond that the scheme is derived
(`schnorr_deployed_within`, `blocks_deployed_within`). What is below it is read off the two
runs, by `Process.pathBy` on one choice of replies:

- At the Schnorr record, on the honest proof of the fixtures' run where the coins are derived
  (the commitment `9`, the response `8`): the deployed verifier returns
  (`schnorr_deployed_accepts`), and the asked verifier under the service takes the same steps
  to the same end (`schnorr_deployed_is_served`). The suite's replay of the session's bytes
  and of the transcript of the statement `13`, the commitment `9` and the coin's one draw
  gives the byte `211`, which the decoder reads as the scalar `2`, the challenge of that
  proof (`schnorr_replay_is_the_challenge`).
- At the record of two blocks (the commitments `12` and `18`, the responses `2` and `5`): the
  same, with two draws (`blocks_deployed_accepts`, `blocks_deployed_is_served`).

`Lines.Derived.deployed_draws` at the Schnorr record's returning path
(`schnorr_deployed_draws`); and the asked path that it says there is, evaluated: answered with
the byte `211` at its one request, the asked verifier returns, and without that request its
steps are the deployed run's (`schnorr_asked_path_of_the_deployed`).

No instance has a coin with more than one draw (the native rows `ideal_replay_*` over the
native suite's fixtures have two and three), none has a statement of two inputs, and none has
a path on which the deployed verifier stops first: the fixtures' suite is total. The
evaluated paths do not show the units of a draw, only what the verifier does with the scalar
that the decoder reads from them: answered with another byte that reads as the same scalar,
the asked verifier takes the same path. The byte is pinned by
`schnorr_replay_is_the_challenge` alone. No instance feeds the service a request of another
key or with other session bytes. At the Schnorr record the asked path has one request at a
draw's occurrence, so the clause of `schnorr_deployed_draws` that no two carry the same
operands says nothing there; the record of two blocks has two (`blocks_questions_apart`).
-/

namespace Zkc.Core.Tests.Deployment

open Zkc.Core

set_option maxRecDepth 100000

/-- Whether a path ends with a result. -/
def endReturns {S : Sig} {H A : Type} : PathEnd S H A → Bool
  | .returned _ => true
  | .stopped _ => false
  | .asks _ => false

/-! ## The Schnorr record -/

/-- The verifier of the Schnorr record under its own lines, where the coins are derived: what
deploys. -/
noncomputable def schnorrDeployed :=
  underRoles
    (schnorrLines.verifierLines deployModel .derived
      (hideAll deployModel schnorrLines.verifier schnorrValues))
    (roleMeaning deployModel schnorrLines.admitted.program schnorrLines.callee
      schnorrLines.verifier [] (hideAll deployModel schnorrLines.verifier schnorrValues))

/-- The verifier of the asked world, under the service that replays. -/
noncomputable def schnorrServed :=
  ((schnorrDerived.served deployModel schnorrLines idealServiceKey Lines.tells).run
    schnorrVerifier ()).map (·.1)

/-- **The deployed verifier of the Schnorr record is within the asked one under the
service.** -/
theorem schnorr_deployed_within :
    Process.Within (fun _ _ => True) (schnorrDerived.StopsFirst deployModel schnorrLines)
      (fun a b => a = b) schnorrDeployed schnorrServed :=
  Lines.Derived.verifier_derived_within schnorr_some idealServiceKey _

/-- The replies of the fixtures' honest proof where the coins are derived: the commitment
`9`, the response `8`. No coin and no request is answered: the deployed verifier asks none,
and the service answers the asked verifier's. -/
def deployedReplies : (op : ROp deployModel) → Option ((RSig deployModel).Reply op)
  | .get _ _ _ τ =>
      match τ with
      | .nominal .point => some (9 : Nat)
      | .nominal .scalar => some (8 : Nat)
      | _ => none
  | .own .. => none
  | .give .. => some ()
  | .hear .. => none
  | .begin _ => some 0
  | .settle _ => some ()

/-- **On the honest proof the deployed verifier returns.** -/
theorem schnorr_deployed_accepts :
    endReturns (Process.pathBy deployedReplies schnorrDeployed 16).2 = true := by
  kernel_rfl

/-- **And the asked verifier under the service takes the same steps to the same end**: the
two runs, each evaluated. -/
theorem schnorr_deployed_is_served :
    Process.pathBy deployedReplies schnorrDeployed 16 =
      Process.pathBy deployedReplies schnorrServed 16 := by
  kernel_rfl

/-- The suite's unit at the record is a byte. -/
theorem schnorr_unit : schnorrDerived.unitTy = .fin 256 := by kernel_rfl

/-- **The replay of the transcript of the statement `13`, the commitment `9` and the coin's
one draw gives the byte `211`**, which the fixtures' decoder reads as the scalar `2`
(`211 mod 11`): the challenge of the honest proof `[9, 8]`, since `2^8 = 9 · 13^2`. -/
theorem schnorr_replay_is_the_challenge :
    (schnorrDerived.replayed deployModel schnorrLines
      (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
      schnorrTranscript).toOption.map
        (fun out => (cast (by rw [schnorr_unit]) out.2 : List (deployModel.Val (.fin 256)))) =
      some [(211 : Nat)] := by
  kernel_rfl

/-- The replies of that proof with the service's answer: the commitment `9`, the byte `211`
at a request, the response `8`. -/
def servedReplies : (op : ROp deployModel) → Option ((RSig deployModel).Reply op)
  | .get _ _ _ τ =>
      match τ with
      | .nominal .point => some (9 : Nat)
      | .nominal .scalar => some (8 : Nat)
      | _ => none
  | .own (.request _) _ _ _ _ τ =>
      match τ with
      | .seq (.fin 256) (some 1) => some [211]
      | _ => none
  | .own (.coin _) _ _ _ _ _ => none
  | .give .. => some ()
  | .hear .. => none
  | .begin _ => some 0
  | .settle _ => some ()

/-- **A path of the asked verifier whose one request is answered with the replay's byte**: it
returns, it has one request at a draw's occurrence, and without that request its steps are
the deployed run's. The path that `schnorr_deployed_draws` says there is, evaluated. -/
theorem schnorr_asked_path_of_the_deployed :
    endReturns (Process.pathBy servedReplies schnorrVerifier 16).2 = true ∧
      ((Process.pathBy servedReplies schnorrVerifier 16).1.filter
        (Lines.drawRequest deployModel Lines.tells)).length = 1 ∧
      (Process.pathBy servedReplies schnorrVerifier 16).1.filter
          (fun step => !Lines.drawRequest deployModel Lines.tells step) =
        (Process.pathBy deployedReplies schnorrDeployed 16).1 := by
  refine ⟨?_, ?_, ?_⟩ <;> kernel_rfl

/-- **The draws of that run**: `Lines.Derived.deployed_draws` at the returning path. There is a
returning path of the asked verifier whose steps without its requests at a draw's occurrence
are the deployed run's, no two of those requests carry the same operands, and at each such
request the reply is the replay's last units of the session's bytes and the transcript of the
statement and of what the verifier had seen, with the draw. -/
theorem schnorr_deployed_draws :
    ∃ out upper, Process.Path schnorrVerifier upper (.returned out) ∧
      (Process.pathBy deployedReplies schnorrDeployed 16).1 =
        upper.filter (fun step => !Lines.drawRequest deployModel Lines.tells step) ∧
      ((upper.filter (Lines.drawRequest deployModel Lines.tells)).map
        (Lines.requestOperands deployModel)).Nodup ∧
      ∀ (pre post : List (Process.Step (RSig deployModel))) (asked : Key)
        (hearers : List Role) (at' : Occurrence) (operands : List deployVocab.Ty)
        (payload : HList deployModel.Val operands) (τ' : deployVocab.Ty)
        (reply : deployModel.Val τ') (at_ : Occurrence) (n : Nat),
        upper = pre ++ ⟨.own (.request asked) hearers at' operands payload τ', reply⟩ :: post →
        Lines.drawOf Lines.tells at' = some (at_, n) →
        ∃ (transcript : deployModel.Val (transcriptTy schnorrDerived.unitTy))
          (s : deployModel.Val schnorrDerived.stateTy)
          (units : List (deployModel.Val schnorrDerived.unitTy)),
          schnorrDerived.transcriptOf deployModel schnorrLines schnorrStatement
            (Lines.Seen.afterDraw deployModel (Lines.seenAlong deployModel schnorrLines pre) at_
              n (Lines.countOf τ')).1 = some transcript ∧
          schnorrDerived.replayed deployModel schnorrLines
            (labelValue deployModel schnorrDerived.session schnorrDerived.sessionBytes)
            transcript = .ok (s, units) ∧
          (⟨τ', reply⟩ : (τ : deployVocab.Ty) × deployModel.Val τ) =
            ⟨.seq schnorrDerived.unitTy (some (Lines.countOf τ')), units⟩ := by
  have path := Process.pathBy_path deployedReplies schnorrDeployed 16
  have accepts := schnorr_deployed_accepts
  cases ended : (Process.pathBy deployedReplies schnorrDeployed 16).2 with
  | returned out =>
      rw [ended] at path
      exact ⟨out, Lines.Derived.deployed_draws schnorr_some idealServiceKey path⟩
  | stopped why => rw [ended] at accepts; cases accepts
  | asks op => rw [ended] at accepts; cases accepts

/-! ## Two blocks: two draws -/

/-- The verifier of the two blocks under its own lines, where the coins are derived. -/
noncomputable def blocksDeployed :=
  underRoles
    (blocksLines.verifierLines deployModel .derived
      (hideAll deployModel blocksLines.verifier blocksValues))
    (roleMeaning deployModel blocksLines.admitted.program blocksLines.callee
      blocksLines.verifier [] (hideAll deployModel blocksLines.verifier blocksValues))

/-- The verifier of the asked world, under the service that replays. -/
noncomputable def blocksServed :=
  ((blocksDerived.served deployModel blocksLines idealServiceKey Lines.tells).run
    blocksVerifier ()).map (·.1)

/-- **The deployed verifier of the two blocks is within the asked one under the service.** -/
theorem blocks_deployed_within :
    Process.Within (fun _ _ => True) (blocksDerived.StopsFirst deployModel blocksLines)
      (fun a b => a = b) blocksDeployed blocksServed :=
  Lines.Derived.verifier_derived_within blocks_some idealServiceKey _

/-- **On the honest proof of the fixtures' run the deployed verifier of the two blocks
returns**: the replies of `blocksReplies` to its messages (it asks no request). -/
theorem blocks_deployed_accepts :
    endReturns (Process.pathBy blocksReplies blocksDeployed 32).2 = true := by
  kernel_rfl

/-- **And the asked verifier under the service takes the same steps to the same end**, with
its two draws answered by the replay. -/
theorem blocks_deployed_is_served :
    Process.pathBy blocksReplies blocksDeployed 32 =
      Process.pathBy blocksReplies blocksServed 32 := by
  kernel_rfl

end Zkc.Core.Tests.Deployment
