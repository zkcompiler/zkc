module

public import Quod.Description.Check
public import QuodTests.Datum.Instance

/-!
The check of a description. The descriptions of the tests are checked. Then, over the
three-move protocol, a description that each rule refuses: the rules of a statement refuse it
through the program that keeps the step, and the rules of a step on its own. Then the
descriptions that are well formed and are no public-coin interaction, with the ones that the
records of the public verifier alone do not tell apart.
-/

namespace QuodTests.Description.Check

open Quod.Datum QuodTests.Datum QuodTests.Description.Thread

example : [schnorr, rounds, outer, watched, alone, delivery false, delivery true,
    gathering false, gathering true, Instance.test].all (passed ·.check) = true := by
  decide +kernel

/-- The steps of the three-move protocol. After them the values in scope are, from the
nearest: the empty tuple of every role (0), the response (1), the coin (4), the commitment
(5), the prover's witness (10) and the claim (11). -/
def steps : List Step := match schnorr.body with | .mk steps _ => steps

/-- The three-move protocol with more steps after its own; the block then yields the value at
`yielded` for the output claim and for each role. -/
def adding (extra : List Step) (yielded : Nat := 1) : Description :=
  { schnorr with body := .mk (steps ++ extra) [yielded, yielded, yielded] }

/-- The three-move protocol with other records of its roles. -/
def recorded (prover verifier : Role) : Description :=
  { schnorr with signature := { schnorr.signature with roles := [prover, verifier] } }

def prover : Role := ⟨false, field, unit, [Core.sample.key], [Core.send.key], []⟩
def verifier : Role := ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩

example : (adding [.own 1 (.compute unit (.tuple []))]).check = .ok () := by decide +kernel

/-! ## The programs and the decision exist -/

-- The verifier computes from the prover's witness: it has no program.
example : (adding [.own 1 (.compute (.tuple [field]) (.tuple [10]))]).check =
    .error (.role "a value that the role does not hold") := by decide +kernel
-- A check is told the prover's witness: there is no decision.
example : ({ schnorr with body := .mk (steps.set 8 (.tell 0 [] [10, 4, 3, 9])) [0, 0, 0] } :
    Description).check = .error (.role "a value that the role does not hold") := by
  decide +kernel

/-! ## The rules of a statement, through a program -/

-- A binder of another type than its statement gives.
example : ({ schnorr with body := .mk (steps.set 1
      (.own 0 (.compute field (.function key% "group.generator" noStatics [])))) [0, 0, 0] } :
    Description).check = .error (.type "result") := by decide +kernel
-- The transcript is declared of another type than the steps give.
example : ({ schnorr with signature := { schnorr.signature with
    transcript := .tuple [group, field] } } : Description).check = .error (.type "result") := by
  decide +kernel
-- A role performs, and says, what its record does not list.
example : (recorded { prover with own := ⟨[], []⟩ } verifier).check =
    .error (.role "operation") := by decide +kernel
example : (recorded { prover with says := [] } verifier).check =
    .error (.role "operation") := by decide +kernel
-- A call at another claim than the called description's.
example : ({ watched with
    body := .mk [.call 0 [] [0, 1] 2 [2, 1] unit [unit, unit] transcript] [2, 1, 0, 3] } :
    Description).check = .error (.type "arguments") := by decide +kernel

/-! ## The rules of a step on its own -/

-- One role performs an operation of an interaction as a statement of its own.
example : (adding [.perform 0 unit Core.send.key ⟨[], [group]⟩ [5]]).check =
    .error (.role "step") := by decide +kernel
-- Every role computes a call of a slot. One that leaves nothing unbound is one value for
-- all; one that draws a coin is not.
example : (adding [.shared (.call .bool 0 [] [11, 5, 4, 1])]).check = .ok () := by
  decide +kernel
example : ({ adding [.shared (.call field 1 [] [])] with
    slots := [check.signature, ⟨0, [], field, [Core.coin.key]⟩] } : Description).check =
      .error (.role "step") := by decide +kernel
-- A private send to a role that the sender's record does not list.
example : ({ delivery false with signature := { (delivery false).signature with
    roles := [⟨false, unit, unit, ⟨[], []⟩, [], [2]⟩, ⟨false, unit, .bool, ⟨[], []⟩, [], []⟩,
      ⟨false, unit, .bool, ⟨[], []⟩, [], []⟩] } } : Description).check =
        .error (.role "step") := by decide +kernel
/-! ## Well formed, and public-coin or not

The check says that a description is well formed; `Description.publicCoin` says whether it
is a public-coin interaction. Each description below is checked, and the predicate is stated
of it. -/

/-- Whether a description is checked, and whether it is public-coin. -/
def classed (description : Description) : Except CheckError Unit × Bool :=
  (description.check, description.publicCoin)

-- The descriptions of the tests with a public verifier that hears and draws are public-coin;
-- the ones with no public verifier are not.
example : [schnorr, rounds, outer, watched, Instance.test].all (·.publicCoin) = true := by
  decide +kernel
example : [alone, delivery false, delivery true, gathering false, gathering true].any
    (·.publicCoin) = false := by decide +kernel

-- The public verifier samples in private, as a step of its own.
example : classed ({ adding [.perform 1 field Core.sample.key ⟨[], [field]⟩ []] with
    signature := { schnorr.signature with
      roles := [prover, { verifier with own := ⟨[Core.sample.key], []⟩ }] } }) =
    (.ok (), false) := by decide +kernel
-- The public verifier asks an oracle message as a step of its own, before the decision: the
-- prover sends a codeword of length two, the verifier draws an index and asks there.
example : classed {
    vocabulary := Instance.withCodeword, families := [], interfaces := [], slots := [],
    packages := [], protocols := []
    signature := {
      naturals := 0
      roles := [⟨false, unit, unit, ⟨[], []⟩, [.ofKind key% "codeword" .send], []⟩,
        ⟨true, unit, unit, ⟨[Instance.queryCodeword], []⟩, [Core.coin.key], []⟩]
      claim := unit
      output := unit
      transcript := .tuple [Instance.codewordAt (.literal 2), .bounded (.literal 2)]
      decisionInterface := ⟨[], []⟩ }
    body := .mk [
      .own 0 (.compute field (.function key% "field.zero" noStatics [])),
      .own 0 (.compute (.sequence field (.literal 2)) (.sequence [0, 0])),
      .sendOracle 0 key% "codeword" ⟨[.literal 2], [field]⟩ 0,
      .coin 1 (.bounded (.literal 2)),
      .perform 1 field Instance.queryCodeword ⟨[.literal 2], [field]⟩ [1, 0],
      .shared (.compute unit (.tuple []))] [0, 0, 0] } = (.ok (), false) := by decide +kernel

/-- The three-move protocol where the coin is drawn by the prover and said in public: the
public verifier gets it and draws nothing. -/
def proverCoin : Description :=
  { schnorr with
    signature := { schnorr.signature with
      roles := [{ prover with says := [Core.send.key, Core.coin.key] },
        { verifier with says := [] }] }
    body := .mk (steps.set 4 (.coin 0 field)) [0, 0, 0] }

/-- The three-move protocol where the prover also sends its response to the public verifier
in private. -/
def privateResponse : Description :=
  { schnorr with
    signature := { schnorr.signature with roles := [{ prover with tells := [1] }, verifier] }
    body := .mk (steps ++ [.sendTo 0 1 field 1]) [1, 1, 1] }

-- Neither record of the verifier differs from a public-coin verifier's in what the role
-- itself does: what makes the program another is what the role outside does. The predicate
-- reads the program's interface, which is computed from the records of all the roles.
example : classed proverCoin = (.ok (), false) := by decide +kernel
example : classed privateResponse = (.ok (), false) := by decide +kernel
example : (proverCoin.signature.interface (RoleSet.of proverCoin.signature [1])).keys =
    [Core.receive.key, Core.getCoin.key] := by decide +kernel
example : (privateResponse.signature.interface (RoleSet.of privateResponse.signature [1])).keys =
    [Core.coin.key, Core.receive.key, Core.receiveFrom.key] := by decide +kernel

/-- A dealer gives the prover a bit in private, as a setup that gives a key does; the prover
says it, and the public verifier draws a coin. With `toVerifier` the dealer gives the bit to
the verifier too. -/
def dealt (toVerifier : Bool) : Description where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [⟨false, unit, unit, ⟨[], []⟩, [], if toVerifier then [1, 2] else [1]⟩,
      ⟨false, unit, unit, ⟨[], []⟩, [Core.send.key], []⟩,
      ⟨true, unit, unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := unit
    output := unit
    transcript := .tuple [.bool, .bool]
    decisionInterface := ⟨[], []⟩ }
  body := .mk ([
    .own 0 (.compute .bool (.boolean true)),
    .sendTo 0 1 .bool 0,
    .send 1 .bool 0,
    .coin 2 .bool] ++ (if toVerifier then [.sendTo 0 2 .bool 3] else []) ++
    [.shared (.compute unit (.tuple []))]) [0, 0, 0, 0]

-- The public verifier hears nothing of a private send between two other roles: the
-- description is public-coin. Where the dealer tells the verifier too, it is not.
example : classed (dealt false) = (.ok (), true) := by decide +kernel
example : classed (dealt true) = (.ok (), false) := by decide +kernel

-- A record lists more than the role does: the predicate reads the records, so the
-- description is not public-coin by its record.
example : classed (recorded prover { verifier with says := [Core.coin.key, Core.send.key] }) =
    (.ok (), false) := by decide +kernel
example : classed (recorded prover { verifier with tells := [0] }) = (.ok (), false) := by
  decide +kernel

-- A decision that leaves unbound what is no query of a kind: its told check draws in private,
-- or sends in public; or it is over an interface parameter that is bound to any operation.
example : classed { schnorr with
    slots := [{ check.signature with interface := ⟨[Core.sample.key], []⟩ }]
    signature := { schnorr.signature with decisionInterface := ⟨[Core.sample.key], []⟩ } } =
    (.ok (), false) := by decide +kernel
example : classed { schnorr with
    slots := [{ check.signature with interface := ⟨[Core.send.key], []⟩ }]
    signature := { schnorr.signature with decisionInterface := ⟨[Core.send.key], []⟩ } } =
    (.ok (), false) := by decide +kernel
example : classed { schnorr with
    interfaces := [.any]
    signature := { schnorr.signature with decisionInterface := ⟨[], [0]⟩ } } =
    (.ok (), false) := by decide +kernel

-- The class reaches a called description through the caller's records. A called description
-- whose public verifier samples in private: the caller's verifier plays that role, so its
-- record lists the sample, and the caller is not public-coin.
def sampling : Role := ⟨true, unit, unit, ⟨[Core.sample.key], []⟩, [Core.coin.key], []⟩

def callingSampling : Description :=
  { watched with protocols := [{ schnorr.signature with roles := [prover, sampling] }] }

example : callingSampling.check = .error (.role "interface") := by decide +kernel
example : classed { callingSampling with signature := { watched.signature with
    roles := watched.signature.roles.set 1 sampling } } = (.ok (), false) := by decide +kernel

-- A called description whose decision draws: the caller's decision lists the draw, and the
-- caller is not public-coin.
def callingDrawing : Description :=
  { watched with protocols := [{ schnorr.signature with
      decisionInterface := ⟨[Core.sample.key], []⟩ }] }

example : callingDrawing.check = .error (.role "interface") := by decide +kernel
example : classed { callingDrawing with signature := { watched.signature with
    decisionInterface := ⟨[Core.sample.key], []⟩ } } = (.ok (), false) := by decide +kernel

/-! ## What a description holds is in scope

A program has the address of each role as a natural, after the description's own. A type of
the description that names one is in scope of a program and not of the description. -/

example : (recorded { prover with witness := .bounded (.parameter 0) } verifier).check =
    .error (.scope "signature") := by decide +kernel
example : ({ watched with protocols := [{ schnorr.signature with
    claim := .bounded (.parameter 0) }] } : Description).check =
      .error (.scope "called description") := by decide +kernel
example : ({ schnorr with slots := [{ check.signature with result := .bounded (.parameter 0) }] } :
    Description).check = .error (.scope "slot") := by decide +kernel

/-! ## The vocabulary of a description is one of a unit -/

example : ({ schnorr with vocabulary := ⟨[], [], [Core.send], []⟩ } : Description).check =
    .error (.core key% "send") := by decide +kernel

end QuodTests.Description.Check
