module

import Demonstrandum.Bridge.Program.PublicDecision
import Demonstrandum.Semantics.Kind
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Unwritten
meta import Quod.Description.Packing
meta import QuodTests.Support.ProtocolStore

/-!
# A generated decision on the second word

A previous hearing supplied a word of the very same type with the
opposite answer. Check both the position and the resulting decision.
-/

namespace DemonstrandumTests.Bridge.Program.PublicDecision

open Demonstrandum Quod.Datum QuodTests.ProtocolStore OracleComp

def word : KindDecl where
  key := key% "word"
  statics := ⟨1, []⟩
  payload := .sequence .bool (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .bool
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.bool]⟩

abbrev vocabulary : Vocabulary := ⟨[], [], [], [word]⟩

def model : Interpretation vocabulary where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

def handle : Ty := .handle word.key [.literal 2] []
def index : Ty := .bounded (.literal 2)
def reads : Interface := ⟨[.ofKind word.key .query], []⟩

def ask : Def where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [handle, index], .bool, reads⟩
  body := .mk [.op .bool (.ofKind word.key .query) ⟨[.literal 2], []⟩ [1, 0]] 0

def source : Description where
  vocabulary := vocabulary
  families := []
  interfaces := []
  slots := [ask.signature]
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [⟨false, .sequence .bool (.literal 2), Core.unit, ⟨[], []⟩,
                [.fixed (.ofKind word.key .send)], []⟩,
              ⟨true, Core.unit, Core.unit, ⟨[], []⟩, [], []⟩]
    claim := index
    output := Core.unit
    transcript := .tuple [handle]
    decisionInterface := reads }
  body := .mk [
    .sendOracle 0 word.key ⟨[.literal 2], []⟩ 1,
    .tell 0 [] [0, 3],
    .shared (.compute Core.unit (.tuple []))] [0, 0, 0]

def root : ResolvedDescription := .mk source 0 [] [] [(.mk ask 0 [] [] [] [], [])] [] []
def program (r : Request) (valid : (root.program? vocabulary r).isSome = true) :=
  (root.program? vocabulary r).get valid

def prover := program (.live [0]) (by decide +kernel)
def verifier := program (.live [1]) (by decide +kernel)
def hearer := (root.hearer? vocabulary).get (by decide +kernel)
def judge := program .decide (by decide +kernel)

-- Exercise the compiled store, including the hashed lookups. The proof below
-- also checks the selected programs without evaluating digests in the kernel.
#guard ((small source ask).programsFor vocabulary entry Description.sides).isSome

theorem installed {g : Store} (linked : g.Describes entry root) :
    g.programsFor vocabulary entry Description.sides = some (root, [prover, verifier, judge]) := by
  apply Store.programsFor_iff.mpr
  exact ⟨rfl, linked, by decide +kernel, ⟨by kernel_rfl, by kernel_rfl⟩, ⟨by kernel_rfl, by kernel_rfl⟩,
    ⟨by kernel_rfl, by kernel_rfl⟩, trivial⟩

theorem publicCoin : root.source.publicCoin = true := by decide +kernel

def start : Start := ⟨.bounded 2, rfl⟩
def label : OracleLabel := ⟨word.key, [2], []⟩
abbrev Payload := Salted (fun _ => Unit) (PayloadOf model)
abbrev Table := Handles OracleLabel Payload
def before : Table := [⟨label, ((), fun _ => false)⟩]
def after : Table := before ++ [⟨label, ((), fun i : Fin 2 => i == 1)⟩]
def path : Path (Heard (Val model.carrier) OracleLabel Payload)
    (CoinTypeOf vocabulary) (CoinOf model) :=
  [.heard (.oracle label ((), fun i : Fin 2 => i == 1))]

def claim : El model.carrier start.claim := (1 : Fin 2)
def wire (n : Nat) : Val model.carrier := .tuple [.handle word.key [2] [] n]
def interaction :=
  interactionOf model start (meaning model hearer) (meaning model judge) []

-- The hearer hears the oracle message, as the handle of its name, and its result is the
-- transcript.
theorem heard : (Hearing.positioned before (interaction.hearing claim)).advance path =
    some (.done (wire 1, after)) := by kernel_rfl

def check (n : Nat) := meaning model judge [] [encode _ start.claim claim, wire n]

theorem issued : Provenance.Access (Provenance.Issued before.length after) (check 1) ∧
    ReadsFrom (Sent.ofHandles after) (check 1) :=
  selectedDecision_issued (I := model) (start := start) (claim := claim)
    (root := root) (verifier := hearer) (judge := judge) (sizes := [])
    (before := before) (path := path) (wire := wire 1)
    (by decide +kernel) (by kernel_rfl) (by kernel_rfl) publicCoin heard

example : Execution.decideAt (Sent.ofHandles after) (check 1) = .ok (.tuple []) := by
  kernel_rfl

example : Execution.decideAt (Sent.ofHandles after) (check 0) = .error .reject := by
  kernel_rfl

-- The decision can be recovered from the store, without evaluating it a second time.
example {g : Store} (linked : g.Describes entry root) :
    ReadsFrom (Sent.ofHandles after) (check 1) := by
  obtain ⟨_, _, _, batch⟩ := Store.programsFor_iff.mp (installed linked)
  have picked : root.program? vocabulary .decide = some judge := (batch.atPosition 2).symm
  exact (selectedDecision_issued (I := model) (start := start) (claim := claim)
    (sizes := []) (before := before) (path := path)
    (wire := wire 1) (by decide +kernel) (by kernel_rfl) picked publicCoin heard).2

-- The earlier handle is well typed and readable, but was not issued by this hearing.
example : ReadsAll model (groundAll [] [] [] judge.signature.parameters)
    [encode _ start.claim claim, wire 0] := by unfold ReadsAll; kernel_rfl

/-- The decision that projection gives, written out, so that a proof unfolds its meaning. -/
def judgeCode : Resolved :=
  .mk { source.toHeader with
      signature := source.signature.decision
      body := .mk [.compute handle (.project 0 0), .call .bool 0 [] [0, 2],
        .branch (.tuple []) .boolean 0
          [ending .reject Core.unit, .mk [.compute (.tuple []) (.tuple [])] 0],
        .compute (.tuple []) (.tuple [])] 0 } 0 [] [] [(.mk ask 0 [] [] [] [], [])] []

theorem judge_eq : judge = judgeCode := by kernel_rfl

example : ¬ Provenance.Access (Provenance.Issued before.length after) (check 0) := by
  rw [check, judge_eq]
  intro allowed
  have holds : ∃ request : OracleQuery model,
      (some ⟨label, 0, (1 : Fin 2), rfl⟩ : Option (OracleQuery model)) = some request ∧
      Provenance.Issued before.length after request.1 request.2.1 := allowed.1
  obtain ⟨r, eq, fresh, _⟩ := holds
  cases eq
  exact Nat.not_succ_le_zero 0 fresh

-- The ideal decision cannot return a value from a fabricated third position.
-- Running the selected code must preserve the earlier state even on that path.
example : (Execution.run (World.none model) (check 2)).run ⟨Sent.ofHandles after, ()⟩ =
    pure (.error .fault, ⟨Sent.ofHandles after, ()⟩) := by
  rw [show check 2 = meaning model judge [] [encode _ start.claim claim, wire 2] from rfl,
    Execution.run_selected _ _ publicCoin (judge := judge) (by kernel_rfl)]
  kernel_rfl

def live (c : El model.carrier start.claim) :=
  meaning model hearer [] (start.given model c)

def decide (c : El model.carrier start.claim) (w : Val model.carrier) :=
  meaning model judge [] [encode _ start.claim c, w]

example (output : Val model.carrier) :
    (interaction.ideal (fun _ => Unit) model.read).accepts claim (wire 1, after) output ↔
      ∃ result, (result, ⟨Sent.ofHandles after, ()⟩) ∈ support
        ((Execution.run (World.none model) (check 1)).run ⟨Sent.ofHandles after, ()⟩) ∧
        decisionResult result = some output :=
  ReadsFrom.accepts_iff (World.none model) () live decide claim (wire 1) output issued.2 after
    ⟨[], List.append_nil _⟩

example (n : Nat) (x : Val model.carrier) :
    (interaction.ideal (fun _ => Unit) model.read).accepts claim (wire n, after) x ↔
      (.ok x, ⟨Sent.ofHandles after, ()⟩) ∈ support
        ((Execution.run (World.none model) (check n)).run ⟨Sent.ofHandles after, ()⟩) :=
  Execution.accepts_value_iff (World.none model) live decide claim (wire n) x after ()
    (selectedDecision_keys (v := vocabulary) (judge := judge) publicCoin (by kernel_rfl))
    (Effects.of_checked model false judge (by decide +kernel) _ _)

end DemonstrandumTests.Bridge.Program.PublicDecision
