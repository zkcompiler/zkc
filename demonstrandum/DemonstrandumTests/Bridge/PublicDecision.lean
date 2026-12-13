module

import Demonstrandum.Bridge.PublicDecision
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

namespace DemonstrandumTests.Bridge.PublicDecision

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
def judge := program .decide (by decide +kernel)

-- Exercise the compiled store, including the hashed lookups. The proof below
-- also checks the selected programs without evaluating digests in the kernel.
#guard ((small source ask).programsFor vocabulary entry Description.sides).isSome

theorem installed {g : Store} (linked : g.Describes entry root) :
    g.programsFor vocabulary entry Description.sides = some (root, [prover, verifier, judge]) := by
  apply Store.programsFor_iff.mpr
  exact ⟨rfl, linked, by decide +kernel, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, trivial⟩

theorem publicCoin : root.source.publicCoin = true := by decide +kernel

def start : Start := ⟨.bounded 2, [.tuple []], rfl⟩
def label : OracleLabel := ⟨word.key, [2], []⟩
abbrev Payload := Salted (fun _ => Unit) (PayloadOf model)
abbrev Table := Handles OracleLabel Payload
def before : Table := [⟨label, ((), fun _ => false)⟩]
def after : Table := before ++ [⟨label, ((), fun i : Fin 2 => i == 1)⟩]
def path : Path (Heard (Val model.carrier) OracleLabel Payload)
    (CoinTypeOf vocabulary) (CoinOf model) :=
  [.heard (.oracle label ((), fun i : Fin 2 => i == 1))]

def claim : El model.carrier start.claim := (1 : Fin 2)
def own : ElAll model.carrier start.witnesses := ((), ())
def wire (n : Nat) : Val model.carrier := .tuple [.handle word.key [2] [] n]
def rest : List (Val model.carrier) := [.tuple [], .tuple [.tuple []]]
def interaction :=
  interactionOf model start (meaning model verifier) (meaning model judge) [] [0, 1] own

theorem heard : (Hearing.positioned before (interaction.hearing claim)).advance path =
    some (.done (some (.tuple (wire 1 :: rest)), after)) := by kernel_rfl

def check (n : Nat) := meaning model judge [] [encode _ start.claim claim, wire n]

theorem issued : Provenance.Access (Provenance.Issued before.length after) (check 1) ∧
    ReadsFrom (Sent.ofHandles after) (check 1) :=
  selectedDecision_issued (I := model) (start := start) (claim := claim) (own := own)
    (root := root) (verifier := verifier) (judge := judge) (sizes := []) (addrs := [0, 1])
    (before := before) (path := path) (wire := wire 1) (more := rest)
    rfl rfl publicCoin heard

example : Execution.decideAt (Sent.ofHandles after) (check 1) = .ok (.tuple []) := by
  kernel_rfl

example : Execution.decideAt (Sent.ofHandles after) (check 0) = .error .reject := by
  kernel_rfl

-- The two selections can be recovered together, without evaluating the store a second time.
example {g : Store} (linked : g.Describes entry root) :
    ReadsFrom (Sent.ofHandles after) (check 1) := by
  obtain ⟨_, _, _, batch⟩ := Store.programsFor_iff.mp (installed linked)
  have live : root.program? vocabulary (.live root.source.signature.verifiers) = some verifier :=
    (batch.atPosition 1).symm
  have picked : root.program? vocabulary .decide = some judge := (batch.atPosition 2).symm
  exact (selectedDecision_issued (I := model) (start := start) (claim := claim) (own := own)
    (sizes := []) (addrs := [0, 1]) (before := before) (path := path)
    (wire := wire 1) (more := rest) live picked publicCoin heard).2

-- The earlier handle is well typed and readable, but was not issued by this hearing.
example : ReadsAll model (groundAll [] [] [] judge.signature.parameters)
    [encode _ start.claim claim, wire 0] := by unfold ReadsAll; kernel_rfl

example : ¬ Provenance.Access (Provenance.Issued before.length after) (check 0) := by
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
    Execution.run_selected _ _ publicCoin (judge := judge) rfl]
  kernel_rfl

def live (c : El model.carrier start.claim) :=
  meaning model verifier [0, 1] (start.given model c own)

def decide (c : El model.carrier start.claim) (w : Val model.carrier) :=
  meaning model judge [] [encode _ start.claim c, w]

example (output : Option (Val model.carrier)) :
    (interaction.ideal (fun _ => Unit) model.read).accepts claim
      (some (.tuple (wire 1 :: rest)), after) output ↔
      ∃ result, (result, ⟨Sent.ofHandles after, ()⟩) ∈ support
        ((Execution.run (World.none model) (check 1)).run ⟨Sent.ofHandles after, ()⟩) ∧
        decisionResult result = some output :=
  ReadsFrom.accepts_iff (World.none model) () live decide claim (wire 1) output issued.2 after
    ⟨[], List.append_nil _⟩

example (n : Nat) (x : Val model.carrier) :
    (interaction.ideal (fun _ => Unit) model.read).accepts claim
      (some (.tuple (wire n :: rest)), after) (some x) ↔
      (.ok x, ⟨Sent.ofHandles after, ()⟩) ∈ support
        ((Execution.run (World.none model) (check n)).run ⟨Sent.ofHandles after, ()⟩) :=
  Execution.accepts_value_iff (World.none model) live decide claim (wire n) x after ()
    (selectedDecision_keys (v := vocabulary) (judge := judge) publicCoin rfl)
    (Effects.of_checked model false judge (by decide +kernel) _ _)

end DemonstrandumTests.Bridge.PublicDecision
