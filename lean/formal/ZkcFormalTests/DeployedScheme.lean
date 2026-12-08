import ZkcFormal.Written.StandardModel
import Zkc.Frontend.Scheme.Deploy
import Zkc.Frontend.Written.Root
import Zkc.Frontend.Driver.Files
import Zkc.Core.Scheme.Lines
import Zkc.Core.Run.Execute

/-!
# A deployed scheme of the source, run

Sumcheck's scheme of the examples, at two rounds, from its source to a run: the frontend
deploys it (`Scheme.report`: the declaration over the library's suite in source and its
canonical layout, resolved by the core), and the prover and the verifier run under its lines
(`Lines.proves`, `Lines.verifies`, `runProcess`). The prover's proof is accepted; the proof at
another claim, with a unit changed, with a unit appended and cut short is rejected.

The model is the formal library's standard model at the field of eleven elements, with four
rows that the standard interpretation does not have yet and that a suite in source and the
canonical layout apply: `field.to_nat`, `field.to_bytes` (the bytes of what `field.to_nat`
gives), `field.from_nat` and the hash, here a function of the run's own. The record of that model is `StandardModel.model`'s with those rows; it goes when
the interpretation has them.

A scheme whose package links a row of a project (the group leaf of `canonical` is one) is not
run here: no model interprets it.
-/

open Zkc.Core Zkc.Frontend
open ZkcFormal.Written ZkcFormal.Written.StandardModel

namespace ZkcFormalTests.DeployedScheme

/-! ## The model -/

def finInv (x : Fin 11) : Fin 11 := ((List.finRange 11).find? (fun y => x * y = 1)).getD 0

def data : Data (Fin 11) (Fin 11) where
  zero := 0
  sub := (· - ·)
  mul := (· * ·)
  inv := finInv
  add := (· + ·)
  scale := fun p k => p * k
  scalarAdd := (· + ·)
  zeroPoint := 0
  unit := ⟨1, by decide⟩
  literal n := Fin.ofNat 11 n
  literalZero := rfl
  invNonzero := by decide

/-- A hash for the run: 32 numbers below 256 that depend on every input number. It is no hash
of any standard; a run under it shows that the roles agree, not what a deployed prover writes. -/
def toyHash (input : List Nat) : List Nat :=
  let seed := input.foldl (fun acc b => (acc * 131 + b + 7) % 1000003) 17
  (List.range 32).map fun i => (seed * (i + 3) + i * 97 + seed / (i + 1)) % 256

theorem toyHash_valid (input : List Nat) :
    (∀ v, v ∈ toyHash input → v < 256) ∧ (toyHash input).length = 32 := by
  refine ⟨fun v h => ?_, by simp [toyHash]⟩
  simp only [toyHash, List.mem_map, List.mem_range] at h
  obtain ⟨i, _, rfl⟩ := h
  exact Nat.mod_lt _ (by decide)

def frOrder : Nat := Zkc.Vocabulary.Field.bls12381Fr.order

def armWithRows (k : Standard.RowKey) : Option (Row data k) :=
  match k with
  | .inl (.field .toNat .bls12381Fr .all) => some (by
      intro sig known args permitted
      cases known; cases args; rename_i x tail; cases tail
      change Fin 11 at x
      exact ⟨.cons x.val .nil, fun _ => ⟨Nat.lt_of_lt_of_le x.isLt (by decide), trivial⟩⟩)
  | .inl (.field .toBytes .bls12381Fr .all) => some (by
      intro sig known args permitted
      cases known; cases args; rename_i x tail; cases tail
      change Fin 11 at x
      -- the bytes of the representative, least significant first: `toNat` in base 256
      refine ⟨.cons ((List.range 32).map fun i => x.val / 256 ^ i % 256) .nil, fun _ => ?_⟩
      refine ⟨⟨fun v h => ?_, fun n eq => ?_⟩, trivial⟩
      · simp only [List.mem_map, List.mem_range] at h
        obtain ⟨i, _, rfl⟩ := h
        exact Nat.mod_lt _ (by decide)
      · cases eq
        simp only [List.length_map, List.length_range]
        decide)
  | .inl (.field .fromNat .bls12381Fr .all) => some (by
      intro sig known args permitted
      cases known; cases args; rename_i n tail; cases tail
      change Nat at n
      exact ⟨.cons (Fin.ofNat 11 n : Fin 11) .nil, fun _ => ⟨trivial, trivial⟩⟩)
  | .inl (.hash .keccak256) => some (by
      intro sig known args permitted
      cases known; cases args; rename_i bytes tail; cases tail
      change List Nat at bytes
      refine ⟨.cons (toyHash bytes) .nil, fun _ => ⟨⟨fun v h => (toyHash_valid bytes).1 v h,
        fun n eq => ?_⟩, trivial⟩⟩
      cases eq
      exact (toyHash_valid bytes).2)
  | other => arm data other

def rowWithRows (k : Standard.RowKey) : Row data k := (armWithRows k).getD (row data k)

def model : Model Standard := {
  carriers data with
  apply := fun k s h args ↦ if granted : domain data k s h args then
    some (rowWithRows k s h args granted).values else none
  inDomain := domain data
  defined := by intros; split <;> simp_all
  total := by
    intro k s h args pureRow
    unfold domain; split
    · subst k; cases h; cases pureRow
    · rfl
  decides := by
    intro k s h d hk args
    obtain ⟨f,rfl,rfl⟩ := StandardDefaults.restricted h hk
    cases f <;> cases h <;> cases args with | cons x tail => cases tail; rfl
  keeps := by
    intro k s h args values valid ran
    split at ran
    · rename_i granted
      cases ran; exact (rowWithRows k s h args granted).keeps valid
    · contradiction
  literals := by intro k n accepted; exact ⟨_, ite_eq_left accepted, trivial⟩
  support := fun _ s _ _ v ↦ s.out.Valid (carriers data) v
  supported := by intros; assumption }


/-! ## The run -/

/-- Sumcheck's inputs: the table of a multilinear polynomial in two variables and the claimed
sum, which both roles hold. -/
def inputs (values : List (Fin 11)) (claim : Fin 11) :
    (ins : List (LTy Standard)) → Option (HList (LVal model) ins)
  | [⟨.seq (.nominal (.inl (.field .bls12381Fr))) (some 4), _⟩,
      ⟨.nominal (.inl (.field .bls12381Fr)), _⟩] => some (.cons values (.cons claim .nil))
  | _ => none

/-- No coin is the world's: the scheme derives its challenges, and Sumcheck samples nothing. -/
def noCoins : Source model := fun _ _ => none

/-- The proof that the prover under the lines gives, as numbers, where the layout's unit is a
byte. -/
def prove (L : Lines Standard) (ins : HList (LVal model) L.entry.ins) : Except String (List Nat) :=
  match (runProcess model noCoins L.prover
      (L.proves model .derived (hideAll model L.prover ins)) 1000000).1 with
  | .ended (.returned out) =>
    if byte : L.unitTy = .fin 256 then .ok (cast (by rw [byte]) out.2)
    else .error "the layout's unit is no byte"
  | .ended (.stopped why) => .error s!"the prover stopped: {reprStr why}"
  | _ => .error "the prover did not end"

/-- How the verifier under the lines ends on a proof: it accepts by returning, or stops. -/
def verify (L : Lines Standard) (ins : HList (LVal model) L.entry.ins) (proof : List Nat) :
    Except String (Option Stop) :=
  if byte : L.unitTy = .fin 256 then
    match (runProcess model noCoins L.verifier
        (L.verifies model .derived (hideAll model L.verifier ins) (cast (by rw [byte]) proof))
        1000000).1 with
    | .ended (.returned _) => .ok none
    | .ended (.stopped why) => .ok (some why)
    | _ => .error "the verifier did not end"
  else .error "the layout's unit is no byte"

/-- The lines of a deployed scheme whose package links no row of a project. -/
def standardLines : SchemeOutcome → Option (Lines Standard)
  | .deployed ⟨⟨⟨[], _⟩, _, _⟩, _, _⟩ _ lines _ => some lines
  | _ => none

/-- Whether the verifier rejects: it stops with the reason `reject`. -/
def rejects : Except String (Option Stop) → Bool
  | .ok (some (.declared .reject _)) => true
  | _ => false

/-- **Run Sumcheck's scheme of the examples at two rounds**, from the repository's root. -/
def run (root : System.FilePath) : IO Unit := do
  let path := root / "examples" / "sumcheck_example.zkc"
  let text ← IO.FS.readFile path
  unless (text.splitOn "Sumcheck<10>").length == 2 do
    throw (IO.userError "the example's scheme is no longer `Sumcheck<10>`")
  let entry : SourceInput :=
    ⟨path.toString, Syntax.parseString path.toString (text.replace "Sumcheck<10>" "Sumcheck<2>")⟩
  let assembly ← Driver.assembleFiles entry
    [root / "examples", root / "libraries", root / "examples/support"]
  let state ← IO.ofExcept (Written.sourceState assembly)
  let some scheme := state.results.schemes.find? (·.name == "Proof")
    | throw (IO.userError "the example has no scheme `Proof`")
  let checked ← IO.ofExcept
    (Written.checkSelectionReads state (state.schemeReads.getD scheme.declaration #[]))
  let (report, _) ← IO.ofExcept (Written.evaluate checked scheme.span (Scheme.report scheme))
  let some L := standardLines report.outcome
    | throw (IO.userError s!"the scheme is not deployed over the standard vocabulary alone: {report.outcome.describe}")
  let values : List (Fin 11) := [3, 1, 4, 1]
  let sum : Fin 11 := 3 + 1 + 4 + 1
  let some ins := inputs values sum L.entry.ins
    | throw (IO.userError "the scheme's inputs are not a table of four and a claim")
  let some other := inputs values (sum + 1) L.entry.ins
    | throw (IO.userError "the scheme's inputs are not a table of four and a claim")
  let proof ← IO.ofExcept (prove L ins)
  -- two messages of two field elements, each in the bytes of the scalar field
  unless proof.length == 128 do
    throw (IO.userError s!"the proof has {proof.length} units, expected 128")
  let expect (what : String) (holds : Bool) : IO Unit :=
    unless holds do throw (IO.userError what)
  expect s!"the verifier does not accept the prover's proof: {reprStr (verify L ins proof)}"
    (verify L ins proof matches .ok none)
  expect "the verifier does not reject the proof at another claim" (rejects (verify L other proof))
  expect "the verifier does not reject the proof with its first unit changed"
    (rejects (verify L ins (((proof.headD 0 + 1) % 11) :: proof.tail)))
  expect "the verifier does not reject the proof with a unit appended"
    (rejects (verify L ins (proof ++ [0])))
  expect "the verifier does not reject the proof cut short"
    (rejects (verify L ins (proof.take 127)))
  IO.println s!"Sumcheck at two rounds, deployed from its source: a proof of {proof.length} units accepted; four changed proofs rejected."

end ZkcFormalTests.DeployedScheme
