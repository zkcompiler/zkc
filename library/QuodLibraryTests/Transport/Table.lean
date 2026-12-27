module

public import QuodLibrary.Transport.Line
public import QuodLibraryTests.Transport.Spec
public import Demonstrandum.Bridge.World.Coins
public import VCVio.OracleComp.Constructions.SampleableType.Measure
import Quod.Datum.Check.Code

/-! The table of the line in the tests of schemes deployed over it, shared by the scheme of
programs written by hand and those generated: the library of the transport unit alone, one slot
of one byte (`wide`, of the test of the meanings), with the uniform sampler of every coin type
and the hash as its one random function; the deployment over the line at that slot (`overLine`); the
relation of a Boolean claim with a witness of the unit type, which holds of the claim `true`; and
the fact about bytes that the goal over the line asks: a Boolean claim written injectively. -/

namespace QuodLibraryTests.Transport.Table

open Demonstrandum Quod.Datum QuodLibrary.Transport OracleSpec OracleComp

@[expose] public section

/-! ## The library and the table of the line -/

abbrev L := QuodLibraryTests.Transport.Spec.wide.interpretation

/-- The coin types of the vocabulary. -/
abbrev Coins := CoinTypeOf (vocabulary 1 1)

/-- The vocabulary declares no primitive type, so no primitive coin type. -/
theorem plain (key : Key) : (vocabulary 1 1).coinType key = false := by
  simp [Vocabulary.coinType, Vocabulary.type?, vocabulary]

def sampling : Sampling L := ⟨fun key declared => absurd declared (by simp [plain])⟩

/-- The coins are drawn by the uniform sampler of every coin type. -/
instance coins (type : Coins) : SampleableType (CoinOf L type) := sampling.uniform type

/-- The class of the queries of the hash. -/
def queries : Key := key% "line.queries"

/-- The table of the line: the hash, one slot of one byte, is the one random function. -/
def table : OracleTable (vocabulary 1 1) ByteArray (Seed 1 1) :=
  lineTable QuodLibraryTests.Transport.Spec.wide sampling (key% "line") queries
    QuodLibraryTests.Transport.Spec.found

theorem installed : table.assembly.valid = true := by decide +kernel

/-- What the installation of the unit in the table gives. -/
theorem lineInstalled : LineTable table :=
  lineTable_installs table QuodLibraryTests.Transport.Spec.found rfl installed
    (List.mem_singleton_self _)

/-- The control of the installation: the table with its port named for an owner that is not the
unit is not valid, so it gives nothing. -/
def elsewhere : OracleTable (vocabulary 1 1) ByteArray (Seed 1 1) :=
  ⟨QuodLibraryTests.Transport.Spec.wide, sampling, key% "line", queries,
    [{ port 1 1 with owner := ⟨key% "elsewhere", 1⟩ }],
    linePort QuodLibraryTests.Transport.Spec.wide.interpretation
      QuodLibraryTests.Transport.Spec.found⟩

example : elsewhere.assembly.valid = false := by decide +kernel

/-! ## The relation and the bytes -/

/-- The relation: the claim, of a witness of the unit type. -/
def relation : Def where
  vocabulary := ⟨[], [], [], []⟩
  families := []
  interfaces := []
  slots := []
  packages := []
  signature := ⟨0, [.bool, .tuple []], .bool, ⟨[], []⟩⟩
  body := .mk [] 1

def relationR : Resolved := .mk relation 0 [] [] [] []

example : relation.check = .ok () := by decide +kernel

/-- The relation's meaning is the claim. -/
theorem relation_meaning (stated : El L.carrier .bool) (witness : Val L.carrier) :
    meaning L relationR [] [.bool stated, witness] = pure (.bool stated) := rfl

/-- The claim holds exactly where the relation holds of it and the unit. -/
theorem related (stated : El L.carrier .bool) :
    stated = true ↔ ∃ witnessed : El L.carrier (.tuple []),
      relates L relationR [] [encode L.carrier .bool stated,
        encode L.carrier (.tuple []) witnessed] := by
  refine ⟨fun held => ⟨(), ?_⟩, fun ⟨_, held⟩ => ?_⟩
  · show meaning L relationR [] [.bool stated, _] = pure (.bool true)
    rw [relation_meaning, held]
  · have same : meaning L relationR [] [.bool stated, _] = pure (.bool true) := held
    rw [relation_meaning, OracleComp.pure_inj] at same
    exact Val.bool.inj same

/-- The purpose of the scheme, the root of its line. -/
def purpose : List UInt8 := [1]

/-- The deployment over the line at the purpose, in the first format, at a width and a capacity of
the seed. No primitive type has a number of values, as in the library of the table. -/
abbrev overLineAt (width capacity : Nat) : Deployment :=
  lineDeployment purpose 0 width capacity fun _ => none

/-- The deployment over the line of the table: one slot of one byte. -/
abbrev overLine : Deployment := overLineAt 1 1

/-- The coin type of a Boolean. -/
def boolCoin : Coins := ⟨.bool, rfl⟩

/-- A universal value that reads as a Boolean is that Boolean. -/
theorem decode_bool {value : Val L.carrier} {bit : Bool}
    (read : decode L.carrier .bool value = some bit) : value = .bool bit := by
  cases value
  all_goals first | exact congrArg Val.bool (Option.some.inj read) | cases read

/-- A Boolean claim is written injectively: one byte, zero or one. -/
theorem written : Function.Injective (writeValue L.formats 0 .bool) := by
  intro first second same
  cases first <;> cases second <;> first | rfl | simp [writeValue] at same

end

end QuodLibraryTests.Transport.Table
