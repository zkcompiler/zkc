module

import Demonstrandum.Statement.Assembly.Goal
import Quod.Description.Code
import Quod.Datum.Equality
import Demonstrandum.Bridge.Goal.Route
import Demonstrandum.Theory.Route.Carried
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Fixed

/-!
# One goal at assemblies of the same declarations

One unit declares a primitive type, a bit with one value, and a function that says whether a bit is
good. Two libraries of the unit write the bit as the byte 1 and as the byte 2: each is a format that
reads back what it writes and accepts nothing else. A third writes it as 1, and says that no bit is
good. Their assemblies are valid, and their units declare the same.

The prover writes the claim, a bit, in its format; the verifier reads the proof as a Boolean and
accepts where it reads one and the bit is good. The byte 1 reads as a Boolean and the byte 2 does
not. So the goal of completeness holds at the first assembly and fails at the other two, and what is
said of the declarations alone has no one truth value. A statement of a goal names the assembly.
-/

namespace DemonstrandumTests.Statement.Assembly

open Demonstrandum Quod.Datum OracleSpec OracleComp

/-! ## The unit and its two libraries -/

def bit : Key := key% "bit"
def owner : UnitName := ⟨key% "bits", 1⟩

/-- Whether a bit is good. -/
def good : FunctionDecl := ⟨key% "bit.good", ⟨0, []⟩, [.primitive bit], .bool, false, false⟩

def bits : Vocabulary := ⟨[⟨bit, false⟩], [good], [], []⟩

/-- Every primitive type has the one value. -/
abbrev carrier : Carriers := fun _ => Unit

/-- The bit as the one byte `code`, read back from that byte alone. -/
def numbered (code : UInt8) : Formats carrier where
  write _ _ _ := [code]
  read _ _
    | first :: after => if first = code then some ((), after) else none
    | [] => none

/-- Each numbering reads back what it writes. -/
theorem numbered_readsBack (code : UInt8) (profile : Nat) :
    (numbered code).readsBack profile := by
  intro key value rest
  cases value
  simp [numbered]

/-- Each numbering accepts nothing but what it writes. -/
theorem numbered_canonical (code : UInt8) (profile : Nat) :
    (numbered code).canonical profile := by
  intro key bytes value rest read
  cases value
  cases bytes with
  | nil => simp [numbered] at read
  | cons first after =>
    simp only [numbered] at read
    split at read
    · cases read
      rename_i same
      subst same
      simp [numbered]
    · cases read

/-! ## The programs written by hand -/

/-- Code of the unit with no slot. -/
def unitCode (parameters : List Ty) (result : Ty) (body : Body) : Resolved :=
  .mk { vocabulary := bits, families := [], interfaces := [], slots := [], packages := []
        signature := ⟨0, parameters, result, ⟨[], []⟩⟩, body } 0 [] [] [] []

/-- The written type of the bit. -/
def bitType : Ty := .primitive bit

/-- Every claim is related to the empty witness. -/
def relation := unitCode [bitType, Core.unit] .bool (.mk [.compute .bool (.boolean true)] 0)

/-- The proof is the claim in the format of the profile 0. -/
def prove := unitCode [.bytes, bitType, Core.unit] .bytes (.mk [
  .compute .bytes (.function Core.formatWrite.key ⟨[.literal 0], [bitType]⟩ [1])] 0)

/-- The verifier reads the proof as a Boolean and accepts where the claim is good. -/
def verify := unitCode [.bytes, bitType, .bytes] Core.unit (.mk [
  .compute (.variant [Core.unit, .tuple [.bool, .bytes]])
    (.function Core.formatRead.key ⟨[.literal 0], [.bool]⟩ [0]),
  .branch Core.unit .variant 0 [ending .reject Core.unit, .mk [
    .compute .bool (.function good.key ⟨[], []⟩ [3]),
    .branch Core.unit .boolean 0 [ending .reject Core.unit,
      .mk [.compute Core.unit (.tuple [])] 0]] 0]] 0)

/-! ## The unit and its libraries -/

/-- The unit, with the meaning of `good`. -/
def unitWith (goodness : Bool) : UnitSpec carrier where
  declarations := ⟨owner, bits, bits⟩
  functions := (.total fun _ ((), ()) => goodness, ())

/-- A library of the unit: the bit written as `code`, and `good` as given. -/
def library (code : UInt8) (goodness : Bool) : Library bits where
  checked := rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  units := [unitWith goodness]
  formats := numbered code
  readers := ReadersAligned.empty rfl
  supplied := rfl

/-- An assembly of a library of the unit. -/
def deploy (code : UInt8) (goodness : Bool := true) : Assembly bits :=
  ⟨library code goodness,
    ⟨fun key coin => absurd coin (by
      by_cases same : bit = key <;> simp [Vocabulary.coinType, Vocabulary.type?, bits, same])⟩,
    []⟩

def model (code : UInt8) (goodness : Bool := true) : Model bits := (deploy code goodness).model

/-! ## The scheme -/

def scheme : CheckedScheme := fixedScheme bits bitType relation []
  [⟨Property.completeness, none, [], .ratio (.literal 0) (.literal 1)⟩]

/-- The deployment that makes the verifier and the prover written by hand. -/
def deployment : Deployment := fixedDeployment verify prove

def position : Fin scheme.goals.length := ⟨0, Nat.zero_lt_one⟩

/-! ## Three valid assemblies with the same declarations -/

example : (deploy 1).valid = true := by decide +kernel
example : (deploy 2).valid = true := by decide +kernel
example : (deploy 1 false).valid = true := by decide +kernel
example : (deploy 1).library.declarations = (deploy 2).library.declarations ∧
    (deploy 1).library.declarations = (deploy 1 false).library.declarations := ⟨rfl, rfl⟩
example : scheme.admitted bits deployment = true := by decide +kernel
example : (model 1).covers deployment scheme position = true := by decide +kernel
example : (model 2).covers deployment scheme position = true := by decide +kernel
example : (model 1 false).covers deployment scheme position = true := by decide +kernel

/-! ## The honest run at each model -/

/-- The game of completeness at a model. -/
noncomputable def game (code : UInt8) (goodness : Bool) : Game :=
  (model code goodness).complete verify prove relation [] (.primitive bit) .bytes (.tuple [])

theorem plays (code : UInt8) (goodness : Bool) (budget : Budget) :
    completeness.play deployment (model code goodness) scheme none budget =
      some (game code goodness) :=
  completeness_of_generated (model code goodness) scheme (verify := verify) (prove := prove)
    (by decide +kernel) (by decide +kernel) rfl (by decide)
    (inputs := ⟨.primitive bit, .bytes, .tuple []⟩) (by decide +kernel) budget

/-- The honest run of a tag, the claim and the empty witness. -/
noncomputable def honest (code : UInt8) (goodness : Bool) (tag : ByteArray) :=
  (model code goodness).honest verify prove [] .bytes [.bytes tag, .primitive bit ()] (.tuple [])

theorem honest_zero (tag : ByteArray) : honest 0 true tag = pure true := by kernel_rfl
theorem honest_one (tag : ByteArray) : honest 1 true tag = pure true := by kernel_rfl
theorem honest_two (tag : ByteArray) : honest 2 true tag = pure false := by kernel_rfl
theorem honest_collapsed (tag : ByteArray) : honest 1 false tag = pure false := by kernel_rfl

/-! ## The goal at each model -/

open Classical in
/-- At a model whose honest run accepts at every tag, no player wins the game: the verdict is
never a win. -/
theorem advantage_eq_zero {code : UInt8} {goodness : Bool}
    (accepts : ∀ tag, honest code goodness tag = pure true)
    (player : (game code goodness).Player) : (game code goodness).advantage player = 0 := by
  refine (Game.search_advantage _ _ _ _ _ player).trans ?_
  refine prEvent_eq_zero_of_forall_mem_support _ _ fun won mem winning => ?_
  rw [mem_support_bind_iff] at mem
  obtain ⟨⟨⟨tag, ⟨⟩, ⟨⟩, ⟨⟩⟩, state⟩, -, mem⟩ := mem
  erw [StateT.run'_eq, StateT.run_bind, map_bind, mem_support_bind_iff] at mem
  obtain ⟨result, honestRun, mem⟩ := mem
  change result ∈ support ((honest code goodness tag).run state) at honestRun
  rw [accepts tag] at honestRun
  erw [StateT.run_pure, support_pure, Set.mem_singleton_iff] at honestRun
  subst honestRun
  erw [StateT.run_pure, map_pure, support_pure, Set.mem_singleton_iff] at mem
  subst mem
  simp at winning

/-- The claim is related to the empty witness at every model of the unit. -/
theorem related (code : UInt8) (goodness : Bool) :
    relates (model code goodness).interpretation relation [] [.primitive bit (), .tuple []] := by
  unfold relates
  kernel_rfl

/-- Where the honest run accepts at every tag, the goal holds. -/
theorem holds {code : UInt8} {goodness : Bool}
    (accepts : ∀ tag, honest code goodness tag = pure true) :
    GoalStatement deployment (model code goodness) scheme position :=
  goalStatement_of_route (model code goodness) scheme position
    (template := completeness) rfl (plays code goodness) (fun _ _ absent => nomatch absent)
    (Route.ofBounded (error := fun _ => 0) fun _ player _ =>
      le_of_eq (advantage_eq_zero accepts player))
    (fun _ _ => rfl) (fun _ => .nil)
    fun _ _ _ => ⟨0, by simp [scheme, fixedScheme, position, errorAt, ratioTerms, NatExpr.eval?],
      le_rfl⟩

/-- The player that gives the empty tag, the claim and the empty witness, and asks nothing. -/
def giver (code : UInt8) (goodness : Bool) : (game code goodness).Player :=
  fun _ => pure (ByteArray.empty, (), (), ())

open Classical in
/-- Where the honest run accepts at no tag, that player always wins. -/
theorem giver_wins {code : UInt8} {goodness : Bool}
    (rejects : ∀ tag, honest code goodness tag = pure false) :
    (game code goodness).advantage (giver code goodness) = 1 := by
  refine (Game.search_advantage _ _ _ _ _ _).trans ?_
  have rejected : ∀ tag, (model code goodness).honest verify prove [] .bytes
      [.bytes tag, .primitive bit ()] (.tuple []) = pure false := rejects
  erw [simulateQ_pure, StateT.run_pure, pure_bind, StateT.run'_eq, StateT.run_bind,
    rejected, StateT.run_pure, pure_bind, StateT.run_pure, map_pure]
  have related := related code goodness
  dsimp only [inRelation, encode, encodeAll]
  simp [related]

/-- Where the honest run accepts at no tag, the goal fails: that player is within every
budget, since the model counts no class, and its advantage is one, above the error, zero. -/
theorem fails {code : UInt8} {goodness : Bool}
    (rejects : ∀ tag, honest code goodness tag = pure false) :
    ¬ GoalStatement deployment (model code goodness) scheme position := by
  rintro ⟨maker, found, claim⟩
  obtain rfl : maker = completeness := (Option.some.inj found).symm
  obtain ⟨played, played_eq, -, claim⟩ := claim (fun _ => 0)
  obtain rfl : played = game code goodness :=
    (Option.some.inj ((plays code goodness _).symm.trans played_eq)).symm
  obtain ⟨solved, built, -, bound, valued, below⟩ :=
    claim (giver code goodness) (fun _ _ member => nomatch member)
  obtain rfl : solved = [] := (Option.some.inj built).symm
  obtain rfl : bound = 0 := by
    simp [scheme, fixedScheme, position, errorAt, ratioTerms, NatExpr.eval?] at valued
    exact valued.symm
  rw [giver_wins rejects] at below
  exact absurd below (by simp)

/-! ## The statement at each assembly -/

/-- At the assembly that writes the bit as 1 the goal is stated. -/
theorem stated_one : (deploy 1).Statement deployment scheme position :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, holds honest_one⟩
-- So it is at the one that writes it as 0, which reads as a Boolean too.
example : (deploy 0).Statement deployment scheme position :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, holds honest_zero⟩

-- At the one that writes it as 2, and at the one where no bit is good, it is not. The goal alone is
-- at fault: each assembly is valid, the scheme is admitted, and each model covers the goal.
theorem not_stated_two : ¬ (deploy 2).Statement deployment scheme position :=
  fun stated => fails honest_two stated.holds
theorem not_stated_collapsed : ¬ (deploy 1 false).Statement deployment scheme position :=
  fun stated => fails honest_collapsed stated.holds

-- So that the goal is stated at every valid assembly of these declarations is false, and that it is
-- stated at one of them is true: the declarations do not fix the truth value.
example : ¬ ∀ assembly : Assembly bits,
    assembly.library.declarations = (deploy 1).library.declarations →
      assembly.valid = true → assembly.Statement deployment scheme position :=
  fun all => not_stated_two (all (deploy 2) rfl (by decide +kernel))
example : ∃ assembly : Assembly bits,
    assembly.library.declarations = (deploy 1).library.declarations ∧
      assembly.Statement deployment scheme position :=
  ⟨deploy 1, rfl, stated_one⟩

end DemonstrandumTests.Statement.Assembly
