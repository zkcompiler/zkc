module

import Demonstrandum.Statement.Registry
import Quod.Description.Code
import Quod.Datum.Equality
import Demonstrandum.Bridge.Goal
import Demonstrandum.Bridge.Assembly
import Demonstrandum.Theory.Route.Carried
import DemonstrandumTests.Support.KernelRfl
import DemonstrandumTests.Support.Fixed

/-!
# A goal over a registry

One unit declares a primitive type, a bit with one value, and a function that says whether a
bit is good. Two libraries of the unit write the bit as the byte 1 and as the byte 2: each is
a format that reads back what it writes and accepts nothing else, and their assemblies are
valid and have the same names. The prover writes the claim, a bit, in its format; the
verifier reads the proof as a Boolean and accepts where it reads one and the bit is good. The
byte 1 reads as a Boolean and the byte 2 does not, so the goal of completeness holds where the
bit is written as 1 and fails where it is written as 2: a statement over the valid assembly of
some names has no one truth value. A registry that reads
the format from the argument of the unit's name, below 256, registers the goal at the argument
1, refutes it at 2, and refuses the name without its argument and the argument 257, which
writes the bit as 1 does: two arguments that the registry reads alike are two requests, and
the one out of range is refused before the registry interprets it. A registry whose set holds,
beside the model where the goal holds, a model where the function says that no bit is good
refutes the goal.
-/

namespace DemonstrandumTests.Statement.Registry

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
  write := fun _ _ _ => ⟨#[code]⟩
  read := fun _ _ bytes => match bytes.data.toList with
    | first :: after => if first = code then some ((), ⟨after.toArray⟩) else none
    | [] => none
  coin := fun _ _ => none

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
  obtain ⟨⟨list⟩⟩ := bytes
  cases list with
  | nil => simp [numbered] at read
  | cons first after =>
    simp only [numbered] at read
    split at read
    · cases read
      rename_i same
      subst same
      apply ByteArray.ext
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

/-- The unit, with the meaning of `good`. It supplies the reader of the tests at the verifier
and the prover written by hand. -/
def unitWith (goodness : Bool) : UnitSpec carrier where
  declarations := ⟨owner, bits, bits⟩
  functions := (.total fun _ ((), ()) => goodness, ())
  deploymentReaders := [fixedReader verify prove]

/-- A library of the unit: the bit written as `code`, and `good` as given. -/
def library (code : UInt8) (goodness : Bool) : Library bits where
  checked := rfl
  carrier := carrier
  inhabited := fun _ => ⟨()⟩
  units := [unitWith goodness]
  formats := numbered code
  readers := ReadersAligned.empty rfl
  supplied := rfl

/-- An assembly of a library of the unit, whose unit supplies the reader of the tests at the
verifier and the prover written by hand. -/
def deploy (code : UInt8) (goodness : Bool := true) : Assembly bits :=
  ⟨library code goodness,
    ⟨fun key coin => absurd coin (by
      by_cases same : bit = key <;> simp [Vocabulary.coinType, Vocabulary.type?, bits, same])⟩,
    []⟩

def model (code : UInt8) (goodness : Bool := true) : Model bits := (deploy code goodness).model

/-! ## The scheme -/

def scheme : CheckedScheme := fixedScheme bits bitType relation []
  [⟨Property.completeness, none, [], .ratio (.literal 0) (.literal 1)⟩]

/-- The registry of deployments of every assembly of the unit: the statement layer's readers and
the reader of the tests at the verifier and the prover written by hand. -/
def deployments : Deployments := fixedDeployments verify prove

example (code : UInt8) (goodness : Bool) : (deploy code goodness).deployments = deployments := rfl

def position : Fin scheme.goals.length := ⟨0, Nat.zero_lt_one⟩

/-! ## Two valid assemblies with the same names -/

example : (deploy 1).valid = true := by decide +kernel
example : (deploy 2).valid = true := by decide +kernel
example : (deploy 1).names = (deploy 2).names := rfl
example : scheme.admitted bits deployments = true := by decide +kernel
example : (model 1).covers deployments scheme position = true := by decide +kernel
example : (model 2).covers deployments scheme position = true := by decide +kernel

/-- The names of the assembly name the unit once. -/
theorem distinct (code : UInt8) (goodness : Bool) : (deploy code goodness).names.units.Nodup :=
  List.nodup_singleton owner

/-! ## The honest run at each model -/

/-- The game of completeness at a model. -/
noncomputable def game (code : UInt8) (goodness : Bool) : Game :=
  (model code goodness).complete verify prove relation [] (.primitive bit) .bytes (.tuple [])

theorem plays (code : UInt8) (goodness : Bool) (budget : Budget) :
    completeness.play deployments (model code goodness) scheme none budget =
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
    GoalStatement deployments (model code goodness) scheme position :=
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
    ¬ GoalStatement deployments (model code goodness) scheme position := by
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

/-! ## The statement over the valid assembly of some names -/

theorem holds_zero : GoalStatement deployments (model 0) scheme position := holds honest_zero
theorem holds_one : GoalStatement deployments (model 1) scheme position := holds honest_one
theorem fails_two : ¬ GoalStatement deployments (model 2) scheme position := fails honest_two
/-- Where the function says that no bit is good, the goal fails at the numbering where it holds
otherwise. -/
theorem fails_collapsed : ¬ GoalStatement deployments (model 1 false) scheme position :=
  fails honest_collapsed

-- The approved assembly's statement at one request of names: proved at the one assembly and
-- refuted at the other.
example : (deploy 1).statement (deploy 1).names scheme position :=
  (Assembly.statement_iff (distinct 1 true)).mpr
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, holds_one⟩
example : ¬ (deploy 2).statement (deploy 1).names scheme position :=
  fun claim => fails_two ((Assembly.statement_iff (distinct 2 true)).mp claim).2.2.2.2

-- So that the goal holds at the valid assemblies of these names is false, and that it holds at
-- one of them is true: the names do not fix the truth value.
example : ¬ ∀ assembly : Assembly bits, assembly.names = (deploy 1).names →
    assembly.valid = true → assembly.statement (deploy 1).names scheme position :=
  fun all => fails_two ((Assembly.statement_iff (distinct 2 true)).mp
    (all (deploy 2) rfl (by decide +kernel))).2.2.2.2
example : ∃ assembly : Assembly bits, assembly.names = (deploy 1).names ∧
    assembly.valid = true ∧ assembly.statement (deploy 1).names scheme position :=
  ⟨deploy 1, rfl, by decide +kernel, (Assembly.statement_iff (distinct 1 true)).mpr
    ⟨rfl, by decide +kernel, by decide +kernel, by decide +kernel, holds_one⟩⟩

/-! ## A registry that reads the numbering from the name -/

/-- The unit's name at arguments, and no service and no problem. -/
def request (arguments : List Nat) : ArgumentRequest := ⟨[⟨owner, arguments⟩], [], []⟩

-- The requests at two numberings have the same names.
example : (request [1]).names = (request [2]).names := rfl
example : (request [1]).names = (deploy 1).names := rfl

/-- The model of the numbering that the argument of the unit's name gives: the byte that
writes the bit. The registry reads one argument of the unit's name, below 256; a name with no
argument, an argument out of range, or another name, is no request of this registry. -/
def byNumbering : Registry bits where
  arguments := fun name => if name = owner then some [256] else none
  models := fun asked =>
    match asked with
    | ⟨[⟨_, [code]⟩], [], []⟩ => some {model (UInt8.ofNat code)}
    | _ => none
  deployments := deployments

theorem registered_one : Registered byNumbering (request [1]) scheme position :=
  (registered_singleton_iff rfl).mpr holds_one

/-- With admission: the scheme is admitted, and the one model covers the goal and states it. -/
theorem stated_one : Stated byNumbering (request [1]) scheme position :=
  (stated_singleton_iff rfl).mpr ⟨by decide +kernel, by decide +kernel, holds_one⟩

example : Registered byNumbering (request [1]) scheme position := stated_one.registered
example : Admits byNumbering (request [1]) scheme position := stated_one.admits

-- Admission claims no security: the goal is admitted at the request at which it fails.
example : Admits byNumbering (request [2]) scheme position :=
  ⟨by decide +kernel, _, rfl, ⟨_, rfl⟩, fun _ member => by rw [member]; decide +kernel⟩

theorem refused_two : ¬ Stated byNumbering (request [2]) scheme position :=
  fun stated => fails_two (((stated_singleton_iff rfl).mp stated).2.2)

theorem refuted_two : ¬ Registered byNumbering (request [2]) scheme position :=
  fun registered => fails_two ((registered_singleton_iff rfl).mp registered)

/-! ## The request is checked before it is interpreted -/

-- The arguments 1 and 257 write the bit alike: the registry's interpretation alone would give
-- the one model at both.
example : UInt8.ofNat 257 = UInt8.ofNat 1 := rfl
example : byNumbering.models (request [257]) = byNumbering.models (request [1]) := rfl

/-- The argument 257 is out of range: the check refuses the request, which denotes nothing. -/
theorem refused_range : byNumbering.denotes (request [257]) = none := by decide +kernel

example : ¬ Registered byNumbering (request [257]) scheme position :=
  not_registered_of_refused refused_range
example : ¬ Stated byNumbering (request [257]) scheme position :=
  not_stated_of_refused refused_range

/-- The name without its argument is refused: its arity is not the registry's. -/
theorem refused_bare : ¬ Registered byNumbering (request []) scheme position :=
  not_registered_of_refused (by decide +kernel)

example : ¬ Stated byNumbering (request []) scheme position :=
  not_stated_of_refused (by decide +kernel)

/-- The name at two arguments is refused. -/
example : ¬ Registered byNumbering (request [1, 1]) scheme position :=
  not_registered_of_refused (by decide +kernel)

/-- The name twice is refused, though each is canonical. -/
example : byNumbering.denotes ⟨[⟨owner, [1]⟩, ⟨owner, [1]⟩], [], []⟩ = none := by decide +kernel

-- The registry of an approved assembly knows the request of its names with no argument, and
-- no request whose name carries an argument.
example : (deploy 1).registry.denotes (.ofNames (deploy 1).names) =
    some {model 1} :=
  ((deploy 1).registry_ofNames _ (by decide +kernel)).trans
    (ite_eq_left ⟨rfl, by decide +kernel⟩)
example : (deploy 1).registry.denotes (request [1]) = none := by decide +kernel

-- Another name is refused.
example : ¬ Registered byNumbering ⟨[⟨⟨key% "other", 1⟩, [1]⟩], [], []⟩ scheme position :=
  not_registered_of_refused (by decide +kernel)

/-! ## Sets of more than one model -/

/-- The two numberings at which the goal holds, under one request. -/
def bothHolding : Registry bits :=
  ⟨fun _ => some [256], fun _ => some {model 0, model 1}, deployments⟩

example : Registered bothHolding (request [0]) scheme position :=
  (registered_iff (show bothHolding.denotes (request [0]) = some {model 0, model 1} from rfl)).mpr
    ⟨⟨model 0, Or.inl rfl⟩, fun _ member => by
      rcases member with same | same <;> rw [same]
      · exact holds_zero
      · exact holds_one⟩

/-- Beside the model where the goal holds, a model where no bit is good. -/
def withCollapsed : Registry bits :=
  ⟨fun _ => some [256], fun _ => some {model 1, model 1 false}, deployments⟩

example : ¬ Registered withCollapsed (request [1]) scheme position :=
  not_registered_of_false
    (show withCollapsed.denotes (request [1]) = some {model 1, model 1 false} from rfl)
    (Or.inr rfl) fails_collapsed

/-- An empty set registers nothing, though every model in it satisfies the goal. -/
def empty : Registry bits := ⟨fun _ => some [256], fun _ => some ∅, deployments⟩

example : ¬ Registered empty (request [1]) scheme position :=
  fun registered => by
    obtain ⟨nonempty, _⟩ :=
      (registered_iff (show empty.denotes (request [1]) = some ∅ from rfl)).mp registered
    exact Set.not_nonempty_empty nonempty

end DemonstrandumTests.Statement.Registry
