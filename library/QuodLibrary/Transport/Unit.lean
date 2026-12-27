module

public import QuodLibrary.Transport.Opening.Wrapper
public import QuodLibrary.Transport.Spec
public import Demonstrandum.Statement.Catalogue

/-!
# The transport in the catalogue

The meaning of the transport's unit at a use of its record (`QuodLibrary.Transport.record`). There
the unit supplies its declarations with their functions, and the hash of the line as one random
function, installed under the key of the use, its queries counted under that key
(`Quod.Datum.Key.counted`).

**What the unit makes of the programs of a scheme** (`wraps`) is the wrapper of the line at the
purpose, the format, the slot and the capacity: around the two programs alone where the deployment
commits to nothing, and with the package that checks the commitments where it commits to something.
So a verifier that a deployment carries starts its line from the purpose that the deployment names,
and then from the tag, the naturals and the claim, and it checks each commitment by the code of the
unit that the deployment names for its kind. Its code has the purpose, the format and these checks
written in it, so it is made at one of each (`told_of_wraps`). It asks the hash of the line, and
what these checks ask (`asks_of_wraps`).
-/

namespace QuodLibrary.Transport

open Quod.Datum Demonstrandum

@[expose] public section

/-- The verifier that the line makes of the programs of a scheme, at a slot and a capacity: the
wrapper around the two alone where nothing is committed to, and the wrapper with the package that
checks the commitments where something is. -/
def wrapped (width capacity : Nat) (whole : Vocabulary) (uses : List Use) (purpose : List UInt8)
    (format : Nat) (programs : Programs) : Option Resolved :=
  if uses.isEmpty then some (lineEntry purpose format width capacity programs.hearer
    programs.decision programs.naturals [programs.claim, programs.transcript, programs.output] [])
  else committedVerifier whole uses purpose format width capacity programs

/-- The prover that the line makes, at a slot and a capacity: the sender around the program that
speaks alone where nothing is committed to, and the sender that commits where something is. -/
def wrappedProver (width capacity : Nat) (whole : Vocabulary) (uses : List Use)
    (purpose : List UInt8) (format : Nat) (signature : DescriptionSignature)
    (decision speaker : Resolved) : Option Resolved :=
  if uses.isEmpty then lineProver purpose format width capacity signature speaker
  else committedProver whole uses purpose format width capacity signature decision speaker

/-- The programs in a verifier of the line: its first two slots, at its naturals and its types. -/
def unwrapped : Resolved → Option Programs
  | .mk _ naturals [claim, transcript, output] _ ((hearer, _) :: (decision, _) :: _) _ =>
    some ⟨naturals, claim, transcript, output, hearer, decision⟩
  | _ => none

/-- **What the line makes of the programs of a scheme** at a slot and a capacity. -/
def wraps (width capacity : Nat) : Wraps where
  verifier := wrapped width capacity
  prover := wrappedProver width capacity
  decodes sizes := coinReduces sizes width
  inside := unwrapped

/-- A verifier of the line holds the programs that it is made of. -/
theorem unwrapped_of_wraps {width capacity : Nat} {whole : Vocabulary} {uses : List Use}
    {purpose : List UInt8} {format : Nat} {programs : Programs} {made : Resolved}
    (makes : wrapped width capacity whole uses purpose format programs = some made) :
    unwrapped made = some programs := by
  unfold wrapped at makes
  split at makes
  · cases makes
    rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp makes
    rfl

/-- What a verifier of the line has written in it: the root and the format, where it starts the
line, and the checks of the commitments, which fill the slots of its second package. -/
private def written : Resolved → Option (ByteArray × Size × List Resolved)
  | .mk code _ _ _ _ packages => match code.body with
    | .mk [_, .branch _ _ _ (_ :: .mk (.compute _ (.bytes root) ::
        .compute _ (.function _ ⟨[format], _⟩ _) :: _) _ :: _)] _ =>
      some (root, format, match packages with
        | [_, (.mk _ _ _ _ checks _, _)] => checks.map (·.1)
        | _ => [])
    | _ => none

private theorem written_of_wraps {width capacity : Nat} {whole : Vocabulary} {uses : List Use}
    {purpose : List UInt8} {format : Nat} {programs : Programs} {made : Resolved}
    (makes : wrapped width capacity whole uses purpose format programs = some made) :
    written made = some (lineRoot purpose, .literal format, uses.map (·.code.check)) := by
  unfold wrapped at makes
  split at makes
  · next none =>
    cases makes
    rw [List.isEmpty_iff.mp none]
    rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp makes
    refine congrArg (fun checks => some (lineRoot purpose, Size.literal format, checks)) ?_
    exact (List.map_map ..).trans rfl

/-- A size that is a number says which. -/
private theorem literal?_literal (value : Nat) : (Size.literal value).literal? = some value := by
  cases value <;> rfl

/-- **A verifier of the line is made at one purpose, in one format and with one list of checks.** -/
theorem told_of_wraps {width capacity : Nat} {whole whole' : Vocabulary} {uses uses' : List Use}
    {purpose purpose' : List UInt8} {format format' : Nat} {programs programs' : Programs}
    {made : Resolved}
    (makes : wrapped width capacity whole uses purpose format programs = some made)
    (again : wrapped width capacity whole' uses' purpose' format' programs' = some made) :
    purpose = purpose' ∧ format = format' ∧
      uses.map (·.code.check) = uses'.map (·.code.check) := by
  have same := Option.some.inj ((written_of_wraps makes).symm.trans (written_of_wraps again))
  obtain ⟨root, same⟩ := Prod.mk.inj same
  obtain ⟨size, checks⟩ := Prod.mk.inj same
  exact ⟨congrArg (·.data.toList) root,
    by simpa only [literal?_literal, Option.some.injEq] using congrArg Size.literal? size, checks⟩

/-- **A verifier of the line asks the hash of the line and what the checks of the commitments
ask.** -/
theorem asks_of_wraps {width capacity : Nat} {whole : Vocabulary} {uses : List Use}
    {purpose : List UInt8} {format : Nat} {programs : Programs} {made : Resolved}
    (makes : wrapped width capacity whole uses purpose format programs = some made) :
    ∀ key ∈ made.signature.interface.keys, key = (hash width capacity).key ∨
      ∃ use ∈ uses, key ∈ use.code.check.signature.interface.keys := by
  intro key asked
  unfold wrapped at makes
  split at makes
  · cases makes
    exact .inl (by simpa [lineEntry, lineInstance, lineVerifier, Resolved.signature,
      Signature.atInstance, Interface.at, InterfaceUse.read] using asked)
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.mp makes
    simp only [committedVerifierIn, verifierInHand, Resolved.signature, Signature.atInstance,
      Interface.at, verifierDef, List.map_nil, List.flatten_nil, List.append_nil,
      List.mem_eraseDups, List.mem_cons, List.mem_filter] at asked
    rcases asked with line | ⟨checked, local_⟩
    · exact .inl line
    · refine .inr ?_
      rcases List.mem_cons.mp checked with rfl | among
      · cases local_
      · exact List.mem_flatMap.mp among

/-- What the unit supplies at the key of a use, for slots of a number of bytes and seeds of a
number of slots. -/
def placed (width capacity : Nat) (key : Key) : PlacedUnit where
  declarations := declarations width capacity
  functions carrier _ := functions carrier width capacity
  services {v} I :=
    if found : v.operationInScope? (hash width capacity).key = some (hash width capacity) then
      some [oracle I found key (key.counted hashClass)]
    else none
  wraps := some (wraps width capacity)

/-- **The meaning of the unit** at a use and a capacity: none for slots of no bytes, of which every
coin would be the same. -/
def meaning (use : UnitUse) (capacity : Nat) : Option PlacedUnit :=
  match use.arguments with
  | [width] => if width = 0 then none else some (placed width capacity use.key)
  | _ => none

/-- What the transport supplies at a use is of the bytes of a slot that the use gives. -/
theorem placed_of_meaning {capacity : Nat} {use : UnitUse} {supplied : PlacedUnit}
    (means : meaning use capacity = some supplied) :
    ∃ width, use.arguments = [width] ∧ width ≠ 0 ∧ supplied = placed width capacity use.key := by
  unfold meaning at means
  split at means
  · next width given =>
    split at means <;> cases means
    exact ⟨width, given, ‹_›, rfl⟩
  · cases means

section Hash

variable {v : Vocabulary} (I : Interpretation v) {width capacity : Nat}

/-- What the unit gives as its services is the hash of the line. -/
theorem services_of_placed {key : Key} {services : List (Ideal.Recipe I)}
    (served : (placed width capacity key).services I = some services) :
    ∃ found : v.operationInScope? (hash width capacity).key = some (hash width capacity),
      services = [oracle I found key (key.counted hashClass)] := by
  simp only [placed] at served
  split at served <;> cases served
  exact ⟨‹_›, rfl⟩

/-- **The bytes of a line tell the operation**: no two operations of the hash ask the random
function at one input. -/
theorem linePort_apart
    (found : v.operationInScope? (hash width capacity).key = some (hash width capacity))
    (first second : {operation : Operation I //
      within [(hash width capacity).key] operation = true})
    (same : ((linePort I found).project first).val = ((linePort I found).project second).val) :
    first = second := by
  obtain ⟨_, inside⟩ := first
  obtain ⟨_, inside'⟩ := second
  obtain ⟨_, ⟨_, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside
  obtain ⟨_, ⟨_, ⟨⟩⟩, rfl⟩ := exists_arguments rfl found _ inside'
  cases same
  rfl

end Hash

/-- What the unit supplies is what is asked beside its record. -/
theorem lawful_placed {width capacity : Nat} {use : UnitUse} (given : use.arguments = [width])
    (positive : width ≠ 0) : (placed width capacity use.key).Lawful record use capacity where
  declared := by
    simp only [record, given]
    exact ite_eq_right positive
  counted I _ served := by
    obtain ⟨_, rfl⟩ := services_of_placed I served
    rfl
  provided I _ served _ declared := by
    obtain ⟨_, rfl⟩ := services_of_placed I served
    exact declared
  apart I _ served _ inside := by
    obtain ⟨found, rfl⟩ := services_of_placed I served
    obtain rfl := List.mem_singleton.mp inside
    exact linePort_apart I found
  kept := by
    rintro _ ⟨⟩ _ _ _ _ _ _ makes
    exact unwrapped_of_wraps makes
  told := by
    rintro _ ⟨⟩ _ _ _ _ _ _ _ _ _ _ _ makes again
    exact told_of_wraps makes again
  asks := by
    rintro _ ⟨⟩ _ _ _ _ _ _ makes key asked
    rcases asks_of_wraps makes key asked with rfl | checked
    · exact .inl List.mem_cons_self
    · exact .inr checked

/-- The unit with its meaning. -/
def unit : CatalogueUnit where
  record := record
  meaning := meaning
  lawful use capacity placed means := by
    obtain ⟨width, given, positive, rfl⟩ := placed_of_meaning means
    exact lawful_placed given positive

end

end QuodLibrary.Transport
