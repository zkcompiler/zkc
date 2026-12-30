module

public import Demonstrandum.Bridge.Opening.Grounds
public import Demonstrandum.Theory.Opening.HashOpenings

/-!
# The labels that a use serves

A use among the uses of a deployment serves the labels at which it is the first use that fits
(`Served`). Such a label is of its kind, at no type and at as many naturals as the kind takes
(`Served.facts`); where no use before it has the key of its kind, it serves every such label
(`Keeper.useAt`). A commitment states its side at the labels that its use serves. A deployment has
its labels in a type of its own, and a label of the use there is a label that the use serves
(`Served.of`), two of them apart where the deployment's labels are (`Served.of_injective`). A hash
of bytes takes the values of a type at each label as they are written (`encodingAt`).

SKELETON: real.
-/

@[expose] public section

namespace QuodLibrary.Commitment

open Quod.Datum Demonstrandum Demonstrandum.Opening

/-- A value moved along an equation of types and back is itself. -/
theorem cast_back {α β : Type} (there : α = β) (back : β = α) (value : β) :
    cast there (cast back value) = value :=
  (cast_cast back there value).trans (cast_eq _ value)

/-- The labels that a use serves among the uses. -/
abbrev Served (uses : List Use) (use : Use) : Type :=
  { label : OracleLabel // useAt? uses label = some use }

/-- A label that a use serves is of its kind, at no type and at the count of its naturals. -/
theorem Served.facts {uses : List Use} {use : Use} (label : Served uses use) :
    use.kind.key = label.val.kind ∧ label.val.types = [] ∧
      label.val.naturals.length = use.kind.statics.naturals := by
  have holds := List.find?_some label.property
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff, beq_iff_eq] at holds
  exact ⟨holds.1.1, holds.1.2, holds.2⟩

variable {L : Type} {uses : List Use} {use : Use}

/-- A label of a use among the labels of a deployment, as a label that the use serves. -/
def Served.of (lab : L → OracleLabel) (label : { l : L // useAt? uses (lab l) = some use }) :
    Served uses use :=
  ⟨lab label.val, label.property⟩

/-- Two labels of a use among labels that are apart are apart as labels that the use serves. -/
theorem Served.of_injective {lab : L → OracleLabel} (apart : Function.Injective lab) :
    Function.Injective (Served.of (uses := uses) (use := use) lab) := fun _ _ same =>
  Subtype.ext (apart (congrArg Subtype.val same))

/-- The values of a type at each label as bytes, written in their format at a profile; bytes that
read as no value are read as some value. -/
noncomputable def encodingAt {v : Vocabulary} {I : Interpretation v} {profile : Nat}
    (readsBack : I.formats.readsBack profile) (type : L → GroundTy)
    (valued : ∀ l, (type l).hasValue = true) (data : ∀ l, (type l).isData = true) :
    Opening.Encoding (fun l => El I.carrier (type l)) (List UInt8) where
  put l value := writeValue I.formats profile (type l) value
  get l bytes := ((readValue I.formats profile (type l) bytes).map Prod.fst).getD
    (Classical.choice (nonempty_of_hasValue I _ (valued l)))
  roundtrip l value := by
    have read := readValue_writeValue I.formats profile readsBack (type l) (data l) value []
    rw [List.append_nil] at read
    rw [read]
    rfl

end QuodLibrary.Commitment
