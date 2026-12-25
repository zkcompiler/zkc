module

public import Demonstrandum.Statement.Published
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Catalogue
public import QuodSchemes.EqualRatioLine.Code
public import QuodSchemes.EqualRatioLine.Installation
import Demonstrandum.Bridge.World.Total
import Demonstrandum.Bridge.World.Units

/-!
# Equal ratio over the line as an instance

The deployment that the scheme names as data (`choices`), at a slot, a modulus and the bytes of an
element, closed at the library's catalogue at blocks of one coin, is `closed`, and with the
generated verifier it is the instance `deployed`. The scheme has no naturals: the three numbers are
in the deployment.

The catalogue places the transport and the arithmetic of the integers modulo the number
(`units`), and means by the deployment their assembly (`meant`). Its model is the scheme's over the
field of the integers modulo the prime, where a coin of the field is the element at a uniform
residue (`model_eq`).

What a published statement asks of an instance, of a prover and of a relation holds here at every
slot whose premises are decided, every prime and every number of bytes that holds its residues
(`runsAt`, `proves`, `computes`). This module names no digest, so it builds where a program is
another than the one whose digest is published.
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (Presented Takes carrier residuesIn supplied)

@[expose] public section

/-- **The closed deployment**: the choices with the pin of the transport at the slot and the pin of
the field's unit. -/
def closed (width modulus bytes : Nat) : ClosedDeployment :=
  ⟨choices width modulus bytes, 1, [
    ⟨(QuodLibrary.Transport.declarations width 1).digest, QuodLibrary.Transport.record.meaning⟩,
    ⟨QuodLibrary.Arithmetic.declarations.digest, QuodLibrary.Arithmetic.record.meaning⟩]⟩

/-- **The instance** at a slot, a modulus and the bytes of an element. -/
def deployed (width modulus bytes : Nat) : Quod.Datum.Instance :=
  ⟨languageVersion, closed width modulus bytes, [], verifierCode width⟩

section

variable (width modulus bytes : Nat) [NeZero modulus] (takes : Takes modulus bytes)

/-- The field that the use of the unit gives, presented. -/
def presented : Presented (ZMod modulus) := residuesIn modulus bytes takes.2

/-- The two units that the deployment places. -/
def units : List PlacedUnit :=
  [QuodLibrary.Transport.placed width 1 lineService,
    QuodLibrary.Arithmetic.placed (ZMod modulus) (presented modulus bytes takes)]

end

end

public section

variable {width modulus bytes : Nat}

/-- **The choices close** at the library's catalogue, where the arithmetic unit takes the two
numbers. -/
theorem closes (takes : Takes modulus bytes) :
    (choices width modulus bytes).close QuodLibrary.catalogue.records 1 =
      some (closed width modulus bytes) := by
  have found : (choices width modulus bytes).found QuodLibrary.catalogue.records 1 =
      some [(QuodLibrary.Transport.record, QuodLibrary.Transport.declarations width 1),
        (QuodLibrary.Arithmetic.record, QuodLibrary.Arithmetic.declarations)] := by
    have field : (fieldUse modulus bytes).find QuodLibrary.catalogue.records 1 .protocol =
        some (QuodLibrary.Arithmetic.record, QuodLibrary.Arithmetic.declarations) := by
      change ((if Takes modulus bytes then some QuodLibrary.Arithmetic.declarations
        else none).filter (·.name = QuodLibrary.Arithmetic.record.name)).map
          (fun data => (QuodLibrary.Arithmetic.record, data)) = _
      rw [ite_eq_left takes]
      rfl
    change [(UnitPart.transport, lineUse width), (.protocol, fieldUse modulus bytes)].mapM
      (fun (part, use) => use.find QuodLibrary.catalogue.records 1 part) = _
    simp only [List.mapM_cons, List.mapM_nil, field]
    rfl
  have ordered : (choices width modulus bytes).ordered = true :=
    show (choices 0 0 0).ordered = true by decide +kernel
  rw [DeploymentChoices.close, ite_eq_left ordered, found]
  rfl

/-- The deployment carries the generated verifier: it is the line's, at the scheme's purpose. -/
theorem carried : QuodLibrary.catalogue.carries (choices width modulus bytes) 1
    (verifierCode width) = true :=
  QuodLibrary.Transport.isLine_lineEntry width 1 purpose 0 linkedHearer linkedDecision _ _ _

theorem formed (takes : Takes modulus bytes) :
    (deployed width modulus bytes).wellFormed QuodLibrary.catalogue = true := by
  simp only [Quod.Datum.Instance.wellFormed, deployed, beq_self_eq_true, Bool.true_and,
    DeploymentChoices.closed_of_close (closes takes)]
  exact carried

/-! ## What the deployment means -/

section

variable [NeZero modulus] (takes : Takes modulus bytes)

/-- **The deployment places the two units**, at every slot, modulus and number of bytes. -/
theorem placed : (choices width modulus bytes).all.mapM (QuodLibrary.catalogue.place 1) =
    some (units width modulus bytes takes) := by
  have field : QuodLibrary.catalogue.place 1 (fieldUse modulus bytes) =
      some (QuodLibrary.Arithmetic.placed (ZMod modulus) (presented modulus bytes takes)) :=
    dite_eq_left takes
  change [lineUse width, fieldUse modulus bytes].mapM (QuodLibrary.catalogue.place 1) = _
  simp only [List.mapM_cons, List.mapM_nil, field]
  rfl

/-- The units stand together where the checks at the slot are decided. -/
theorem together (decided : Decided width) :
    PlacedUnit.Together (units width modulus bytes takes) where
  distinct := List.nodup_singleton _
  checked := decided.checked
  aligned := by
    intro unit inside kind owned
    simp only [units, List.mem_cons, List.not_mem_nil, or_false] at inside
    rcases inside with rfl | rfl <;> exact absurd owned List.not_mem_nil
  whole := rfl

/-- The assembly of the two units: the hash of the line is its one service. -/
@[expose] def deployedAssembly (decided : Decided width) : Assembly (vocabulary width) where
  library := PlacedUnit.library (together takes decided)
  sampling := PlacedUnit.sampling (together takes decided)
  services := [QuodLibrary.Transport.oracle _ (found width) lineService queries]

/-- **What the deployment means**, at every slot, modulus and number of bytes. -/
theorem meant (decided : Decided width) :
    QuodLibrary.catalogue.assembly (closed width modulus bytes).choices
        (closed width modulus bytes).capacity =
      some ⟨vocabulary width, deployedAssembly takes decided⟩ :=
  Catalogue.assembly_of_together (placed takes) (together takes decided) rfl
    (PlacedUnit.allServices_cons
      (here := [QuodLibrary.Transport.oracle _ (found width) lineService queries]) (there := [])
      (dite_eq_left (found width))
      (PlacedUnit.allServices_cons (here := []) (there := []) rfl rfl))
    rfl (Bool.and_eq_true_iff.mpr ⟨by
      have swap : [QuodLibrary.Transport.declarations width 1,
          QuodLibrary.Arithmetic.declarations].Perm
          [QuodLibrary.Arithmetic.declarations, QuodLibrary.Transport.declarations width 1] :=
        List.Perm.swap ..
      change (Ownership.valid (vocabulary width) [QuodLibrary.Transport.declarations width 1,
          QuodLibrary.Arithmetic.declarations] &&
        Ownership.routes [QuodLibrary.Transport.declarations width 1,
          QuodLibrary.Arithmetic.declarations] (request width).services) = true
      rw [Ownership.valid_perm _ swap, Ownership.routes_perm swap]
      exact decided.owned, rfl⟩)

end

/-! ## The model of the deployment -/

section Prime

variable [Fact modulus.Prime] [NeZero modulus] (takes : Takes modulus bytes)
  (decided : Decided width)

/-- A field element at a uniform residue. -/
@[expose, instance_reducible] def uniform (modulus : Nat) [NeZero modulus] :
    SampleableType (ZMod modulus) :=
  (QuodLibrary.Arithmetic.residues modulus).sampleable ⟨0⟩

/-- A model over the scheme's units and its one service, by its formats, its ranks and its draws. -/
private def modelBy (decided : Decided width) (formats : Formats (carrier (ZMod modulus)))
    (ranks : Ranks (carrier (ZMod modulus)))
    (draws : (key : Key) → (vocabulary width).coinType key = true →
      SampleableType (carrier (ZMod modulus) key)) : Model (vocabulary width) :=
  Assembly.model ⟨{
      library width decided.checked (ZMod modulus) (presented modulus bytes takes) with
      formats := formats
      ranks := ranks },
    ⟨draws⟩, [QuodLibrary.Transport.oracle _ (found width) lineService queries]⟩

/-- **The model of the deployment is the scheme's**, over the field of the integers modulo the
prime, where a coin of the field is the element at a uniform residue. -/
theorem model_eq :
    letI := uniform modulus
    (deployedAssembly takes decided).model =
      model width decided.checked (ZMod modulus) (presented modulus bytes takes) := by
  let := uniform modulus
  have draws : (PlacedUnit.sampling (together takes decided)).primitive =
      (sampling width decided.checked (ZMod modulus)
        (presented modulus bytes takes)).primitive := by
    funext key coin
    by_cases here : key = key% "field"
    · subst here
      rfl
    · change (vocabulary width).coinType key = true at coin
      simp [vocabulary, QuodLibrary.Arithmetic.vocabulary, Vocabulary.coinType, Vocabulary.type?,
        Ne.symm here] at coin
  change modelBy takes decided
      (SuppliedType.formats [supplied (ZMod modulus) (presented modulus bytes takes)])
      (SuppliedType.ranks [supplied (ZMod modulus) (presented modulus bytes takes)])
      (PlacedUnit.sampling (together takes decided)).primitive =
    modelBy takes decided
      (QuodLibrary.Arithmetic.formats (ZMod modulus) (presented modulus bytes takes))
      (QuodLibrary.Arithmetic.ranks (ZMod modulus) (presented modulus bytes takes))
      (sampling width decided.checked (ZMod modulus) (presented modulus bytes takes)).primitive
  rw [QuodLibrary.Arithmetic.formats_supplied, QuodLibrary.Arithmetic.ranks_supplied, draws]

/-- **What is asked of the instance** holds at every slot whose premises are decided, every prime
and every number of bytes that holds its residues. -/
theorem runsAt : (deployed width modulus bytes).RunsAt QuodLibrary.catalogue claimG
    (deployedAssembly takes decided) where
  formed := formed takes
  meant := meant takes decided
  verifies := by
    let := uniform modulus
    rw [model_eq takes decided]
    exact ⟨verifier_runs decided _ _, rfl, rfl⟩
  total := by
    let := uniform modulus
    rw [model_eq takes decided]
    have runs := verifier_runs decided (ZMod modulus) (presented modulus bytes takes)
    simp only [Model.runsCode, Bool.and_eq_true, beq_iff_eq] at runs
    exact Model.total_of_stopFree _ (verifierCode width) [] claimG .bytes decided.verifier
      rfl rfl rfl rfl rfl runs.2

/-- The generated prover is a program of the model. -/
theorem proves : (deployedAssembly takes decided).model.IsProgram (proverCode width) []
    [.bytes, claimG, fieldG] .bytes := by
  let := uniform modulus
  rw [model_eq takes decided]
  exact ⟨prover_runs decided _ _, rfl, rfl⟩

/-- **The scheme's relation computes** that the witness is the discrete logarithm of the third
element of the claim to the first, and of the fourth to the second. -/
theorem computes : Computes (deployedAssembly takes decided).model.interpretation linkedRelation []
    (types := carrier (ZMod modulus)) (claim := claimG) (witness := fieldG)
    fun ((g, h, u, v, ()) : ZMod modulus × ZMod modulus × ZMod modulus × ZMod modulus × Unit)
      (x : ZMod modulus) => u = x * g ∧ v = x * h := by
  let := uniform modulus
  rw [model_eq takes decided]
  exact ⟨rfl, fun (g, h, u, v, ()) x =>
    relates_iff decided.checked (ZMod modulus) (presented modulus bytes takes) g h u v x⟩

end Prime

end

end QuodSchemes.EqualRatioLine
