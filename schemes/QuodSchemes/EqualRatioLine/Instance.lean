module

public import Demonstrandum.Statement.Published
public import Mathlib.Algebra.Field.ZMod
public import QuodLibrary.Catalogue
public import QuodLibrary.Provers
public import QuodSchemes.EqualRatioLine.Code
public import QuodSchemes.EqualRatioLine.Installation
import Demonstrandum.Bridge.World.Units
import QuodLibrary.Transport.Chosen

/-!
# Equal ratio over the line as an instance

The deployment that the scheme names as data (`choices`), at a slot, a modulus and the bytes of an
element, closed at the library's catalogue at blocks of one coin, is `closed`, and with the
generated verifier it is the instance `deployed`. The scheme has no naturals: the three numbers are
in the deployment.

The catalogue places the transport and the arithmetic of the integers modulo the number
(`units`), and means by the deployment their assembly (`meant`). Its model is the scheme's over the
field of the integers modulo the prime, where a coin of the field is the element at a uniform
residue (`model_eq`). With the library's provers beside it, the catalogue makes of the choices the
deployment that the goals of the scheme are stated at (`overLine_chosen`).

At every slot of some bytes whose premises are decided, every prime and every number of bytes that
holds its residues, the instance is well formed (`formed`) where the function that hashes the line
has the bytes of a slot, its verifier is the one that is generated from the scheme (`programs`, of
`Installation`), and the scheme's relation computes the proposition that is published (`computes`).
This module names no digest, so it builds where a program is another than the one whose digest is
published.
-/

namespace QuodSchemes.EqualRatioLine

open Demonstrandum Quod.Datum
open QuodLibrary.Arithmetic (Inverses Presented Takes carrier inverses residuesIn supplied)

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
    QuodLibrary.Arithmetic.placed (ZMod modulus) (inverses modulus) (presented modulus bytes takes)]

end

end

public section

variable {width modulus bytes : Nat}

/-- The use of the transport places it, at slots of some bytes. -/
theorem line_placed (wide : 0 < width) : QuodLibrary.catalogue.place 1 (lineUse width) =
    some (QuodLibrary.Transport.placed width 1 lineService) :=
  QuodLibrary.Transport.meaning_of_width (use := lineUse width) rfl wide.ne'

/-- **The choices close** at the library's catalogue, where the arithmetic unit takes the two
numbers, at a slot of some bytes whose premises are decided. -/
theorem closes (decided : Decided width) (wide : 0 < width) (takes : Takes modulus bytes) :
    (choices width modulus bytes).close QuodLibrary.catalogue.records 1 =
      some (closed width modulus bytes) := by
  have found : (choices width modulus bytes).found QuodLibrary.catalogue.records 1 =
      some [(QuodLibrary.Transport.record, QuodLibrary.Transport.declarations width 1),
        (QuodLibrary.Arithmetic.record, QuodLibrary.Arithmetic.declarations)] := by
    have field : (fieldUse modulus bytes).find QuodLibrary.catalogue.records 1 .protocol =
        some (QuodLibrary.Arithmetic.record, QuodLibrary.Arithmetic.declarations) := by
      change (if Takes modulus bytes then some QuodLibrary.Arithmetic.declarations
        else none).map (fun data => (QuodLibrary.Arithmetic.record, data)) = _
      rw [ite_eq_left takes]
      rfl
    have line : (lineUse width).find QuodLibrary.catalogue.records 1 .transport =
        some (QuodLibrary.Transport.record, QuodLibrary.Transport.declarations width 1) := by
      change ((QuodLibrary.Arguments.width? [width]).map
        (QuodLibrary.Transport.declarations · 1)).map
          (fun data => (QuodLibrary.Transport.record, data)) = _
      rw [QuodLibrary.Arguments.width?_of_ne_zero wide.ne']
      rfl
    change [(UnitPart.transport, lineUse width), (.protocol, fieldUse modulus bytes)].mapM
      (fun (part, use) => use.find QuodLibrary.catalogue.records 1 part) = _
    simp only [List.mapM_cons, List.mapM_nil, field, line]
    rfl
  have ordered : (formats.contains (choices width modulus bytes).format &&
      (choices width modulus bytes).ordered) = true :=
    show (formats.contains (choices 0 0 0).format && (choices 0 0 0).ordered) = true by
      decide +kernel
  have together : UnitData.together (choices width modulus bytes).kinds
      [QuodLibrary.Transport.declarations width 1, QuodLibrary.Arithmetic.declarations] = true := by
    rw [← Ownership.valid_vocabulary, Ownership.valid_perm _ (.swap ..)]
    exact (Bool.and_eq_true_iff.mp decided.owned).1
  rw [DeploymentChoices.close, ite_eq_left ordered, found, Option.bind_some]
  simp only [List.map_cons, List.map_nil, together, Bool.true_and]
  rfl

/-- The use of the field places the arithmetic, whose unit declares no operation. -/
theorem field_placed (takes : Takes modulus bytes) :
    ∃ placed, QuodLibrary.catalogue.place 1 (fieldUse modulus bytes) = some placed ∧
      placed.declarations = QuodLibrary.Arithmetic.declarations :=
  ⟨_, dite_eq_left takes, rfl⟩

/-- **The function that the deployment names answers the hash of the line**, at a slot of no more
bytes than it has. The arithmetic asks no hash. -/
theorem answered (wide : 0 < width) (room : width ≤ 2 ^ 37) (takes : Takes modulus bytes) :
    HashRule.answerAll (QuodLibrary.catalogue.owned (closed width modulus bytes)) = true := by
  obtain ⟨field, places, declares⟩ := field_placed takes
  have uses : QuodLibrary.catalogue.owned (closed width modulus bytes) =
      [(lineUse width, QuodLibrary.Transport.vocabulary width 1),
        (fieldUse modulus bytes, QuodLibrary.Arithmetic.vocabulary)] := by
    change [lineUse width, fieldUse modulus bytes].filterMap _ = _
    simp only [List.filterMap_cons, List.filterMap_nil, closed, line_placed wide, places,
      Option.map_some, declares]
    rfl
  have hashes : (lineUse width).implementations = [.named key% "sha2-256.mgf1"] := rfl
  have noHash : (fieldUse modulus bytes).implementations = [] := rfl
  have known : HashRule.named key% "sha2-256.mgf1" = some HashRule.sha256Mgf1 := rfl
  have fits : HashRule.answerable HashRule.sha256Mgf1.most
      (QuodLibrary.Transport.hash width 1) = true := by
    obtain ⟨least, rfl⟩ := Nat.exists_eq_succ_of_ne_zero wide.ne'
    have counts : HashRule.declaredCount (QuodLibrary.Transport.seed (least + 1) 1) =
        some (1 * ((least + 1) * 1)) := rfl
    rw [HashRule.answerable, QuodLibrary.Transport.hash, counts]
    exact decide_eq_true (show 1 * ((least + 1) * 1) ≤ 2 ^ 32 * 32 by omega)
  rw [uses]
  simp only [HashRule.answerAll, hashes, noHash, List.all_cons, List.all_nil, known,
    Option.any_some, QuodLibrary.Transport.vocabulary, fits, QuodLibrary.Arithmetic.vocabulary,
    List.isEmpty_nil, Bool.and_true]

/-- **The deployment places the two units**, at every slot of some bytes. -/
theorem placed [NeZero modulus] (takes : Takes modulus bytes) (wide : 0 < width) :
    (choices width modulus bytes).all.mapM (QuodLibrary.catalogue.place 1) =
    some (units width modulus bytes takes) := by
  have field : QuodLibrary.catalogue.place 1 (fieldUse modulus bytes) =
      some (QuodLibrary.Arithmetic.placed (ZMod modulus) (inverses modulus)
        (presented modulus bytes takes)) :=
    dite_eq_left takes
  change [lineUse width, fieldUse modulus bytes].mapM (QuodLibrary.catalogue.place 1) = _
  simp only [List.mapM_cons, List.mapM_nil, field, line_placed wide]
  rfl

/-- **The deployment makes the generated verifier** of the scheme's programs. -/
theorem carried (wide : 0 < width) (takes : Takes modulus bytes) :
    QuodLibrary.catalogue.carries (choices width modulus bytes) 1 (verifierCode width) = true :=
  haveI : NeZero modulus := ⟨Nat.pos_iff_ne_zero.mp takes.1⟩
  Catalogue.carries_iff.mpr ⟨⟨0, claimTy, transcriptTy, unit, hearer, decision⟩,
    Catalogue.verifier_of_placed rfl (placed takes wide) rfl (line_placed wide) rfl _⟩

/-- **The deployment that the goals are stated at is the one that these choices ask for**: what the
library's catalogue makes of them at blocks of one coin. -/
theorem overLine_chosen (wide : 0 < width) (takes : Takes modulus bytes) :
    QuodLibrary.catalogue.deployment QuodLibrary.provers (choices width modulus bytes) 1 =
      overLine width :=
  haveI : NeZero modulus := ⟨Nat.pos_iff_ne_zero.mp takes.1⟩
  QuodLibrary.Transport.deployment_of_line rfl rfl rfl rfl
    (Option.isSome_iff_exists.mpr ⟨_, placed takes wide⟩) rfl rfl

theorem formed (decided : Decided width) (wide : 0 < width) (room : width ≤ 2 ^ 37)
    (takes : Takes modulus bytes) :
    (deployed width modulus bytes).wellFormed QuodLibrary.catalogue = true := by
  simp only [Quod.Datum.Instance.wellFormed, deployed, beq_self_eq_true, Bool.true_and,
    DeploymentChoices.closed_of_close (closes decided wide takes), answered wide room takes]
  exact carried wide takes

/-! ## What the deployment means -/

section

variable [NeZero modulus] (takes : Takes modulus bytes)

/-- The units give a library where the checks at the slot are decided. -/
theorem together (decided : Decided width) :
    PlacedUnit.Together [] (units width modulus bytes takes) where
  distinct := List.nodup_singleton _
  checked := decided.checked
  whole := rfl

/-- The assembly of the two units: the hash of the line is its one service. -/
@[expose] def deployedAssembly (decided : Decided width) : Assembly (vocabulary width) where
  library := PlacedUnit.library (together takes decided)
  sampling := PlacedUnit.sampling (together takes decided)
  services := [QuodLibrary.Transport.oracle _ (found width) lineService queries]

/-- **What the deployment means**, at every slot of some bytes whose premises are decided. -/
theorem meant (decided : Decided width) (wide : 0 < width) :
    QuodLibrary.catalogue.assembly (closed width modulus bytes).choices
        (closed width modulus bytes).capacity =
      some ⟨vocabulary width, deployedAssembly takes decided⟩ :=
  Catalogue.assembly_of_together (placed takes wide) (together takes decided)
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

/-- The assembly of the deployment, by a function that computes the inverses. -/
private def assemblyBy (inverses : Inverses (ZMod modulus)) : Assembly (vocabulary width) :=
  have together : PlacedUnit.Together [] [QuodLibrary.Transport.placed width 1 lineService,
      QuodLibrary.Arithmetic.placed (ZMod modulus) inverses (presented modulus bytes takes)] :=
    ⟨List.nodup_singleton _, decided.checked, rfl⟩
  ⟨PlacedUnit.library together, PlacedUnit.sampling together,
    [QuodLibrary.Transport.oracle _ (found width) lineService queries]⟩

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
  have inverted : inverses modulus =
      ⟨fun value => value⁻¹, fun value => (Ring.inverse_eq_inv value).symm⟩ :=
    Subsingleton.elim ..
  refine (congrArg (fun computed => (assemblyBy takes decided computed).model) inverted).trans ?_
  have draws : (PlacedUnit.sampling (together takes decided)).primitive =
      (sampling width decided.checked (ZMod modulus)
        (presented modulus bytes takes)).primitive := by
    funext key coin
    by_cases here : key = key% "field"
    · subst here
      rfl
    · change (vocabulary width).coinType key = true at coin
      simp [vocabulary, equal_ratio_line.vocabulary, Vocabulary.coinType, Vocabulary.type?,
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

/-- **The scheme's relation computes** that the third element of the claim is the witness times the
first, and the fourth the witness times the second. -/
theorem computes :
    letI := uniform modulus
    Computes
      (model width decided.checked (ZMod modulus) (presented modulus bytes takes)).interpretation
      SameRatio.linked [] (types := carrier (ZMod modulus)) (claim := claimG) (witness := fieldG)
      fun ((g, h, u, v, ()) : ZMod modulus × ZMod modulus × ZMod modulus × ZMod modulus × Unit)
        (x : ZMod modulus) => u = x * g ∧ v = x * h :=
  let _ := uniform modulus
  ⟨⟨rfl, rfl, rfl, rfl, trivial⟩, rfl, fun (g, h, u, v, ()) x =>
    relates_iff decided.checked (ZMod modulus) (presented modulus bytes takes) g h u v x⟩

end Prime

end

end QuodSchemes.EqualRatioLine
