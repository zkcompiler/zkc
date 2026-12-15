module

public import Quod.Description.Linked
public import Demonstrandum.Semantics.Spec.Run
public import Demonstrandum.Semantics.Schedule
public import Demonstrandum.Semantics.Spec.Eval

/-!
# Joining two groups of roles

Use the three checked programs of one instance. Compare the run in which the first
group asks the second with the program of their union. Restrict the address layout
to distinct addresses. A schedule is a separate proof obligation. Neither checking
the programs nor observing that some successful runs agree supplies one.
-/

namespace Demonstrandum

@[expose] public section

open Quod.Datum OracleSpec

variable {v : Vocabulary}

/-- A fixed partition, installation and input. All three programs receive the
same ordinary naturals and the same address for each formal role. Roles outside
both groups are allowed. Their private inputs do not enter any program. -/
structure JointRun (I : Interpretation v) where
  protocol : ResolvedDescription
  checked : protocol.checked v = true
  left : List Nat
  right : List Nat
  disjoint : ∀ i ∈ left, i ∉ right
  first : Resolved
  second : Resolved
  joint : Resolved
  atFirst : protocol.program? v (.live left) = some first
  atSecond : protocol.program? v (.live right) = some second
  atJoint : protocol.program? v (.live (left ++ right)) = some joint
  sizes : List Nat
  count : sizes.length = protocol.contract.decision.naturals
  addresses : List Nat
  layout : addresses.length = protocol.source.signature.roles.length
  distinct : addresses.Nodup
  claim : Val I.carrier
  witnesses : List (Val I.carrier)
  arity : witnesses.length = protocol.source.signature.roles.length

namespace JointRun

variable {I : Interpretation v} (run : JointRun I)

abbrev Value (I : Interpretation v) := Val I.carrier

/-- Keep entries in formal order. Repeated selectors do not duplicate entries. -/
def keep {α : Type} (group : List Nat) (entries : List α) : List α :=
  (entries.zipIdx.filter fun (_, i) => group.contains i).map Prod.fst

def separate : Process I (Value I × Value I) :=
  link (keep run.left run.addresses) (keep run.right run.addresses)
    (meaning I run.first (run.sizes ++ run.addresses)
      (run.claim :: keep run.left run.witnesses))
    (meaning I run.second (run.sizes ++ run.addresses)
      (run.claim :: keep run.right run.witnesses))

def together : Process I (Value I) :=
  meaning I run.joint (run.sizes ++ run.addresses)
    (run.claim :: keep (run.left ++ run.right) run.witnesses)

/-- There is one private result per formal position. Entries outside the union are
unobserved. Even two roles with the same result type keep different positions. -/
def result (group : List Nat) (wire output : Value I) (fields : List (Value I)) : Value I :=
  .tuple [wire, output, .tuple (keep group fields)]

def Common (pair : Value I × Value I) (one : Value I) : Prop :=
  ∃ wire output fields, List.length fields = run.protocol.source.signature.roles.length ∧
    pair.1 = result run.left wire output fields ∧
    pair.2 = result run.right wire output fields ∧
    one = result (run.left ++ run.right) wire output fields

variable {Label γ : Type} {label : Ending → Label}
  {allowed : Operation I → Operation I → Prop}
  {m : Type → Type} [Monad m] [LawfulMonad m] (world : QueryImpl (operations I) m)

/-- Use a schedule for this direction of the link. The world must justify its
exchanges and the two continuations must agree on the corresponding fields.
The failure continuation sees precisely the chosen label. -/
theorem compare (law : ∀ a b, allowed a b → Schedule.Commutes world a b)
    (steps : Schedule allowed label run.Common run.separate run.together)
    (apart : Value I × Value I → m γ) (combined : Value I → m γ) (fail : Label → m γ)
    (agree : ∀ wire output fields, List.length fields = run.protocol.source.signature.roles.length →
      apart (result run.left wire output fields, result run.right wire output fields) =
        combined (result (run.left ++ run.right) wire output fields)) :
    Schedule.observe world label run.separate apart fail =
      Schedule.observe world label run.together combined fail := by
  apply Schedule.observe_eq world law steps
  rintro ⟨x, y⟩ z ⟨wire, out, fields, size, hx, hy, hz⟩
  change x = _ at hx
  change y = _ at hy
  rw [hx, hy, hz]
  exact agree wire out fields size

/-- Read the public record only on success. -/
def publicPart : Value I → Option (Value I × Value I)
  | .tuple [wire, output, .tuple _] => some (wire, output)
  | _ => none

/-- Either side can supply the public observation, even to a continuation that
runs the decision. The comparison does not require that decision to succeed. -/
theorem compare_public (law : ∀ a b, allowed a b → Schedule.Commutes world a b)
    (steps : Schedule allowed label run.Common run.separate run.together)
    (read : Option (Value I × Value I) → m γ) (fail : Label → m γ) :
    Schedule.observe world label run.separate (fun pair => read (publicPart pair.1)) fail =
      Schedule.observe world label run.together (fun one => read (publicPart one)) fail ∧
    Schedule.observe world label run.separate (fun pair => read (publicPart pair.2)) fail =
      Schedule.observe world label run.together (fun one => read (publicPart one)) fail := by
  constructor <;> apply run.compare world law steps <;> intros <;> rfl

end JointRun

end

end Demonstrandum
