module

public import Demonstrandum.Semantics.Checked.HandleOrigin
public import Demonstrandum.Semantics.Checked.EffectBound
public import Demonstrandum.Bridge.Program.Reading
public import Demonstrandum.Bridge.World.Store

/-!
# A query of a kind of oracle message

A label and a position are located in a table where its entry there has the label (`Located`). A
query of a kind asks at the label and the position of the handle that it is given, so where the
arguments hold permitted names only it asks at a permitted one (`uses`), and its answer is data
(`queryData`), as the reply of every operation is whose declaration says so (`replyData`).
-/

namespace Demonstrandum.Provenance

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- The entry of a table at a position has a label. -/
def Located {H : OracleLabel → Type} (t : Handles OracleLabel H) (l : OracleLabel) (n : Nat) :
    Prop :=
  ∃ payload, t[n]? = some ⟨l, payload⟩

variable {v : Vocabulary} {I : Interpretation v} {idk : Key}

/-- A data-only reply stays data at every admitted static application. -/
theorem replyData (op : Operation I)
    (checked : op.declaration.reply.isData
      (fun i => (op.declaration.statics.types[i]?.map (·.isData)).getD false) = true) :
    op.reply.isData = true :=
  Operation.data_ground op checked

/-- The answer of a query of a kind is data. -/
theorem queryData (op : Operation I) (query : op.declaration.key = .ofKind idk .query) :
    GroundTy.isData op.reply = true := by
  obtain ⟨kind, found, decl⟩ := op.declared_kind query
  have ok := I.kind_isData found
  simp only [KindDecl.isData, Bool.and_eq_true] at ok
  apply replyData
  rw [decl]
  exact ok.2

/-- A query of a kind whose arguments hold permitted names only asks at a permitted name. -/
theorem uses {P : OracleLabel → Nat → Prop} {op : Operation I}
    (ok : Knows P (encodeAll I.carrier _ op.arguments))
    (query : op.declaration.key = .ofKind idk .query) :
    ∃ request, op.query? = some request ∧ P request.1 request.2.1 := by
  obtain ⟨_, num, index, encoded⟩ := op.query_shape query
  rw [encoded] at ok
  exact ⟨_, op.query_of_arguments query num index encoded, ok.1⟩

end

end Demonstrandum.Provenance
