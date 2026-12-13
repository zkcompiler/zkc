module

public import QuodLibrary.Hash.Datum
public import Demonstrandum.Statement.Ownership
public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# A random oracle on a claim and a commitment

The input keeps every field element, in order. There is no serialization,
domain tag, byte transcript or concrete hash function in this model.
-/

namespace QuodLibrary.Hash

open Quod.Datum Demonstrandum

@[expose] public section

def entry (carrier : Carriers) : UnitSpec carrier where
  declarations := declarations
  functions := ()

/-- What the challenge is asked at: a claim and a commitment. -/
abbrev Asked (F : Type) := (F × F × F × F) × (F × F)

/-- The values of a node of the challenge, as what it is asked at. -/
def askedAt (F : Type) (values : (F × F × F × F × Unit) × (F × F × Unit) × Unit) : Asked F :=
  ((values.1.1, values.1.2.1, values.1.2.2.1, values.1.2.2.2.1), (values.2.1.1, values.2.1.2.1))

variable {v : Vocabulary} (I : Interpretation v)
  (found : v.operationInScope? challenge.key = some challenge)

local notation "F" => I.carrier (key% "field")

def port : Ideal.Port I [challenge.key] (Asked F) F where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key challenge d ns ts admitted found inside
    subst d
    exact ⟨askedAt F (show (F × F × F × F × Unit) × (F × F × Unit) × Unit from args), rfl⟩

def oracle (instanceName charge : Key) [DecidableEq F] [SampleableType F] : Ideal.Recipe I :=
  .oracle instanceName charge [typed] (port I found)

end

end QuodLibrary.Hash
