module

public import QuodLibrary.MessageHash.Datum
public import Demonstrandum.Statement.Ownership
public import Demonstrandum.Statement.Ideal.RandomOracle

/-!
# A random oracle on a commitment and a message

The input keeps the group element and the bytes of the message, in order. There is no
serialization, domain tag or concrete hash function in this model.
-/

namespace QuodLibrary.MessageHash

open Quod.Datum Demonstrandum

@[expose] public section

def entry (carrier : Carriers) : UnitSpec carrier where
  declarations := declarations
  functions := ()

/-- What the challenge is asked at: a group element and a message. -/
abbrev Asked (G : Type) := G × ByteArray

variable {v : Vocabulary} (I : Interpretation v)
  (found : v.operationInScope? challenge.key = some challenge)

abbrev Element := I.carrier (key% "group")
abbrev Scalar := I.carrier (key% "field")

def port : Ideal.Port I [challenge.key] (Asked (Element I)) (Scalar I) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key challenge d ns ts admitted found inside
    subst d
    exact ⟨(args.1, args.2.1), rfl⟩

def oracle (instanceName charge : Key) [DecidableEq (Element I)] [SampleableType (Scalar I)] :
    Ideal.Recipe I :=
  .oracle instanceName charge [typed] (port I found)

end

end QuodLibrary.MessageHash
