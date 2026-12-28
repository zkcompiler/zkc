module

public import DemonstrandumTests.Text.Protocols
import Demonstrandum.Semantics.Loops
import Demonstrandum.Semantics.Types.Size
import QuodTests.Support.TextLines

/-!
# The programs of the text with each form of a protocol

What projection writes for the sides of each protocol of the text does what the text says they do:
the roles beside the verifier together, and where there are two also each of them alone, all roles
together, the public verifiers, and the decision. The verifier of `Answers` has a value of its own
and says one. So there is no code of a verifier that only hears, and the line is of what it does.
`Alone` has public verifiers alone, and what the other roles do is there the program of nobody. One
of the two has a line of its own, in which it draws one coin and hears the other.
-/

namespace DemonstrandumTests.Text.Protocols

open Demonstrandum.Text QuodTests.Frontend
open Forms (records)

/-- **The programs do what the text says**, in each form of a protocol and at all static
naturals. -/
theorem code_as_said : Says Printed.protocols.vocabulary records characters lines := by
  text_says

/-- Each line has arguments where its naturals are ones. -/
theorem each_has_arguments : code_as_said.withoutArguments 1 = [] := by kernel_rfl

end DemonstrandumTests.Text.Protocols
