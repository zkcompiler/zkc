module

import Demonstrandum.Statement.Rule.Answer
import QuodSchemes.RepeatedRound.Spec

/-!
# The inputs and the answers of the repeated round's hash

The deployment of the repeated round has one hash, that of the line, whose one argument is a string
of bytes. So the law of the rule (`Demonstrandum.HashRule`) holds of it with no premise on the
formats of the library: what the hash of the line is asked at begins no other input. The function
that the deployment names is known, and the hash of every line has an answer.
-/

namespace QuodSchemesTests.RepeatedRound.Rule

open Quod.Datum Demonstrandum QuodSchemes.RepeatedRound

/-- **What the hash of the line is asked at begins no other input** of the scheme's deployment. -/
theorem prefixFree {one other : UnitUse} (placed : one ∈ Rounds.choices.all)
    (placed' : other ∈ Rounds.choices.all) {left right : Operation library.interpretation}
    (line : left.declaration = QuodLibrary.Transport.hash 1 1) {first second : List UInt8}
    (here : HashRule.input library.interpretation one left = some first)
    (there : HashRule.input library.interpretation other right = some second)
    (begins : first <+: second) : one = other ∧ left = right :=
  HashRule.eq_of_prefix_of_ordered (by decide +kernel) placed placed' (fun type inside _ => by
    obtain ⟨declaration, naturals, types, admitted, arguments⟩ := left
    obtain rfl : declaration = _ := line
    obtain rfl : type = .bytes := List.mem_singleton.mp inside
    exact fun bytes bytes' same => ByteArray.ext (Array.toList_inj.mp
      (Bytes.bytes_readsBack.injective same))) here there begins

/-- **The hash of every line has an answer** in the scheme's deployment. -/
theorem answered (operation : Operation library.interpretation)
    (line : operation.declaration = QuodLibrary.Transport.hash 1 1) :
    ∃ value, HashRule.answer library.interpretation lineUse operation = some value :=
  (HashRule.exists_answer_iff _ lineUse operation).mpr (by
    obtain ⟨declaration, naturals, types, admitted, arguments⟩ := operation
    obtain rfl : declaration = _ := line
    rfl)

end QuodSchemesTests.RepeatedRound.Rule
