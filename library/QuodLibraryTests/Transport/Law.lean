module

import QuodLibrary.Transport.Line
import QuodLibrary.Transport.Sender
import QuodLibraryTests.Transport.Spec
import QuodLibraryTests.Transport.Programs
import Demonstrandum.Semantics.Plain

/-! The law of the line package at the library of the unit alone: what an installation gives,
the reader simulating the package at every root and input, and the wrapper's equation at a
hearing program and a decision. The steps and the runs are checked at concrete states and proofs
in `QuodLibraryTests.Transport.Run`. The control: the library of the unit at one shape of the
seed holds no unit of another shape, so there is no installation of that one.

What the wrapper and the sender in hand take and give is said by a law at types that are variables,
at the naturals of the instance. The control: at a natural more the claim has another type. -/

namespace QuodLibraryTests.Transport.Law

open Demonstrandum Quod.Datum QuodLibrary.Transport
open QuodLibraryTests.Transport.Programs (heardType hearing decision root)

abbrev W := QuodLibraryTests.Transport.Spec.wide.interpretation

theorem valid :
    Ownership.valid (vocabulary 1 1) QuodLibraryTests.Transport.Spec.wide.declarations = true := by
  decide +kernel

/-- The installation of the unit in the library of the unit alone. -/
theorem install : LineInstallation W 1 1 :=
  ⟨by decide +kernel, by decide +kernel,
    lineFunctions_of_supplied _ valid _ (List.mem_singleton_self _)⟩

-- The functions through the interpretation: the unit's as the installation gives them, and the
-- core's equality of bytes by its law at every interpretation.
example : W.apply Core.dataEq.key ⟨[], [fun _ => .bytes]⟩ [.bytes ⟨#[1]⟩, .bytes ⟨#[1]⟩] =
    .ok (.bool true) :=
  (W.apply_dataEq_bytes [] [] [] _ _).trans rfl
example : W.apply chunked.key ⟨[], []⟩ [.bytes ⟨#[1, 7, 0]⟩] = .ok (.bool true) :=
  (install.functions.chunked _).trans rfl

-- The law of the package: at every root and input, the reader simulates the package.
example (root input : List UInt8) : ∃ handler, lineHandler W 1 1 0 = .ok handler ∧
    Simulates (underPackage W handler) (lineTheory W 0 install.admitted root input)
      (fun state => (packageState W 1 1 root input state, [])) := by
  obtain ⟨handler, installed⟩ := install.installed 0
  exact ⟨handler, installed, lineSimulates install installed root input⟩

/-- Three types of which the first two depend on a natural: the naturals below it, and its many
Booleans. -/
def counted : List Ty :=
  [.bounded (.parameter 0), .sequence .bool (.parameter 0), .tuple []]

-- The wrapper's equation at the program and the decision of the tests, at every tag, claim
-- and proof.
example (arguments : ElAll W.carrier [.bytes, .bool, .bytes]) :
    meaning W (lineInstance root 0 1 1 (.mk hearing 0 [] [] [] []) (.mk decision 0 [] [] [] [])
        0 [.bool, heardType, Core.unit] []) [] (encodeAll W.carrier _ arguments) =
      lineProcess W 0 install.admitted root.data.toList
        (lineInput W 0 [] .bool arguments.1 arguments.2.1)
        (meaning W (.mk hearing 0 [] [] [] []) [] [encode W.carrier .bool arguments.2.1])
        (fun transcript => meaning W (.mk decision 0 [] [] [] []) []
          [encode W.carrier .bool arguments.2.1, transcript])
        arguments.2.2.1.data.toList :=
  lineInstance_process install root 0 _ _ [] .bool heardType Core.unit [] .bool rfl arguments

-- What the two take and give, at types that depend on a natural: at every natural and purpose.
example (purpose : List UInt8) (count : Nat) (hearing decision : Resolved) :
    parametersAt (lineInstance (lineRoot purpose) 0 1 1 hearing decision 1 counted []) [count] =
      [.bytes, .bounded (Size.eval [count] [] (.parameter 0)), .bytes] :=
  (lineInstance_types (lineRoot purpose) 0 1 1 hearing decision [count] _ _ _ []).1
example (purpose : List UInt8) (count : Nat) (speaker : Resolved) :
    (senderInstance (lineRoot purpose) 0 1 1 speaker 1 2 counted []).signature.result.eval [count]
      [] [] = .bytes :=
  (senderInstance_types (lineRoot purpose) 0 1 1 speaker [count] 2 _ _ _ []).2
example (purpose : List UInt8) (count : Nat) (speaker : Resolved) :
    parametersAt (senderInstance (lineRoot purpose) 0 1 1 speaker 1 2 counted []) [count] =
      [.bytes, .bounded (Size.eval [count] [] (.parameter 0)),
        .sequence (Size.eval [count] [] (.parameter 0)) fun _ => .bool] :=
  (senderInstance_types (lineRoot purpose) 0 1 1 speaker [count] 2 _ _ _ []).1
-- The control: the kernel computes what the two take at the natural four, and at two naturals,
-- where the claim and the witness are others: the law is at as many naturals as the instance has.
example : [[4], [2, 4]].map (parametersAt (lineInstance (lineRoot [1]) 0 1 1
      (.mk hearing 0 [] [] [] []) (.mk decision 0 [] [] [] []) 1 counted [])) =
    [[.bytes, .bounded 4, .bytes], [.bytes, .bounded 2, .bytes]] := by decide +kernel
example : [[4], [2, 4]].map (parametersAt (senderInstance (lineRoot [1]) 0 1 1
      (.mk hearing 0 [] [] [] []) 1 2 counted [])) =
    [[.bytes, .bounded 4, .sequence 4 fun _ => .bool],
      [.bytes, .bounded 2, .sequence 2 fun _ => .bool]] := by decide +kernel

-- The control: the unit at another shape of the seed is not held by this library.
example : (vocabulary 1 1).holds (vocabulary 1 2) = false := by decide +kernel

end QuodLibraryTests.Transport.Law
