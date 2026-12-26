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

What the wrapper and the sender in hand take and give is said by a law at types, programs and
naturals that are variables. At types that depend on a natural the kernel computes the same. The
control: with the types of the claim and of the transcript exchanged, the wrapper takes another
claim, and with those of the claim and of the witness exchanged, so does the sender. -/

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

-- What the two take and give, at types that depend on a natural: at every purpose, every program
-- and every naturals.
example (purpose : List UInt8) (naturals : List Nat) (hearing decision : Resolved) :
    parametersAt (lineInstance (lineRoot purpose) 0 1 1 hearing decision 1 counted []) naturals =
      [.bytes, .bounded (Size.eval naturals [] (.parameter 0)), .bytes] :=
  (lineInstance_types (lineRoot purpose) 0 1 1 hearing decision 1 _ _ _ [] naturals).1
example (purpose : List UInt8) (naturals : List Nat) (speaker : Resolved) :
    parametersAt (senderInstance (lineRoot purpose) 0 1 1 speaker 1 2 counted []) naturals =
        [.bytes, .bounded (Size.eval naturals [] (.parameter 0)),
          .sequence (Size.eval naturals [] (.parameter 0)) fun _ => .bool] ∧
      (senderInstance (lineRoot purpose) 0 1 1 speaker 1 2 counted []).signature.result.eval
        naturals [] [] = .bytes :=
  senderInstance_types (lineRoot purpose) 0 1 1 speaker 1 2 _ _ _ [] naturals
-- The kernel computes the same: the size of the claim, and of the witness, is the first natural.
example : [[4], [2], [2, 4]].map (parametersAt (lineInstance (lineRoot [1]) 0 1 1
      (.mk hearing 0 [] [] [] []) (.mk decision 0 [] [] [] []) 1 counted [])) =
    [4, 2, 2].map fun size => [.bytes, .bounded size, .bytes] := by decide +kernel
example : [[4], [2], [2, 4]].map (parametersAt (senderInstance (lineRoot [1]) 0 1 1
      (.mk hearing 0 [] [] [] []) 1 2 counted [])) =
    [4, 2, 2].map fun size => [.bytes, .bounded size, .sequence size fun _ => .bool] := by
  decide +kernel
-- The control: the first type is that of the claim. With the first two exchanged neither takes it.
example : parametersAt (lineInstance (lineRoot [1]) 0 1 1 (.mk hearing 0 [] [] [] [])
      (.mk decision 0 [] [] [] []) 1 [.sequence .bool (.parameter 0), .bounded (.parameter 0),
        .tuple []] []) [4] ≠ [.bytes, .bounded 4, .bytes] := by decide +kernel
example : parametersAt (senderInstance (lineRoot [1]) 0 1 1 (.mk hearing 0 [] [] [] []) 1 2
      [.sequence .bool (.parameter 0), .bounded (.parameter 0), .tuple []] []) [4] ≠
    [.bytes, .bounded 4, .sequence 4 fun _ => .bool] := by decide +kernel

-- The control: the unit at another shape of the seed is not held by this library.
example : (vocabulary 1 1).holds (vocabulary 1 2) = false := by decide +kernel

end QuodLibraryTests.Transport.Law
