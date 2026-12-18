module

public import Demonstrandum.Bridge.Program.Reading
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# A uniform sampler of every coin type

The theory draws the coins of a block uniformly, each at its own type, and asks for a sampler
of every coin type (`SampleableType`). A coin type of a vocabulary is a Boolean, a natural
below a positive bound, a primitive coin type, or a sequence or a tuple of coin types
(`GroundTy.isCoin`). A model's sampling holds a sampler of each primitive coin type
(`Sampling`); the sampler of every coin type is made from those here, by recursion on the
type, from the samplers of the probability library: a Boolean and a bounded natural have
their own, a tuple is a pair of its first item and the rest, and a sequence, whose items may
be of different types, is a function of its positions, drawn as its first item and the
function of the positions after it (`finPiSampleable`).

A sampler of the class draws uniformly whatever it is built from, so what it gives each value
is fixed by the type. Whether the draw of a model's sampling (`Sampling.draw`) is this
sampler is not stated here.

SKELETON: real.
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

/-- The uniform sampler of a function of the positions below a length, each with a type of its
own, from a sampler of each type: at no position the one function, and at one position more
the value at the first position and the function of the positions after it. -/
@[instance_reducible] def finPiSampleable : (length : Nat) → (item : Fin length → Type) →
    ((position : Fin length) → SampleableType (item position)) →
      SampleableType ((position : Fin length) → item position)
  | 0, _, _ => inferInstance
  | length + 1, item, each =>
    letI := each 0
    letI := finPiSampleable length (fun position => item position.succ)
      fun position => each position.succ
    SampleableType.ofEquiv (Fin.consEquiv item)

variable {vocabulary : Vocabulary} {I : Interpretation vocabulary}

mutual

/-- The uniform sampler of a coin type, from the samplers of the primitive coin types that a
sampling holds. -/
@[instance_reducible] def Sampling.uniformAt (sampling : Sampling I) :
    (type : GroundTy) → type.isCoin vocabulary.coinType = true →
      SampleableType (El I.carrier type)
  | .bool, _ => (inferInstance : SampleableType Bool)
  | .bounded 0, positive => absurd positive (by simp [GroundTy.isCoin])
  | .bounded (bound + 1), _ => SampleableType.Fin bound
  | .primitive key, declared => sampling.primitive key declared
  | .sequence length item, all =>
    finPiSampleable length (fun position => El I.carrier (item position)) fun position =>
      sampling.uniformAt (item position) (everyPosition_eq_true.mp all position)
  | .tuple items, all => sampling.uniformAll items all
  | .nat, coin | .bytes, coin | .variant _, coin | .handle _ _ _, coin =>
    absurd coin (by simp [GroundTy.isCoin])
termination_by structural type => type

/-- The uniform sampler of the values of a tuple of coin types: the first item and the rest,
each drawn uniformly. -/
@[instance_reducible] def Sampling.uniformAll (sampling : Sampling I) :
    (types : List GroundTy) → GroundTy.isCoinAll vocabulary.coinType types = true →
      SampleableType (ElAll I.carrier types)
  | [], _ => (inferInstance : SampleableType Unit)
  | type :: rest, all =>
    letI := sampling.uniformAt type (Bool.and_eq_true_iff.mp all).1
    letI := sampling.uniformAll rest (Bool.and_eq_true_iff.mp all).2
    (inferInstance : SampleableType (El I.carrier type × ElAll I.carrier rest))
termination_by structural types => types

end

/-- The uniform sampler of every coin type of an interpretation, from a sampling of its
primitive coin types: the instance that the theory's draws of coins ask for. -/
@[instance_reducible] def Sampling.uniform (sampling : Sampling I)
    (type : CoinTypeOf vocabulary) : SampleableType (CoinOf I type) :=
  sampling.uniformAt type.val type.property

end

end Demonstrandum
