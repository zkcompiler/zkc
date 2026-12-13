module

public import Demonstrandum.Statement.World

/-!
# Public transmissions, coins and private samples
-/

namespace Demonstrandum

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {vocabulary : Vocabulary}

/-! ## Drawing -/

/-- Uniform draws from the primitive coin types of a vocabulary. -/
structure Sampling (I : Interpretation vocabulary) where
  primitive : (key : Key) → vocabulary.coinType key = true → SampleableType (I.carrier key)

mutual

/-- A value of a coin type, drawn. -/
def Sampling.draw {I : Interpretation vocabulary} (sampling : Sampling I) :
    (type : GroundTy) → type.isCoin vocabulary.coinType = true → ProbComp (El I.carrier type)
  | .bool, _ => ($ᵗ Bool : ProbComp Bool)
  | .bounded 0, positive => absurd positive (by simp [GroundTy.isCoin])
  | .bounded (bound + 1), _ => ($[0..bound] : ProbComp (Fin (bound + 1)))
  | .primitive key, declared =>
    letI := sampling.primitive key declared
    ($ᵗ I.carrier key : ProbComp (I.carrier key))
  | .sequence length item, all =>
    collect length fun position =>
      sampling.draw (item position) (everyPosition_eq_true.mp all position)
  | .tuple items, all => sampling.drawAll items all
  | .nat, coin | .bytes, coin | .variant _, coin | .handle _ _ _, coin =>
    absurd coin (by simp [GroundTy.isCoin])
termination_by structural type => type

/-- A value of each coin type of a list, drawn. -/
def Sampling.drawAll {I : Interpretation vocabulary} (sampling : Sampling I) :
    (types : List GroundTy) → GroundTy.isCoinAll vocabulary.coinType types = true →
      ProbComp (ElAll I.carrier types)
  | [], _ => pure ()
  | type :: rest, all => do
    let first ← sampling.draw type (Bool.and_eq_true_iff.mp all).1
    let others ← sampling.drawAll rest (Bool.and_eq_true_iff.mp all).2
    return (first, others)
termination_by structural types => types

end

/-- The one type of an operation whose only static parameter is a coin type. -/
abbrev coinOf (types : List GroundTy) : GroundTy :=
  ((types.map fun type (_ : List Nat) => type).getD 0 fun _ => .tuple []) []

/-- The type of a node of such an operation is a coin type: the node is admitted. -/
theorem isCoin_coinOf (declaration : OperationDecl) (naturals : List Nat) (types : List GroundTy)
    (one : declaration.statics.types = [.coin])
    (admitted : admits vocabulary declaration naturals types = true) :
    GroundTy.isCoin vocabulary.coinType (coinOf types) = true := by
  simp only [admits, Bool.and_eq_true, one] at admitted
  have coin := admitted.1.2
  cases types with
  | nil => simp [admitsTypes] at coin
  | cons type rest =>
    cases rest with
    | nil =>
      simp only [admitsTypes, ofClass, Bool.and_true, Bool.and_eq_true] at coin
      exact coin.2
    | cons _ _ => simp [admitsTypes] at coin

/-- The world of an operation that is answered by a draw from its one type, a coin type. -/
def Sampling.drawn {I : Interpretation vocabulary} (sampling : Sampling I)
    (declaration : OperationDecl) (one : declaration.statics.types = [.coin])
    (reply : declaration.reply = Core.T)
    (found : vocabulary.operationInScope? declaration.key = some declaration) :
    World I [declaration.key] where
  State := Unit
  initial := ()
  handler := ⟨fun operation => by
    obtain ⟨⟨actual, naturals, types, admitted, _⟩, inside⟩ := operation
    have same := declaration_of_key declaration actual naturals types admitted found inside
    subst same
    show StateT Unit ProbComp
      (El I.carrier ((Statics.ofTypes naturals types).ground actual.reply))
    rw [reply]
    exact liftM (sampling.draw (coinOf types) (isCoin_coinOf actual naturals types one admitted))⟩

/-- The world of the verifier's coins: each is drawn from its type. -/
def Sampling.coins {I : Interpretation vocabulary} (sampling : Sampling I) :
    World I [Core.coin.key] :=
  sampling.drawn Core.coin rfl rfl rfl

/-- The world of a role's private samples. -/
def Sampling.samples {I : Interpretation vocabulary} (sampling : Sampling I) :
    World I [Core.sample.key] :=
  sampling.drawn Core.sample rfl rfl rfl

/-! ## The wire -/

/-- The world of the wire: what a role says in public is on the public transcript, and its
operation has no other answer. The state is what was said, in order, in the universal form.
A run of all the roles of an interaction still performs what they say in public, once each;
this world is what closes those nodes. A coin is the verifier's draw and an oracle message
is its store's: they are other worlds. -/
def World.wire (I : Interpretation vocabulary) : World I [Core.send.key] where
  State := List (Val I.carrier)
  initial := []
  handler := ⟨fun operation => by
    obtain ⟨⟨actual, naturals, types, admitted, arguments⟩, inside⟩ := operation
    have same := declaration_of_key Core.send actual naturals types admitted rfl inside
    subst same
    exact StateT.mk fun said =>
      pure ((), said ++ (encodeAll I.carrier _ arguments).head?.toList)⟩

end

end Demonstrandum
