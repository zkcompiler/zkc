module

public import Demonstrandum.Statement.Model

/-!
# A typed random oracle

A port supplies an input and a proof that the answer type matches. The
implementation always makes one query. Joining ports before installation
shares the cache. Installing two services gives them independent caches.
-/

namespace Demonstrandum.Ideal

open Quod.Datum OracleSpec OracleComp

@[expose] public section

variable {v : Vocabulary} {I : Interpretation v} {keys : List OperationKey} {X Y : Type}

structure Port (I : Interpretation v) (keys : List OperationKey) (X Y : Type) where
  project : (op : {o : Operation I // within keys o = true}) →
    { _input : X // Y = El I.carrier op.val.reply }

/-- Dispatch at the operation key before asking the shared oracle.
The installation check ensures the ports have disjoint domains. -/
def Port.join {left right : List OperationKey} (a : Port I left X Y) (b : Port I right X Y) :
    Port I (left ++ right) X Y where
  project op :=
    if inside : within left op.val = true then a.project ⟨op.val, inside⟩
    else b.project ⟨op.val, by
      have either := op.property
      rw [within, List.contains_append, Bool.or_eq_true] at either
      exact either.resolve_left inside⟩

def Port.lens (port : Port I keys X Y) : Lens I keys where
  Index := X
  typed := X →ₒ Y
  ask := ⟨fun op =>
    let input := port.project op
    cast input.property <$> (liftM ((X →ₒ Y).query input.val) : OracleComp (X →ₒ Y) Y)⟩

variable [DecidableEq X] [SampleableType Y]

def Port.world (port : Port I keys X Y) : World I keys :=
  port.lens.world ∅ (X →ₒ Y).randomOracle

def randomOracle (service : ServiceName) (port : Port I service.operations X Y) : Ideal I :=
  ⟨service, port.world⟩

/-- What an assembly installs as a service: a random oracle, with the name of its state, the class
that its requests are charged to, its ports, and what each operation asks it at. A service of
another kind is another case. -/
inductive Recipe (I : Interpretation v) where
  | oracle (instanceName charge : Key) (ports : List PortName)
      {X Y : Type} [DecidableEq X] [SampleableType Y]
      (projection : Port I (ports.map (·.operation)) X Y)

/-- No two operations of a service ask its random function at one input. -/
def Recipe.Apart : Recipe I → Prop
  | @Recipe.oracle _ _ _ _ _ _ _ _ _ projection => ∀ first second,
      (projection.project first).val = (projection.project second).val → first = second

def Recipe.install : Recipe I → Ideal I
  | @Recipe.oracle _ _ instanceName charge ports X Y eq draw projection =>
    letI : DecidableEq X := eq
    letI : SampleableType Y := draw
    randomOracle ⟨instanceName, charge, ports⟩ projection

end

end Demonstrandum.Ideal
