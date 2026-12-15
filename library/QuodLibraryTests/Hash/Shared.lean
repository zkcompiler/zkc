module

public import Demonstrandum.Statement.Assembly
public import Demonstrandum.Statement.Games
public import DemonstrandumTests.Support.Unwritten

/-!
# Two independent owners of ports

One operation takes bytes, the other a singleton tuple of bytes. They
may be installed on a common cache or on independent caches.
-/

namespace QuodLibraryTests.Hash.Shared

open Demonstrandum Quod.Datum OracleSpec OracleComp

@[expose] public section

-- Distinct entry points. The second accepts a singleton tuple.
def raw : OperationDecl :=
  ⟨.declared key% "h", ⟨0, []⟩, [.bytes], .bounded (.literal 2)⟩
def grouped : OperationDecl :=
  ⟨.declared key% "k", ⟨0, []⟩, [.tuple [.bytes]], .bounded (.literal 2)⟩

def first : Vocabulary := ⟨[], [], [raw], []⟩
def second : Vocabulary := ⟨[], [], [grouped], []⟩
def whole : Vocabulary := ⟨[], [], [raw, grouped], []⟩

example : first.check = .ok () ∧ second.check = .ok () ∧ whole.check = .ok () := by decide
example : whole.holds first = true ∧ whole.holds second = true := by decide

def firstUnit : UnitData := ⟨⟨key% "direct", 1⟩, first, first⟩
def secondUnit : UnitData := ⟨⟨key% "grouped", 1⟩, second, second⟩

def library : Library whole where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  units := [⟨firstUnit, (), []⟩, ⟨secondUnit, (), []⟩]
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.empty rfl
  supplied := rfl

abbrev I := library.interpretation

def sampling : Sampling I :=
  ⟨fun _ h => absurd h (by simp [Vocabulary.coinType, Vocabulary.type?, whole])⟩

def direct : PortName := ⟨firstUnit.name, raw.key, key% "identity"⟩
def group : PortName := ⟨secondUnit.name, grouped.key, key% "singleton"⟩

def rawPort : Ideal.Port I [raw.key] ByteArray (Fin 2) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key raw d ns ts admitted rfl inside
    subst d
    exact ⟨(show ByteArray × Unit from args).1, rfl⟩

def groupedPort : Ideal.Port I [grouped.key] ByteArray (Fin 2) where
  project op := by
    obtain ⟨⟨d, ns, ts, admitted, args⟩, inside⟩ := op
    have same := declaration_of_key grouped d ns ts admitted rfl inside
    subst d
    exact ⟨(show (ByteArray × Unit) × Unit from args).1.1, rfl⟩

def paired := rawPort.join groupedPort
def dropped : Ideal.Port I [raw.key, grouped.key] ByteArray (Fin 2) :=
  ⟨fun op => ⟨.empty, (paired.project op).property⟩⟩

def one (message : ByteArray) : Operation I := ⟨raw, [], [], rfl, (message, ())⟩
def two (message : ByteArray) : Operation I := ⟨grouped, [], [], rfl, ((message, ()), ())⟩

def cache := key% "shared"
def charge := key% "hash.queries"

def together (port : Ideal.Port I [raw.key, grouped.key] ByteArray (Fin 2)) :
    Assembly whole :=
  ⟨library, sampling, [.oracle cache charge [direct, group] port], []⟩

def separate : Assembly whole :=
  ⟨library, sampling, [.oracle cache charge [direct] rawPort,
    .oracle (key% "other") (key% "other.queries") [group] groupedPort], []⟩

def shared := together paired

-- Run the first request through the public handler used by the game. Run
-- the second through the code interpreter with the state the player left.
def play (m : Model whole) (inside : m.asked.contains raw.key = true)
    (reset : Bool) (x y : ByteArray) : ProbComp (Fin 2 × Except Ending (Fin 2)) := do
  let op : Operation m.interpretation := ⟨raw, [], [], rfl, (x, ())⟩
  let next : Operation m.interpretation := ⟨grouped, [], [], rfl, ((y, ()), ())⟩
  let (a, state) ← ((m.world.narrow m.asked_provided).handler ⟨op, inside⟩).run m.world.initial
  let b ← (Execution.run m.services (perform next)).run' (if reset then m.world.initial else state)
  pure (a, b)

-- Enumerate every uniform branch and retain multiplicity.
def leaves {α : Type} (p : ProbComp α) : List α :=
  OracleComp.construct (C := fun _ => List α) (fun x => [x])
    (fun n _ after => (List.ofFn (fun i : Fin (n + 1) => after i)).flatten) p

def replies (m : Model whole) (inside : m.asked.contains raw.key = true)
    (reset : Bool) (x y : ByteArray) : List (Nat × Nat) :=
  (leaves (play m inside reset x y)).map fun (a, b) => (a.val, match b with
    | .ok bit => bit.val
    | .error _ => 2)

def left := "a".toUTF8
def right := "b".toUTF8

end

end QuodLibraryTests.Hash.Shared
