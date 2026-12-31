module

import DemonstrandumTests.Support.RestsOn
import DemonstrandumTests.Support.Catalogue
import DemonstrandumTests.Support.Hidden
meta import DemonstrandumTests.Support.TermDigest

/-!
# The digest of a unit's meaning, compared with its record

`#meanings_recorded` takes a catalogue whose record has the digest of the meaning beside it, and
refuses the same record with another meaning beside it. The two meanings declare the same, so the
kernel takes both units, and the command alone sees the difference. It sees a numeral and a key in
full, and refuses a meaning that its digest would not cover.

The digest is that of `DemonstrandumTests.Support.TermDigest`, which `#hole_statements` reports too.
Its controls are here: at the terms and at what a declaration says (`digestOver`), at the statements
of declarations (`#stated_apart`), and at a statement in the same words over another declaration
(`#variants_apart`). `#language_recorded` reports the same digest of what is under a declaration in
the language and the semantics. `#shared_programs` reports the programs of the libraries that a
statement shares with what something is made of, and `#places_of_code` the places of the types that
a statement is stated over at which a program can stand.
-/

namespace DemonstrandumTests.Statement.Catalogue

open Demonstrandum Quod.Datum DemonstrandumTests.Support.Catalogue
open DemonstrandumTests.Support.TermDigest (Declared Says digestOver)
open Lean (Expr Level Name mkApp2 mkConst mkRawNatLit mkStrLit)

#meanings_recorded right

/--
error: changed: recorded 0x2594cfc47da9a4480d0759abe5d3351ff5fc9e5f43c80d8353941a8b70d9ddf5,
and its meaning has 0x922694df5e79e5e581ca4116ed0192c84c4e36523f0c740fb09d1c3ccec52644
-/
#guard_msgs (whitespace := lax) in
#meanings_recorded wrong

/-! Two numerals that differ by `2 ^ 64`, and two keys that differ before their last eight bytes,
are told apart where nothing else differs. -/

#meanings_recorded firsts

/-- error: far: recorded 0x586907c3cfe0d912 -/
#guard_msgs (substring := true) in
#meanings_recorded justFar

/-- error: zone: recorded 0x0924fcd0856a1fc4 -/
#guard_msgs (substring := true) in
#meanings_recorded justZone

/-! The number of a record is compared in full: one that agrees with the digest in its last eight
bytes alone is refused. -/

/-- error: high: recorded 0x -/
#guard_msgs (substring := true) in
#meanings_recorded justHigh

/-! A meaning is refused where a declaration under it shows no body here, is of a library that the
digest does not cover, or is of the module of the command. -/

/--
error: overUnseen: no body is seen here of [DemonstrandumTests.Support.Catalogue.single].
A module sees the bodies of another that it opens with `import all`, and no module that of an opaque
definition.
-/
#guard_msgs (whitespace := lax) in
#meanings_recorded unseen

/--
error: overTests: QuodTests.Deployment.byteVocabulary is of QuodTests.Support.Deployment,
which the digest does not cover
-/
#guard_msgs (whitespace := lax) in
#meanings_recorded uncovered

/-- Whether a capacity is one. -/
public def one (capacity : Nat) : Bool := capacity == 1

def overHere : CatalogueUnit := guarded 0 fun _ capacity => one capacity
def ofHere : Demonstrandum.Catalogue := [overHere]

/--
error: overHere: DemonstrandumTests.Statement.Catalogue.one is of this module,
and a meaning is read from another
-/
#guard_msgs (whitespace := lax) in
#meanings_recorded ofHere

/-- error: overLevel: a universe level is not determined -/
#guard_msgs in
#meanings_recorded undetermined

/-! So is a catalogue with no unit, and one of which the module of the command does not see every
unit, how a unit is made, or the number in its record. -/

/-- error: no list of units -/
#guard_msgs in
#meanings_recorded empty

/-- error: no list of units -/
#guard_msgs in
#meanings_recorded partly

/-- error: no unit of a catalogue: shut -/
#guard_msgs in
#meanings_recorded closed

/-- has no numeral as the digest of its meaning -/
#guard_msgs (substring := true) in
#meanings_recorded unnumbered

/-! The number of the language is reported with a digest of the declarations under the given ones,
one here, and what a declaration of the tests names is found through it. A declaration whose body
is not seen is refused, and so is an unknown one. -/

/--
info: language 0: 0x14da77add4542b28a54b69152fe2f6f01476e534ff3646db124db21208d022ad,
over 1 declarations
-/
#guard_msgs (whitespace := lax) in
#language_recorded languageVersion

/--
info: language 0: 0x14da77add4542b28a54b69152fe2f6f01476e534ff3646db124db21208d022ad,
over 1 declarations
-/
#guard_msgs (whitespace := lax) in
#language_recorded ofLanguage

/--
error: the language: no body is seen here of [Quod.Datum.Sha256.hash].
A module sees the bodies of another that it opens with `import all`, and no module that of an opaque
definition.
-/
#guard_msgs (whitespace := lax) in
#language_recorded Sha256.hash

/-- error: Unknown constant `nowhere` -/
#guard_msgs in
#language_recorded nowhere

/-! ## The digest of terms -/

/-- The digest of a term with declarations, none where the term is not closed. -/
meta def digest (stated : Expr) (over : List Declared := []) : Option DigestNumber :=
  (digestOver [] stated over).toOption

-- The bytes of the numeral 5 with no declaration are the text `terms of Lean` with its length, a
-- record of the kind 15 that holds 5, and the last record, of the kind 24, that says the place of
-- the first and two empty lists. Their SHA-256, computed by another program.
#guard (digest (mkRawNatLit 5)).map (·.hex) ==
  some "64e40ae38aba7a3177124eef31833c4570d923695e0d7546deb3ce283426ed4d"

/-- Whether no two of some digests are equal. -/
meta def distinct (digests : List (Option DigestNumber)) : Bool :=
  digests.all (·.isSome) && digests.eraseDups.length == digests.length

/-- Whether two terms are told apart, alone and as the parts of one term. -/
meta def apart (one other : Expr) : Bool :=
  let both (left right : Expr) := mkApp2 (mkConst `f) left right
  distinct ([one, other, both one one, both one other, both other one, both other other].map digest)

meta def u : Level := .param `u
meta def v : Level := .param `v
meta def nat : Expr := mkConst `Nat
meta def five : Expr := mkRawNatLit 5

/-! Each kind of a name, a level and a term, at each thing that it holds. -/

#guard apart (mkConst `a) (mkConst `b)
#guard apart (mkConst `a.b) (mkConst `c.b)
#guard apart (mkConst (.num `a 5)) (mkConst (.num `a (5 + 2 ^ 64)))
#guard apart (mkConst (.num `a 5)) (mkConst (.num `b 5))
#guard apart (.sort .zero) (.sort (.succ .zero))
#guard apart (.sort (.succ u)) (.sort (.succ v))
#guard apart (.sort (.max u v)) (.sort (.imax u v))
#guard apart (.sort (.max u u)) (.sort (.max u v))
#guard apart (.sort (.max u u)) (.sort (.max v u))
#guard apart (.sort (.imax u u)) (.sort (.imax u v))
#guard apart (.sort (.imax u u)) (.sort (.imax v u))
#guard apart (.bvar 0) (.bvar 1)
#guard apart (.const `a [u, v]) (.const `a [v, u])
#guard apart (.const `a [u]) (.const `a [])
#guard apart (.app nat five) (.app five nat)
#guard apart (.lam `x nat five .default) (.forallE `x nat five .default)
#guard apart (.lam `x nat five .default) (.lam `x five five .default)
#guard apart (.lam `x nat five .default) (.lam `x nat nat .default)
#guard apart (.forallE `x nat five .default) (.forallE `x five five .default)
#guard apart (.forallE `x nat five .default) (.forallE `x nat nat .default)
#guard apart (.letE `x nat five five false) (.letE `x five five five false)
#guard apart (.letE `x nat five five false) (.letE `x nat nat five false)
#guard apart (.letE `x nat five five false) (.letE `x nat five nat false)
#guard apart five (mkRawNatLit (5 + 2 ^ 64))
#guard apart (mkStrLit "a") (mkStrLit "b")
#guard apart (.proj `a 0 five) (.proj `b 0 five)
#guard apart (.proj `a 0 five) (.proj `a 1 five)
#guard apart (.proj `a 0 five) (.proj `a 0 nat)

/-! What a declaration says beside the same term: the six kinds, and what each holds. -/

/-- The digest of the constant `a` with one declaration of it. -/
meta def declared (said : Says) (levels : List Name := []) : Option DigestNumber :=
  digest (mkConst `a) [⟨`a, levels, said⟩]

#guard distinct ([.definition nat five, .proof nat, .inductiveType nat 0 [], .constructor nat,
  .recursor nat, .unseen nat].map declared)
#guard distinct ([.definition nat five, .definition nat nat, .definition five five, .proof five,
  .constructor five, .recursor five, .unseen five].map declared)
#guard distinct ([.inductiveType nat 0 [`b, `c], .inductiveType nat 0 [`c, `b],
  .inductiveType nat 0 [`b], .inductiveType nat 1 [`b, `c],
  .inductiveType five 0 [`b, `c]].map declared)
#guard distinct [declared (.proof nat) [`u, `v], declared (.proof nat) [`v, `u],
  declared (.proof nat) [`u]]
#guard distinct [digest nat [⟨`a, [], .proof nat⟩], digest nat [⟨`b, [], .proof nat⟩], digest nat]
#guard distinct [(digestOver [`u, `v] nat []).toOption, (digestOver [`v, `u] nat []).toOption]

-- A term is stated over a declaration that says another term. The records are the same whichever of
-- the two is the one that is stated, and the last record tells them apart.
#guard
  let inner : Expr := .app nat five
  let outer : Expr := .app inner nat
  let over : List Declared := [⟨`Nat, [], .proof outer⟩]
  distinct [digest outer over, digest inner over]

/-! What is not written: the name of a bound variable, how an argument is given, a note, and whether
a local definition is a `have`. None shows in the bytes, alone or beside a part without it. -/

/-- Whether two terms have one digest, alone and wherever one stands for the other. -/
meta def same (one other : Expr) : Bool :=
  let both (left right : Expr) := mkApp2 (mkConst `f) left right
  digest one == digest other && digest (both one other) == digest (both one one)

#guard same (.lam `x nat (.bvar 0) .default) (.lam `y nat (.bvar 0) .implicit)
#guard same (.app nat five) (.app nat (.mdata {} five))
#guard same (.letE `x nat five (.bvar 0) false) (.letE `x nat five (.bvar 0) true)

/-! A term that is not closed has no digest. -/

/-- Why a term has no digest. -/
meta def refusal (stated : Expr) : Option String :=
  match digestOver [] stated [] with
  | .ok _ => none
  | .error reason => some reason

#guard refusal (.app nat (.fvar ⟨`x⟩)) == some "a term has a free variable"
#guard refusal (.app nat (.mvar ⟨`x⟩)) == some "a part of a term is not determined"
#guard refusal (.sort (.succ (.mvar ⟨`x⟩))) == some "a universe level is not determined"

/-! ## What `#hole_statements` reports -/

/-! Two statements that differ by `2 ^ 64` in a numeral, or in a key before its last eight bytes,
are told apart by what `#hole_statements` reports. -/

theorem near : (5 : Nat) = 5 := rfl
theorem far : (18446744073709551621 : Nat) = 18446744073709551621 := rfl
theorem line : key% "line.bytes" = key% "line.bytes" := rfl
theorem zone : key% "zone.bytes" = key% "zone.bytes" := rfl

#stated_apart near far
#stated_apart line zone

/-! The command reports nothing of a declaration that rests on no hole, or that there is not. -/

/-- error: DemonstrandumTests.Support.Hidden.condition rests on no hole -/
#guard_msgs in
#hole_statements DemonstrandumTests.Support.Hidden.condition

/-- error: no declaration absent -/
#guard_msgs in
#hole_statements absent

theorem nearAgain : (5 : Nat) = 5 := by decide

/-- error: one digest is reported of near and nearAgain -/
#guard_msgs in
#stated_apart near nearAgain

/-! Two statements with one type but for the order of their universe parameters: the parameters of a
statement are in its digest, as those of a declaration under it are. -/

theorem first.{u, v} (left : Type u) (right : Type v) : (left × right) = (left × right) := rfl
theorem second.{v, u} (left : Type u) (right : Type v) : (left × right) = (left × right) := rfl

#stated_apart first second

/-! A statement over a definition whose body is not seen has no digest, since what is below that
body would not show in it: `low` is under both statements, and this module does not see that it is.
The statement names the definition, or names one whose body does. The module that holds the body
gives both a digest. -/

/--
error: DemonstrandumTests.Support.Hidden.stated:
no body is seen here of [DemonstrandumTests.Support.Hidden.hidden].
A module sees the bodies of another that it opens with `import all`, and no module that of an opaque
definition.
-/
#guard_msgs (whitespace := lax) in
#stated_apart Support.Hidden.stated near

/--
error: DemonstrandumTests.Support.Hidden.above:
no body is seen here of [DemonstrandumTests.Support.Hidden.hidden].
A module sees the bodies of another that it opens with `import all`, and no module that of an opaque
definition.
-/
#guard_msgs (whitespace := lax) in
#stated_apart near Support.Hidden.above

/-! So is a statement over a proposition or an instance whose body is not seen: neither is a proof,
which its statement alone would tell. -/

/-- error: DemonstrandumTests.Support.Hidden.holds: no body is seen here of -/
#guard_msgs (substring := true) in
#stated_apart Support.Hidden.holds near

/-- error: DemonstrandumTests.Support.Hidden.ofInstance: no body is seen here of -/
#guard_msgs (substring := true) in
#stated_apart Support.Hidden.ofInstance near

/-! And over a definition that has its body from a module of this package, whatever library its name
is below: a digest covers by name what the modules of a library declare. -/

/-- error: DemonstrandumTests.Support.Hidden.named: no body is seen here of -/
#guard_msgs (substring := true) in
#stated_apart Support.Hidden.named near

/-! And over a definition that is named by theorems of another module alone, in what they state. The
module of the command has these theorems with no proof, and reads what each states. -/

/-- error: DemonstrandumTests.Support.Hidden.ofTheorems: no body is seen here of -/
#guard_msgs (substring := true) in
#stated_apart Support.Hidden.ofTheorems near

/-! A constant whose value Lean keeps from every module has no body here either, in the module that
declares it. No source writes one, since `just check` refuses the word. Code that runs when a module
is compiled can add one, as this command does. -/

run_cmd Lean.Elab.Command.liftCoreM <| Lean.addDecl <| .opaqueDecl {
  name := `DemonstrandumTests.Statement.Catalogue.sealed, levelParams := [],
  type := Lean.mkConst ``Nat, value := Lean.mkRawNatLit 5, isUnsafe := false,
  all := [`DemonstrandumTests.Statement.Catalogue.sealed] }

theorem ofSealed : sealed = sealed := rfl

/-- error: DemonstrandumTests.Statement.Catalogue.ofSealed: no body is seen here of -/
#guard_msgs (substring := true) in
#stated_apart ofSealed near

/-! A statement over a declaration of a library that is neither of this package nor among those that
a digest covers by name has no digest. -/

theorem ofLean : Lean.mkRawNatLit 5 = Lean.mkRawNatLit 5 := rfl

/--
error: DemonstrandumTests.Statement.Catalogue.ofLean: Lean.Expr is of Lean.Expr,
which the digest does not cover
-/
#guard_msgs (whitespace := lax) in
#stated_apart ofLean near

/-! `#shared_programs` reports the programs that stand under a statement and that something else is
made of too, each however far below: the definitions that are code, or give it, or hold it. -/

/-- Code by a definition of its type. -/
def Program : Type := Def

/-- What holds code in a field. -/
structure Holder where
  program : Program

/-- A program, one that holds it, and a number of a program, which is none. -/
def asked (code : Def) : Option Def := some code
def held (code : Def) : Holder := ⟨(asked code).getD code⟩
def counted (code : Def) : Nat := (asked code).toList.length

/-- What is made of the three. -/
def made (code : Def) : List Holder := List.replicate (counted code) (held code)

/-- What names a program and makes nothing of it. -/
def dropped (code : Def) : Nat := (fun _ => 0) (held code)

/-- The program again, under another name. -/
def again (code : Def) : Option Def := some code

theorem asks (code : Def) : asked code = some code := rfl
theorem holds (code : Def) : (held code).program = code := rfl
theorem counts (code : Def) : counted code = 1 := rfl
theorem drops (code : Def) : dropped code = 0 := rfl
theorem repeats (code : Def) : again code = some code := rfl

/-- info: [DemonstrandumTests.Statement.Catalogue.asked] -/
#guard_msgs in
#shared_programs with made in asks

/--
info: [DemonstrandumTests.Statement.Catalogue.asked, DemonstrandumTests.Statement.Catalogue.held]
-/
#guard_msgs (whitespace := lax) in
#shared_programs with made in asks holds

-- The number is over the program, and is none itself.
/-- info: [DemonstrandumTests.Statement.Catalogue.asked] -/
#guard_msgs in
#shared_programs with made in counts

-- A program is seen where it is named and nothing is made of it.
/--
info: [DemonstrandumTests.Statement.Catalogue.asked, DemonstrandumTests.Statement.Catalogue.held]
-/
#guard_msgs (whitespace := lax) in
#shared_programs with made in drops

-- What a statement has that the other is not made of is not shared, and a copy is another program.
/-- info: [] -/
#guard_msgs in
#shared_programs with asked in repeats

/-! `#places_of_code` reports the fields that are code or give it, of the types that a statement is
stated over. -/

/-- Fields that are code or give it (`held`, `gives` and `listed`, and `named`, whose type is code
by a definition), and three that do not: a number, what takes code and gives a number, and a proof
about code. -/
structure Placed where
  number : Nat
  held : Resolved
  named : Program
  gives : Nat → Option Def
  takes : Def → Nat
  listed : List (Nat × Package)
  proved : gives 0 = gives 1

/-- A type with two constructors, one of them with code over variables. -/
inductive Written where
  | nothing
  | something (code : Binders.Code Nat)

/-- A type that has no place of code but in a structure that is under it. -/
structure Around where
  inner : Placed

theorem around (one : Around) : one = one := rfl
theorem written (one : Written) : one = one := rfl

/--
info: [DemonstrandumTests.Statement.Catalogue.Placed.gives,
 DemonstrandumTests.Statement.Catalogue.Placed.held,
 DemonstrandumTests.Statement.Catalogue.Placed.listed,
 DemonstrandumTests.Statement.Catalogue.Placed.named]
-/
#guard_msgs (whitespace := lax) in
#places_of_code around

-- Of two statements it reports the places of both, and of one over no code none.
/--
info: [DemonstrandumTests.Statement.Catalogue.Placed.gives,
 DemonstrandumTests.Statement.Catalogue.Placed.held,
 DemonstrandumTests.Statement.Catalogue.Placed.listed,
 DemonstrandumTests.Statement.Catalogue.Placed.named,
 DemonstrandumTests.Statement.Catalogue.Written.something.code]
-/
#guard_msgs (whitespace := lax) in
#places_of_code written around

/-- info: [] -/
#guard_msgs in
#places_of_code near

/-! Two variants of a module, in which one declaration under a statement is another and the
statement has the same words. First two orders of the universe parameters: every type of the first
universe is a retract of one of the second, and at `lifts.{0, 1}` this is true in one variant and
false in the other. -/

#variants_apart stated
  def lifts.{u, v} : Prop :=
    ∀ x : Type u, ∃ (y : Type v) (f : x → y) (g : y → x), ∀ a, g (f a) = a
  theorem stated (given : lifts.{0, 1}) : lifts.{0, 1} := given
end
  def lifts.{v, u} : Prop :=
    ∀ x : Type u, ∃ (y : Type v) (f : x → y) (g : y → x), ∀ a, g (f a) = a
  theorem stated (given : lifts.{0, 1}) : lifts.{0, 1} := given
end

-- Another body of a definition, and another that the definition names.
#variants_apart stated
  def limit : Nat := 5
  def above : Nat := limit + 1
  theorem stated : above = above := rfl
end
  def limit : Nat := 6
  def above : Nat := limit + 1
  theorem stated : above = above := rfl
end

-- One constructor more, and the constructors in another order.
#variants_apart stated
  inductive Side | left | right
  theorem stated : Side.left = Side.left := rfl
end
  inductive Side | left | right | none
  theorem stated : Side.left = Side.left := rfl
end

#variants_apart stated
  inductive Side | left | right
  theorem stated : Side.left = Side.left := rfl
end
  inductive Side | right | left
  theorem stated : Side.left = Side.left := rfl
end

-- A constructor of another type, which no other declaration under the statement names.
#variants_apart stated
  inductive Box | mk (number : Nat)
  theorem stated (box : Box) : box = box := rfl
end
  inductive Box | mk (number : Int)
  theorem stated (box : Box) : box = box := rfl
end

-- A definition that one declaration under the statement names alone: a theorem in what it states, a
-- constructor, a definition or an inductive type in its type.
#variants_apart stated
  def size : Nat := 3
  theorem below : 2 < size := by decide
  def top : Fin 3 := ⟨2, below⟩
  theorem stated : top = top := rfl
end
  def size : Nat := 2 + 1
  theorem below : 2 < size := by decide
  def top : Fin 3 := ⟨2, below⟩
  theorem stated : top = top := rfl
end

#variants_apart stated
  def Count : Type := Nat
  inductive Box | mk (number : Count)
  theorem stated (box : Box) : box = box := rfl
end
  def Count : Type := Int
  inductive Box | mk (number : Count)
  theorem stated (box : Box) : box = box := rfl
end

#variants_apart stated
  def Count : Type := Nat
  def many : Count := Nat.succ 4
  theorem stated : Nat.succ many = 6 := rfl
end
  def Count : Type := id Nat
  def many : Count := Nat.succ 4
  theorem stated : Nat.succ many = 6 := rfl
end

#variants_apart stated
  def Index : Type := Bool
  inductive Held : Index → Type
  theorem stated (held : Held true) : held = held := rfl
end
  def Index : Type := id Bool
  inductive Held : Index → Type
  theorem stated (held : Held true) : held = held := rfl
end

-- An argument of a type that is an index in one variant and a parameter in the other. Lean makes a
-- parameter of an index that no constructor changes, so the first variant asks it not to.
#variants_apart stated
  set_option inductive.autoPromoteIndices false in
  inductive Held : Nat → Type | hold (count : Nat) : Held count
  theorem stated : Held.hold 0 = Held.hold 0 := rfl
end
  inductive Held (count : Nat) : Type | hold : Held count
  theorem stated : @Held.hold 0 = @Held.hold 0 := rfl
end

-- The controls: the same declarations in other words, and a statement in other words.
/-- error: one digest is reported of stated in the two variants -/
#guard_msgs in
#variants_apart stated
  def limit : Nat := 5
  theorem stated (count : Nat) : limit + count = limit + count := rfl
end
  def limit : Nat := 5
  theorem stated (other : Nat) : limit + other = limit + other := by rfl
end

/-- error: stated is stated in other words in the two variants -/
#guard_msgs in
#variants_apart stated
  theorem stated : (5 : Nat) = 5 := rfl
end
  theorem stated : (6 : Nat) = 6 := rfl
end

end DemonstrandumTests.Statement.Catalogue
