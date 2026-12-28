module

public import Lean.Elab.Term
public meta import Lean.Elab.Term
public meta import Lean.ToExpr
public import Quod.Frontend.Refusal

/-!
What the tests of the frontend share: a text as the list of the numbers of its characters, which
the kernel reads as it reads any list, from a literal, from a file and from a file in which some
passages are changed, and the question whether a text is refused at one place and for one reason. A
text that is to be refused shows the place with the mark `¶`.
-/

open Lean in
/-- The characters of a string, each as the numeral of its code point. -/
meta def QuodTests.Frontend.numerals (text : String) : Expr :=
  let nil := mkApp (mkConst ``List.nil [0]) (mkConst ``Nat)
  let cons := mkApp (mkConst ``List.cons [0]) (mkConst ``Nat)
  text.foldr (fun char rest => mkApp2 cons (mkRawNatLit char.toNat) rest) nil

open Lean Elab Term in
/-- The characters of a string literal, each as the numeral of its code point. -/
elab "characters% " text:str : term =>
  return QuodTests.Frontend.numerals text.getString

open Lean Elab Term in
/-- What a file holds, which is named from the folder of the module that is built. -/
meta def QuodTests.Frontend.fileText (file : String) : TermElabM String := do
  let some folder := (System.FilePath.mk (← getFileName)).parent
    | throwError "this module is no file of a folder"
  IO.FS.readFile (folder / file)

open Lean Elab Term in
/-- The characters of a file, each as the numeral of its code point. The file is named from the
folder of the module, and it is read when the module is built. -/
elab "file_characters% " file:str : term =>
  return QuodTests.Frontend.numerals (← QuodTests.Frontend.fileText file.getString)

open Lean Elab Term in
/-- The characters of a file in which the second passage of each pair stands in the place of the
first. The first is to stand once in the text that the pairs before it give. -/
elab "changed_characters% " file:str pairs:(ppSpace str str)+ : term => do
  let mut text ← QuodTests.Frontend.fileText file.getString
  for pair in pairs do
    let (old, new) : StrLit × StrLit := (⟨pair.raw[0]⟩, ⟨pair.raw[1]⟩)
    match text.splitOn old.getString with
    | [before, after] => text := before ++ new.getString ++ after
    | parts => throwErrorAt old "this passage stands {parts.length - 1} times in the file"
  return QuodTests.Frontend.numerals text

@[expose] public section

namespace QuodTests.Frontend

open Quod.Frontend

/-- Whether a reading ends with a refusal at this stage, line and column and for this reason. -/
def refusedAt {α : Type} (stage : Stage) (line column : Nat) (rule : Rule)
    (result : Except Refusal α) : Bool :=
  match result with
  | .ok _ => false
  | .error refusal =>
    refusal.stage = stage && refusal.position = ⟨line, column⟩ && refusal.rule = rule

/-- The place of the mark `¶` in a text whose first character stands at this line and column. -/
def markedAt : List Nat → (line column : Nat) → Option Position
  | [], _, _ => none
  | c :: rest, line, column =>
    if c = 182 then some ⟨line, column⟩
    else if c = 10 then markedAt rest (line + 1) 1
    else markedAt rest line (column + 1)

/-- Whether a text is refused at the stage, for the reason and at the place that the mark `¶` shows.
The mark is no part of the text that is read. -/
def refusedText {α : Type} (read : List Nat → Except Refusal α) (stage : Stage) (rule : Rule)
    (marked : List Nat) : Bool :=
  match read (marked.filter (· != 182)) with
  | .ok _ => false
  | .error refusal =>
    refusal.stage = stage && refusal.rule = rule && some refusal.position = markedAt marked 1 1

/-- Whether a module with these lines after its first is refused so. -/
def refusedIn {α : Type} (read : List Nat → Except Refusal α) (stage : Stage) (rule : Rule)
    (marked : List Nat) : Bool :=
  refusedText read stage rule ((characters% "module m\n") ++ marked)

/-- The value of a reading that is not refused, seen through a function. -/
def valueOf {α β : Type} (read : α → β) (result : Except Refusal α) : Option β :=
  match result with
  | .ok value => some (read value)
  | .error _ => none

/-- What a reading gives where the kernel finds its value. -/
theorem exists_of_valueOf {α β : Type} {read : α → β} {result : Except Refusal α} {value : β}
    (found : valueOf read result = some value) : ∃ made, result = .ok made ∧ read made = value := by
  cases result with
  | error => nomatch found
  | ok made => exact ⟨made, rfl, Option.some.inj found⟩

end QuodTests.Frontend

end
