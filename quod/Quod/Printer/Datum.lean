module

public import Quod.Datum.Resolved
public import Quod.Printer.Written

/-!
# The data of code as terms of Lean

Each type of the datum of code has here the term that says a value of it (`Prints`), in the names
that `open Quod.Datum` gives. Every part of a structure and every constructor is written, so a new
one does not compile until it has a form here.

A size is written by the operations that build sizes, as `.add (.parameter 0) (.literal 1)`. That
form is taken where the operations give the size again (`sizeWritten`); a size that they do not
give, one that is in no normal form, is written by its terms.
-/

namespace Quod.Printer

open Quod.Datum

public section

/-- A type whose values have a term of Lean that says them. -/
class Prints (α : Type) where
  written : α → Written
  /-- Whether a list of such values is a block, whose items take a line each. -/
  block : Bool := false

export Prints (written)

namespace Written

/-- An application of a constructor or of a function of the expected type. -/
def dot (name : String) (arguments : List Written) : Written :=
  .apply ("." ++ name) arguments

def natural (value : Nat) : Written :=
  .word (toString value)

end Written

open Written

instance : Prints Nat where
  written := natural

instance : Prints Bool where
  written value := .word (toString value)

instance : Prints UInt8 where
  written byte := natural byte.toNat

instance {α : Type} [Prints α] : Prints (List α) where
  written items := .list (Prints.block α) (items.map written)

instance {α β : Type} [Prints α] [Prints β] : Prints (α × β) where
  written | (first, second) => .pair (written first) (written second)
  block := Prints.block α || Prints.block β

instance {α : Type} [Prints α] : Prints (Option α) where
  written
    | none => dot "none" []
    | some value => dot "some" [written value]

/-- Bytes as the array of their numbers. -/
instance : Prints ByteArray where
  written bytes := .parts [.enclosed "#[" "]" false (bytes.toList.map written)]

/-- A key by its name, and by its number where its bytes are no text. -/
instance : Prints Key where
  written key :=
    match key.name? with
    | some name => if Key.ofBytes name.toUTF8 = key then .word ("key% " ++ name.quote)
      else dot "mk" [natural key.code]
    | none => dot "mk" [natural key.code]

/-! ## Naturals and sizes -/

/-- A natural that code computes. -/
def naturalWritten : NatExpr → Written
  | .literal value => dot "literal" [natural value]
  | .parameter position => dot "parameter" [natural position]
  | .index depth => dot "index" [natural depth]
  | .add left right => dot "add" [naturalWritten left, naturalWritten right]
  | .sub left right => dot "sub" [naturalWritten left, naturalWritten right]
  | .mul left right => dot "mul" [naturalWritten left, naturalWritten right]
  | .div left right => dot "div" [naturalWritten left, naturalWritten right]
  | .pow base exponent => dot "pow" [naturalWritten base, naturalWritten exponent]
  | .bitLength value => dot "bitLength" [naturalWritten value]

instance : Prints NatExpr where
  written := naturalWritten

/-- A size as the operations build it. -/
inductive Built where
  | literal (value : Nat)
  | parameter (position : Nat)
  | index (depth : Nat)
  | add (first second : Built)
  | mul (first second : Built)
  | two (exponent : Built)
  | select (values : List Nat) (position : Built)
  | sum (body count : Built)

namespace Built

/-- The size that the operations give. -/
def size : Built → Size
  | .literal value => .literal value
  | .parameter position => .parameter position
  | .index depth => .index depth
  | .add first second => .add first.size second.size
  | .mul first second => .mul first.size second.size
  | .two exponent => .two exponent.size
  | .select values position => .select values position.size
  | .sum body count => .sum body.size count.size

def written : Built → Written
  | .literal value => dot "literal" [natural value]
  | .parameter position => dot "parameter" [natural position]
  | .index depth => dot "index" [natural depth]
  | .add first second => dot "add" [first.written, second.written]
  | .mul first second => dot "mul" [first.written, second.written]
  | .two exponent => dot "two" [exponent.written]
  | .select values position => dot "select" [Prints.written values, position.written]
  | .sum body count => dot "sum" [body.written, count.written]

/-- The sum of what is built, the numbers last, as in `top + 1`. -/
def total (built : List Built) : Built :=
  let numbers := built.filter fun | .literal _ => true | _ => false
  let others := built.filter fun | .literal _ => false | _ => true
  match others ++ numbers with
  | [] => .literal 0
  | first :: rest => rest.foldl .add first

/-- The product of what is built. A factor that is one is not written. -/
def product (factors : List Built) : Built :=
  match factors.filter fun | .literal 1 => false | _ => true with
  | [] => .literal 1
  | first :: rest => rest.foldl .mul first

end Built

mutual

/-- How the operations build a size in normal form. -/
def sizeBuilt : Size → Built
  | .mk terms => .total (termsBuilt terms)
termination_by structural size => size

def termsBuilt : List Term → List Built
  | [] => []
  | .mk coefficient atoms exponent :: rest =>
    .product (.literal coefficient :: atomsBuilt atoms ++ [powerBuilt exponent]) :: termsBuilt rest
termination_by structural terms => terms

/-- Two to an exponent. -/
def powerBuilt : Size → Built
  | .mk [] => .literal 1
  | .mk (term :: rest) => .two (.total (termsBuilt (term :: rest)))
termination_by structural size => size

def atomsBuilt : List Atom → List Built
  | [] => []
  | .parameter position :: rest => .parameter position :: atomsBuilt rest
  | .index depth :: rest => .index depth :: atomsBuilt rest
  | .select values position :: rest => .select values (sizeBuilt position) :: atomsBuilt rest
  | .sum body count :: rest => .sum (sizeBuilt body) (sizeBuilt count) :: atomsBuilt rest
termination_by structural atoms => atoms

end

mutual

/-- A size by its terms. -/
def sizeTerms : Size → Written
  | .mk terms => dot "mk" [.list false (termsTerms terms)]
termination_by structural size => size

def termsTerms : List Term → List Written
  | [] => []
  | .mk coefficient atoms exponent :: rest =>
    dot "mk" [natural coefficient, .list false (atomsTerms atoms), sizeTerms exponent] ::
      termsTerms rest
termination_by structural terms => terms

def atomsTerms : List Atom → List Written
  | [] => []
  | .parameter position :: rest => dot "parameter" [natural position] :: atomsTerms rest
  | .index depth :: rest => dot "index" [natural depth] :: atomsTerms rest
  | .select values position :: rest =>
    dot "select" [written values, sizeTerms position] :: atomsTerms rest
  | .sum body count :: rest => dot "sum" [sizeTerms body, sizeTerms count] :: atomsTerms rest
termination_by structural atoms => atoms

end

/-- A size by the operations, where they give it again, and by its terms where they do not. -/
def sizeWritten (size : Size) : Written :=
  let built := sizeBuilt size
  if built.size = size then built.written else sizeTerms size

instance : Prints Size where
  written := sizeWritten

/-! ## Types -/

mutual

def typeWritten : Ty → Written
  | .bool => dot "bool" []
  | .nat => dot "nat" []
  | .bounded bound => dot "bounded" [written bound]
  | .bytes => dot "bytes" []
  | .primitive key => dot "primitive" [written key]
  | .sequence item length => dot "sequence" [typeWritten item, written length]
  | .tuple items => dot "tuple" [.list false (typesWritten items)]
  | .variant cases => dot "variant" [.list false (typesWritten cases)]
  | .handle kind naturals types =>
    dot "handle" [written kind, written naturals, .list false (typesWritten types)]
  | .parameter position arguments => dot "parameter" [written position, written arguments]
termination_by structural type => type

def typesWritten : List Ty → List Written
  | [] => []
  | first :: rest => typeWritten first :: typesWritten rest
termination_by structural types => types

end

instance : Prints Ty where
  written := typeWritten

/-! ## Vocabularies -/

instance : Prints TypeClass where
  written
    | .any => dot "any" []
    | .data => dot "data" []
    | .coin => dot "coin" []

instance : Prints FamilySignature where
  written | ⟨arity, bound⟩ => .parts [written arity, written bound]

instance : Prints StaticSignature where
  written | ⟨naturals, families⟩ => .parts [written naturals, written families]

instance : Prints OperationStatics where
  written | ⟨naturals, types⟩ => .parts [written naturals, written types]

instance : Prints StaticArgs where
  written | ⟨naturals, families⟩ => .parts [written naturals, written families]

instance : Prints KindOperation where
  written
    | .send => dot "send" []
    | .receive => dot "receive" []
    | .query => dot "query" []

instance : Prints OperationKey where
  written
    | .declared key => dot "declared" [written key]
    | .ofKind kind operation => dot "ofKind" [written kind, written operation]

instance : Prints TypeDecl where
  written | ⟨key, coin⟩ => .parts [written key, written coin]

instance : Prints FunctionDecl where
  written
    | ⟨key, statics, parameters, result, guarded, statementOnly⟩ =>
      .parts [written key, written statics, written parameters, written result, written guarded,
        written statementOnly]
  block := true

instance : Prints OperationDecl where
  written
    | ⟨key, statics, parameters, reply⟩ =>
      .parts [written key, written statics, written parameters, written reply]
  block := true

instance : Prints KindDecl where
  written
    | ⟨key, statics, payload, index, answer, read, readArgs⟩ =>
      .parts [written key, written statics, written payload, written index, written answer,
        written read, written readArgs]
  block := true

instance : Prints Vocabulary where
  written
    | ⟨types, functions, operations, kinds⟩ => .known "Vocabulary" (.fields [
      ("types", written types), ("functions", written functions),
      ("operations", written operations), ("kinds", written kinds)])

/-! ## Interfaces and signatures -/

instance : Prints InterfaceBound where
  written
    | .queries => dot "queries" []
    | .localOnly => dot "localOnly" []
    | .sent => dot "sent" []
    | .any => dot "any" []

instance : Prints InterfaceUse where
  written
    | .direct index => dot "direct" [written index]
    | .hear index => dot "hear" [written index]

instance : Prints Interface where
  written | ⟨keys, parameters⟩ => .parts [written keys, written parameters]

instance : Prints Signature where
  written
    | ⟨naturals, parameters, result, interface⟩ => .known "Signature" (.parts [
      written naturals, written parameters, written result, written interface])
  block := true

instance : Prints PackageSignature where
  written
    | ⟨naturals, parameters, state, provides, uses, holds⟩ =>
      .known "PackageSignature" (.parts [written naturals, written parameters, written state,
        written provides, written uses, written holds])
  block := true

/-! ## Code -/

instance : Prints Expression where
  written
    | .function key statics arguments =>
      dot "function" [written key, written statics, written arguments]
    | .natural value => dot "natural" [written value]
    | .boolean value => dot "boolean" [written value]
    | .bytes value => dot "bytes" [written value]
    | .tuple items => dot "tuple" [written items]
    | .project tuple position => dot "project" [written tuple, written position]
    | .inject position payload => dot "inject" [written position, written payload]
    | .sequence items => dot "sequence" [written items]
    | .handleName handle => dot "handleName" [written handle]
    | .namedHandle kind statics name =>
      dot "namedHandle" [written kind, written statics, written name]

instance : Prints Exit where
  written
    | .stop => dot "stop" []
    | .reject => dot "reject" []

instance : Prints BranchForm where
  written
    | .boolean => dot "boolean" []
    | .natural => dot "natural" []
    | .variant => dot "variant" []

mutual

def statementWritten : Statement → Written
  | .compute type value => dot "compute" [written type, written value]
  | .call type slot naturals arguments =>
    dot "call" [written type, written slot, written naturals, written arguments]
  | .op type key statics arguments =>
    dot "op" [written type, written key, written statics, written arguments]
  | .exit which => dot "exit" [written which]
  | .branch type form subject arms =>
    dot "branch" [written type, written form, written subject, .list true (bodiesWritten arms)]
  | .loop type bound state initial over item body =>
    dot "loop" [written type, written bound, written state, written initial, written over,
      written item, bodyWritten body]
  | .search type bound state initial over result body =>
    dot "search" [written type, written bound, written state, written initial, written over,
      written result, bodyWritten body]
  | .run type body package naturals arguments state =>
    dot "run" [written type, bodyWritten body, written package, written naturals,
      written arguments, written state]
termination_by structural statement => statement

def bodyWritten : Body → Written
  | .mk statements result => dot "mk" [.list true (statementsWritten statements), written result]
termination_by structural body => body

def statementsWritten : List Statement → List Written
  | [] => []
  | first :: rest => statementWritten first :: statementsWritten rest
termination_by structural statements => statements

def bodiesWritten : List Body → List Written
  | [] => []
  | first :: rest => bodyWritten first :: bodiesWritten rest
termination_by structural bodies => bodies

end

instance : Prints Body where
  written := bodyWritten

/-- The fields of what a definition, a package and a description share. -/
def headerFields : Header → List (String × Written)
  | ⟨vocabulary, families, interfaces, slots, packages⟩ => [
    ("vocabulary", written vocabulary), ("families", written families),
    ("interfaces", written interfaces), ("slots", written slots), ("packages", written packages)]

instance : Prints Def where
  written
    | ⟨header, signature, body⟩ => .known "Def" (.fields (headerFields header ++ [
      ("signature", (written signature).bare), ("body", written body)]))

instance : Prints Package where
  written
    | ⟨header, naturals, parameters, state, uses, operations, holds⟩ =>
      .known "Package" (.fields (headerFields header ++ [
        ("naturals", written naturals), ("parameters", written parameters),
        ("state", written state), ("uses", written uses), ("operations", written operations),
        ("holds", written holds)]))

/-! ## Code in hand -/

mutual

def resolvedWritten : Resolved → Written
  | .mk code naturals families interfaces slots packages => .known "Resolved" (dot "mk" [
    written code, written naturals, written families, written interfaces,
    .list true (fillersWritten slots), .list true (packagesWritten packages)])
termination_by structural code => code

def packageWritten : ResolvedPackage → Written
  | .mk code naturals families interfaces slots packages => .known "ResolvedPackage" (dot "mk" [
    written code, written naturals, written families, written interfaces,
    .list true (fillersWritten slots), .list true (packagesWritten packages)])
termination_by structural package => package

def fillersWritten : List (Resolved × List Size) → List Written
  | [] => []
  | (filler, leading) :: rest =>
    .pair (resolvedWritten filler) (written leading) :: fillersWritten rest
termination_by structural fillers => fillers

def packagesWritten : List (ResolvedPackage × List Size) → List Written
  | [] => []
  | (filler, leading) :: rest =>
    .pair (packageWritten filler) (written leading) :: packagesWritten rest
termination_by structural fillers => fillers

end

instance : Prints Resolved where
  written := resolvedWritten

instance : Prints ResolvedPackage where
  written := packageWritten

end

end Quod.Printer
