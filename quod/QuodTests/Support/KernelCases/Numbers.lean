module

public import Quod.Frontend.Size
public import QuodTests.Support.KernelCases.Computed
public meta import Lean.ToExpr
public meta import Quod.Frontend.Size
public meta import QuodTests.Support.KernelCases.Computed

/-!
Numbers in which a variable stands.

The kernel does its own arithmetic only where no variable stands in a term. Else it counts one by
one, and that has no end at the size of a field. So a number with a variable in it is not compared
by the kernel. It is written as the value of a size (`Quod.Datum.Size`) over what is not known in
it. The operations on sizes keep one normal form, so two numbers are the same where their sizes are
one datum, and that the kernel does compute.

A size has no difference. As the reader of a text does (`Quod.Frontend.difference`), a number is
read as two sizes with `number + minus = plus`. What the two share is taken away. The position of a
round that is left in `minus` is written with the rounds after it, which with the position and one
more are all rounds. Where no position is left there, all rounds in `plus` are written so. Where
nothing is left in `minus`, `plus` is the number.

The laws of the values of sizes are named here and stand in a library that this module does not
import: `Quod.Datum.Size.eval_add` and those beside it.
-/

namespace QuodTests.KernelCases

open Lean Meta
open Quod.Datum (Size Term Atom)

public section

/-! ## Laws of numbers -/

theorem sum_sized {a b s t both : Nat} (one : a = s) (other : b = t) (law : both = s + t) :
    a + b = both := by omega

theorem product_sized {a b s t both : Nat} (one : a = s) (other : b = t) (law : both = s * t) :
    a * b = both := by rw [one, other, law]

theorem power_sized {a s power : Nat} (one : a = s) (law : power = 2 ^ s) : 2 ^ a = power := by
  rw [one, law]

section

variable {x y m m' p p' c c' : Nat}

theorem read_as (same : x = y) (one : y + m = p) : x + m = p := by rw [same, one]

theorem sum_read (one : x + m = p) (other : y + m' = p') : x + y + (m + m') = p + p' := by omega

theorem product_read (one : x + m = p) (other : y + m' = p') :
    x * y + (p * m' + m * p') = p * p' + m * m' := by
  subst one other
  simp only [Nat.add_mul, Nat.mul_add]
  omega

theorem product_of_sizes (one : x = c) (other : y = c') : x * y + 0 = c * c' := by
  rw [one, other, Nat.add_zero]

/-- What is taken away is there: `c` is the rest. -/
theorem difference_read (one : x + m = p) (other : y + m' = p')
    (rest : c + (m + p') = p + m') : x - y + (m + p') = p + m' := by omega

theorem is_read (one : x + m = p) (rest : c + m = p) : x = c := by omega

theorem power_read (one : x = c) : 2 ^ x + 0 = 2 ^ c := by rw [one, Nat.add_zero]

/-- A position is below a number where something is left of it without the position and one more. -/
theorem below_read (one : x + m = p) (other : y + m' = p')
    (rest : c + (m + p' + 1) = p + m') : y < x := by omega

/-- The value of a position that is made of a natural is this natural. -/
theorem value_read {count value : Nat} {below : value < count} {position : Fin count}
    (made : position = ⟨value, below⟩) : position.val = value := by rw [made]

/-- What is added on both sides for the rounds is the same. -/
theorem rest_in_rounds {l r : Nat} (rounds : l = r) (same : c + m + l = p + r) : c + m = p := by
  omega

/-- A round, the rounds after it and one more are all rounds. -/
theorem rounds_are {count : Nat} (round : Fin count) :
    count = round.val + (count - round.val - 1 + 1) := by omega

theorem multiple_of_rounds {f count whole l r : Nat} (rounds : count = whole) (others : l = r) :
    f * count + l = f * whole + r := by rw [← rounds, others]

end

end

public meta section

deriving instance Lean.ToExpr for Quod.Datum.Size, Quod.Datum.Term, Quod.Datum.Atom

/-! ## Numbers as sizes -/

/-- The type of the naturals. -/
def natural : Sorted := ⟨.const ``Nat [], .succ .zero⟩

/-- The number that the kernel computes. -/
def numeral (number : Expr) : KernelM Nat := do
  let number ← computed number
  if number.isConstOf ``Nat.zero then return 0
  let some value := number.rawNatLit? | throwError "the kernel does not compute the number {number}"
  return value

/-- A number written with an operation, where the kernel has a function of naturals for it. -/
def operated (number : Expr) : Expr :=
  match number.getAppFnArgs with
  | (``Nat.succ, #[one]) => mkNatAdd one (mkNatLit 1)
  | (``Nat.add, #[one, other]) => mkNatAdd one other
  | (``Nat.sub, #[one, other]) => mkNatSub one other
  | (``Nat.mul, #[one, other]) => mkNatMul one other
  | (``Nat.pow, #[one, other]) => mkNatPow one other
  | _ => number

/-- What is given to what reads numbers. -/
structure Given where
  /-- The variable that stands for the list of what is not known in the numbers. -/
  list : Expr
  /-- Whether a variable that is the number of the rounds of a loop is read by a round of it. -/
  byRounds : Bool := false
  /-- Where the number of the rounds of a loop is read for a round of it, the place of this round
  among the variables. The number does not depend on the round, and only rounds before it are asked
  for what the number is. -/
  before : Option Nat := none

/-- What reads numbers. The state has what is not known in them, each at the position of the natural
parameter that stands for it in a size. While they are read a variable stands for the list. -/
abbrev Reader := ReaderT Given (StateT (Array Expr) KernelM)

/-- Reads the number of the rounds of a loop, for this round of it. -/
def forRound {α : Type} (round : FVarId) (read : Reader α) : Reader α := do
  let place := (← round.getDecl).index
  withReader (fun given => { given with before := some place }) read

/-- The value of a size. -/
def valueOf (list : Expr) (size : Size) : Expr :=
  mkApp3 (.const ``Size.eval []) list (toExpr ([] : List Nat)) (toExpr size)

/-- A law of the value of a size, at these arguments after the lists. -/
def sizeLaw (name : Name) (list : Expr) (arguments : Array Expr) : Expr :=
  mkAppN (.const name []) (#[list, toExpr ([] : List Nat)] ++ arguments)

/-- A number without a difference, and a size with the proof that this is its value. -/
structure Sized where
  number : Expr
  size : Size
  proof : Expr

/-- A size as a number: its value. -/
def Sized.of (size : Size) : Reader Sized := do
  let number := valueOf (← read).list size
  return ⟨number, size, natural.refl number⟩

/-- A number that is known. -/
def Sized.literal (value : Nat) : Reader Sized := do
  let list := (← read).list
  let number := mkRawNatLit value
  return ⟨number, .literal value, natural.symm (valueOf list (.literal value)) number
    (sizeLaw `Quod.Datum.Size.eval_literal list #[number])⟩

/-- A number that is not known. -/
def Sized.unknown (number : Expr) : Reader Sized := do
  let list := (← read).list
  let position ← match (← get).idxOf? number with
    | some position => pure position
    | none => modifyGet fun numbers => (numbers.size, numbers.push number)
  return ⟨number, .parameter position, natural.symm (valueOf list (.parameter position)) number
    (sizeLaw `Quod.Datum.Size.eval_parameter list #[mkRawNatLit position])⟩

/-- A number made of two. -/
def Sized.both (law proof : Name) (number : Expr → Expr → Expr) (size : Size → Size → Size)
    (one other : Sized) : Reader Sized := do
  let list := (← read).list
  let both := size one.size other.size
  return ⟨number one.number other.number, both, mkAppN (.const proof [])
    #[one.number, other.number, valueOf list one.size, valueOf list other.size, valueOf list both,
      one.proof, other.proof, sizeLaw law list #[toExpr one.size, toExpr other.size]]⟩

/-- The sum of two numbers. -/
def Sized.add : (one other : Sized) → Reader Sized :=
  Sized.both `Quod.Datum.Size.eval_add ``sum_sized mkNatAdd Size.add

/-- The product of two numbers. -/
def Sized.mul : (one other : Sized) → Reader Sized :=
  Sized.both `Quod.Datum.Size.eval_mul ``product_sized mkNatMul Size.mul

/-- Two to a number. -/
def Sized.two (exponent : Sized) : Reader Sized := do
  let list := (← read).list
  let size := Size.two exponent.size
  return ⟨mkNatPow (mkNatLit 2) exponent.number, size, mkAppN (.const ``power_sized [])
    #[exponent.number, valueOf list exponent.size, valueOf list size, exponent.proof,
      sizeLaw `Quod.Datum.Size.eval_two list #[toExpr exponent.size]]⟩

/-! ## Numbers with differences -/

/-- A number, read: `number + minus = plus`. -/
structure Reading where
  plus : Sized
  minus : Sized
  proof : Expr

/-- The value of a size at these lists of numbers, written with the operations on numbers. It
computes to that. -/
def spread (naturals indices : Expr) : (fuel : Nat) → (size : Expr) → KernelM Expr
  | 0, size => throwError "a size that is too deep: {size}"
  | fuel + 1, size => do
    let some (_, _, #[terms]) ← constructor? (← computed size) | throwError "no size: {size}"
    let mut whole := mkNatLit 0
    for term in (← members fuel terms).reverse do
      let some (_, _, #[coefficient, atoms, exponent]) ← constructor? term
        | throwError "no term of a size: {term}"
      let mut product := mkNatLit 1
      for atom in (← members fuel atoms).reverse do
        let value ← match ← constructor? atom with
          | some (info, _, #[position]) =>
            let list := if info.name = ``Atom.parameter then naturals else indices
            pure (mkApp4 (.const ``List.getD [.zero]) natural.type list position (mkNatLit 0))
          | _ => pure (mkApp3 (.const ``Atom.eval []) naturals indices atom)
        product := mkNatMul value product
      whole := mkNatAdd (mkNatMul (mkNatMul coefficient product)
        (mkNatPow (mkNatLit 2) (← spread naturals indices fuel exponent))) whole
    return whole
where
  /-- The members of a list, computed. -/
  members : (fuel : Nat) → (list : Expr) → KernelM (Array Expr)
    | 0, _ => return #[]
    | fuel + 1, list => do
      let some (_, _, #[first, rest]) ← constructor? (← computed list) | return #[]
      return #[← computed first] ++ (← members fuel rest)

/-- The natural of which a position is made, where a number is the value of such a position, with
the proof. The kernel finds by itself that the two are one number. But on the way it can compare the
types of two positions, and where a variable stands in these it counts the positions. With this
proof it compares two positions of one type. -/
def placed? (number : Expr) : KernelM (Option (Expr × Expr)) := do
  let position ← match number with
    | .proj ``Fin 0 position => pure position
    | _ => if number.isAppOfArity ``Fin.val 2 then pure number.appArg! else return none
  let some (_, #[count], #[value, below]) ← constructor? (← computed position) | return none
  let made := mkApp3 (.const ``Fin.mk []) count value below
  return some (value, mkAppN (.const ``value_read []) #[count, value, below, position,
    mkApp2 (.const ``Eq.refl [1]) (.app (.const ``Fin []) count) made])

/-- The round whose position a number is, and how many rounds there are. -/
def roundOf? (number : Expr) : KernelM (Option (FVarId × Expr)) := do
  let .proj ``Fin 0 (.fvar id) := number | return none
  let .app (.const ``Fin _) count ← computed (← id.getType) | return none
  return some (id, count)

/-- The innermost round whose position stands in a size, by the position of the parameter that
stands for it, and how many rounds there are. -/
def innermost? (size : Size) : Reader (Option (Nat × FVarId × Expr)) := do
  let mut found := none
  for atom in size.terms.flatMap (·.atoms) do
    let .parameter position := atom | continue
    let some (id, count) ← roundOf? (← get)[position]! | continue
    let depth := (← id.getDecl).index
    if let some (_, _, _, before) := found then
      if depth ≤ before then continue
    found := some (position, id, count, depth)
  return found.map fun (position, id, count, _) => (position, id, count)

/-- A variable that is the number of the rounds of a loop, read by a round of it: that one, those
after it and one more are all rounds. -/
def byRound? (number : Expr) : Reader (Option Sized) := do
  unless (← read).byRounds do return none
  for index in ← get do
    let some (round, count) ← roundOf? index | continue
    unless count == number do continue
    let after ← Sized.unknown (mkNatSub (mkNatSub number index) (mkNatLit 1))
    let every ← (← Sized.unknown index).add (← after.add (← Sized.literal 1))
    return some ⟨number, every.size, natural.trans number every.number
      (valueOf (← read).list every.size) (mkApp2 (.const ``rounds_are []) number (.fvar round))
      every.proof⟩
  return none

mutual

/-- A number, read. -/
def readNumber : (fuel : Nat) → (number : Expr) → Reader Reading
  | 0, number => throwError "a number that is too deep: {number}"
  | fuel + 1, number => do
    let whole (number : Sized) : Reader Reading := do
      return ⟨number, ← Sized.literal 0, mkApp (.const ``Nat.add_zero []) number.number⟩
    unless number.hasFVar do return ← whole (← Sized.literal (← numeral number))
    let number := operated number.headBeta
    if let some (value, is) ← placed? number then
      let found ← readNumber fuel value
      return { found with proof := mkAppN (.const ``read_as []) #[number, value, found.minus.number,
        found.plus.number, is, found.proof] }
    if let (``Size.eval, #[naturals, indices, size]) := number.getAppFnArgs then
      let next ← spread naturals indices deepest size
      let found ← readNumber fuel next
      -- What is known in `next` is computed apart from `number`, in which a variable stands.
      return { found with proof := mkAppN (.const ``read_as []) #[number, next, found.minus.number,
        found.plus.number, natural.refl next, found.proof] }
    match number.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, x, y]) =>
      let one ← readNumber fuel x
      let other ← readNumber fuel y
      return ⟨← one.plus.add other.plus, ← one.minus.add other.minus,
        mkAppN (.const ``sum_read []) #[x, y, one.minus.number, other.minus.number,
          one.plus.number, other.plus.number, one.proof, other.proof]⟩
    | (``HMul.hMul, #[_, _, _, _, x, y]) =>
      let one ← readNumber fuel x
      let other ← readNumber fuel y
      let plus ← (← one.plus.mul other.plus).add (← one.minus.mul other.minus)
      let minus ← (← one.plus.mul other.minus).add (← one.minus.mul other.plus)
      -- Two factors can be known where their product, multiplied out, is not.
      if (← settle fuel plus minus).isNone then
        if let some (size, left) ← sizeOf fuel x then
          if let some (size', right) ← sizeOf fuel y then
            let one ← Sized.of size
            let other ← Sized.of size'
            return ⟨← one.mul other, ← Sized.literal 0, mkAppN (.const ``product_of_sizes [])
              #[x, y, one.number, other.number, left, right]⟩
      return ⟨plus, minus,
        mkAppN (.const ``product_read []) #[x, y, one.minus.number, other.minus.number,
          one.plus.number, other.plus.number, one.proof, other.proof]⟩
    | (``HSub.hSub, #[_, _, _, _, x, y]) =>
      let one ← readNumber fuel x
      let other ← readNumber fuel y
      let plus ← one.plus.add other.minus
      let minus ← one.minus.add other.plus
      let some (rest, proof) ← settle fuel plus minus | whole (← Sized.unknown number)
      return ⟨plus, minus,
        mkAppN (.const ``difference_read []) #[x, y, one.minus.number, other.minus.number,
          one.plus.number, other.plus.number, rest.number, one.proof, other.proof, proof]⟩
    | (``HPow.hPow, #[_, _, _, _, base, exponent]) =>
      let isTwo ← if base.hasFVar then pure false else pure ((← numeral base) == 2)
      unless isTwo do return ← whole (← Sized.unknown number)
      let some (size, proof) ← sizeOf fuel exponent | whole (← Sized.unknown number)
      let power ← Sized.two (← Sized.of size)
      return ⟨power, ← Sized.literal 0,
        mkAppN (.const ``power_read []) #[exponent, valueOf (← read).list size, proof]⟩
    | _ =>
      if number.isFVar then
        if let some rounds ← byRound? number then return ← whole rounds
        return ← whole (← Sized.unknown number)
      let next ← whnfCore number
      if next != number then return ← readNumber fuel next
      if let some next ← unfoldDefinition? number then return ← readNumber fuel next
      let next ← computed number
      if next != number then return ← readNumber fuel next
      whole (← Sized.unknown number)

/-- What a number is without what is taken from it, where that is known: `rest + minus = plus`. -/
def settle : (fuel : Nat) → (plus minus : Sized) → Reader (Option (Sized × Expr))
  | 0, _, _ => return none
  | fuel + 1, plus, minus => do
    let some (rest, all, whole, rounds) ← around fuel plus.size minus.size | return none
    let rest ← Sized.of rest
    let one ← (← rest.add minus).add all
    let other ← plus.add whole
    unless one.size = other.size do return none
    let same := natural.trans one.number (valueOf (← read).list one.size) other.number one.proof
      (natural.symm other.number (valueOf (← read).list one.size) other.proof)
    return some (rest, mkAppN (.const ``rest_in_rounds [])
      #[minus.number, plus.number, rest.number, all.number, whole.number, rounds, same])

/-- What is left of `plus - minus`. For it the position of each round in `minus` is written with the
rounds after it. Where no position stands there, a number of rounds in `plus` is written with a
round, those after it and one more: so `n - 1` is a natural where `i` is one of `n` rounds. The sums
are of these multiples of all rounds, which are added on both sides: as a number of rounds, and as a
round with those after it and one more. The proof is that the two are the same. -/
def around : (fuel : Nat) → (plus minus : Size) → Reader (Option (Size × Sized × Sized × Expr))
  | 0, _, _ => return none
  | fuel + 1, plus, minus => do
    let (rest, minus) := Quod.Frontend.cancel plus.terms minus.terms
    if minus.terms.isEmpty then
      let none ← Sized.literal 0
      return some (.mk rest, none, none, natural.refl none.number)
    let found? ← do
      if let some (position, round, many) ← innermost? minus then
        let some (size, is) ← forRound round (sizeOf fuel many) | return none
        pure (some (minus, position, position, round, many, size, is))
      else counted? fuel (.mk rest)
    let some (within, factored, position, round, many, size, is) := found? | return none
    let count : Sized := ⟨many, size, is⟩
    let index ← Sized.unknown (← get)[position]!
    let after ← Sized.unknown (mkNatSub (mkNatSub many index.number) (mkNatLit 1))
    let every ← index.add (← after.add (← Sized.literal 1))
    let factor ← Sized.of <| .mk <|
      (within.terms.filter (·.atoms.contains (.parameter factored))).map fun term =>
        .mk term.coefficient (term.atoms.erase (.parameter factored)) term.exponent
    let some (rest, all, whole, proof) ← around fuel
        ((Size.mk rest).add (factor.size.mul every.size))
        (minus.add (factor.size.mul size)) | return none
    return some (rest, ← (← factor.mul count).add all, ← (← factor.mul every).add whole,
      mkAppN (.const ``multiple_of_rounds []) #[factor.number, many, every.number, all.number,
        whole.number, mkApp2 (.const ``rounds_are []) many (.fvar round), proof])

/-- A number of rounds that stands in a size, where the position of a round is not known either: the
size, the parameter for the number, that for the position, the round, and how many rounds there are,
with their size. The outermost such round is taken. -/
def counted? : (fuel : Nat) → (size : Size) →
    Reader (Option (Size × Nat × Nat × FVarId × Expr × Size × Expr))
  | 0, _ => return none
  | fuel + 1, size => do
    for position in [0:(← get).size] do
      let some (round, many) ← roundOf? (← get)[position]! | continue
      if let some place := (← read).before then
        if place ≤ (← round.getDecl).index then continue
      let some (count, is) ← forRound round (sizeOf fuel many) | continue
      let [.mk 1 [.parameter factored] (.mk [])] := count.terms | continue
      if size.terms.any (·.atoms.contains (.parameter factored)) then
        return some (size, factored, position, round, many, count, is)
    return none

/-- The size that a number is the value of, with the proof. -/
def sizeOf : (fuel : Nat) → (number : Expr) → Reader (Option (Size × Expr))
  | 0, _ => return none
  | fuel + 1, number => do
    let reading ← readNumber fuel number
    let some (rest, proof) ← settle fuel reading.plus reading.minus | return none
    return some (rest.size, mkAppN (.const ``is_read [])
      #[number, reading.minus.number, reading.plus.number, rest.number, reading.proof, proof])

end

/-! ## Numbers written in one way -/

/-- A list of numbers as a term. -/
def listed (numbers : Array Expr) : Expr :=
  numbers.foldr (mkApp3 (.const ``List.cons [.zero]) natural.type)
    (.app (.const ``List.nil [.zero]) natural.type)

/-- What stands for the variables in some numbers, in the order in which the variables came: a
natural for itself, and for a round its position and how many are after it. -/
def unknownsOf (numbers : Array Expr) : KernelM (Array Expr) := do
  let mut found : Array FVarId := #[]
  let mut rest := (numbers.foldl collectFVars {}).fvarIds
  repeat
    let some id := rest.back? | break
    rest := rest.pop
    if found.contains id then continue
    found := found.push id
    if let some (_, count) ← roundOf? (.proj ``Fin 0 (.fvar id)) then
      rest := rest ++ (collectFVars {} count).fvarIds
  let places ← found.mapM fun id => return ((← id.getDecl).index, id)
  (places.qsort (·.1 < ·.1)).flatMapM fun (_, id) => do
    let position := Expr.proj ``Fin 0 (.fvar id)
    if let some (_, count) ← roundOf? position then
      return #[position, mkNatSub (mkNatSub count position) (mkNatLit 1)]
    if (← computed (← id.getType)).isConstOf ``Nat then return #[.fvar id] else return #[]

/-- Reads numbers, with what gives a number and a proof about it. The list of what is not known is
put into the proof. Where the laws of sizes are not imported, nothing is read. -/
def reading (numbers : Array Expr) (read : Reader (Option (Expr × Expr)))
    (byRounds : Bool := false) : KernelM (Option (Expr × Expr)) := do
  unless (← getEnv).contains `Quod.Datum.Size.eval_literal do return none
  let start ← unknownsOf numbers
  withVariable `list (.app (.const ``List [.zero]) natural.type) fun list => do
    let (made, unknowns) ← (read.run { list, byRounds }).run start
    return made.map fun (number, proof) => (number, proof.replaceFVar list (listed unknowns))

/-- Numbers put together one after the other, and `none` where there is none. -/
def Sized.all (both : Sized → Sized → Reader Sized) (none : Nat) : List Sized → Reader Sized
  | [] => Sized.literal none
  | first :: rest => rest.foldlM both first

/-- A number that a size is the value of, written with the operations on numbers: a sum of products
with what is known at the end. -/
def written : (fuel : Nat) → (size : Size) → Reader Sized
  | 0, _ => throwError "a size that is too deep"
  | fuel + 1, size => do
    let (known, rest) := size.split
    let terms ← rest.terms.mapM fun term => do
      let coefficient ← if term.coefficient = 1 then pure [] else
        pure [← Sized.literal term.coefficient]
      let atoms ← term.atoms.mapM fun
        | .parameter position => do Sized.unknown (← get)[position]!
        | _ => throwError "a size with a table or a sum"
      let power ← if term.exponent = .zero then pure [] else
        pure [← Sized.two (← written fuel term.exponent)]
      Sized.all Sized.mul 1 (coefficient ++ atoms ++ power)
    let known ← if known = 0 then pure [] else pure [← Sized.literal known]
    Sized.all Sized.add 0 (terms ++ known)

/-- The proof that two numbers are one, closed. It stands in every position that is taken from the
one number of positions to the other, and so in the values that a program passes on. -/
def oneNumber (one other proof : Expr) : KernelM Expr :=
  closedProof (natural.equation one other) proof

/-- A number written in one way, with the proof that it is the same number. -/
def plain (number : Expr) : KernelM (Expr × Expr) := do
  unless number.hasFVar do return (mkRawNatLit (← numeral number), natural.refl number)
  if let some made := (← get).plain[number]? then return made
  let made ← reading #[number] do
    let some (size, proof) ← sizeOf deepest number | return none
    let written ← written deepest size
    unless written.size = size do return none
    let whole := valueOf (← read).list size
    return some (written.number, natural.trans number whole written.number proof
      (natural.symm written.number whole written.proof))
  let made ← match made with
    | some (written, proof) => pure (written, ← oneNumber number written proof)
    | none => pure (number, natural.refl number)
  modify fun answers => { answers with plain := answers.plain.insert number made }
  return made

/-- A number of which a part is known and a part is not, written with the known part in front. The
kernel counts by the last part of a sum, so it stops at this one. -/
def knownFirst? (number : Expr) : KernelM (Option (Expr × Expr)) := do
  unless number.hasFVar do return none
  reading #[number] do
    let some (size, proof) ← sizeOf deepest number | return none
    let (known, rest) := size.split
    if known = 0 || rest = .zero then return none
    let written ← (← Sized.literal known).add (← written deepest rest)
    unless written.size = size do return none
    let whole := valueOf (← read).list size
    return some (written.number, natural.trans number whole written.number proof
      (natural.symm written.number whole written.proof))

/-- Whether the kernel does not compute a number, since a variable stands in it. So `n - n` is such
a number too, though it is the same at each `n`. -/
def isOpen (number : Expr) : KernelM Bool := do
  unless number.hasFVar do return false
  return (← computed number).rawNatLit?.isNone

/-- A proof that two numbers are the same, where they are the values of one size. That can be so
only where the number of the rounds of a loop is read by a round of it: `i + (n - i - 1)` is a
natural where `i` is one of `n` rounds, and `2 * 2 ^ (i + (n - i - 1))` is `2 ^ n`. -/
def numbers? (one other : Expr) : KernelM (Option Expr) := do
  if one == other then return some (natural.refl one)
  if let some made? := (← get).numbers[(one, other)]? then return made?
  let both : Reader (Option (Expr × Expr)) := do
    let some (size, left) ← sizeOf deepest one | return none
    let some (size', right) ← sizeOf deepest other | return none
    unless size = size' do return none
    let whole := valueOf (← read).list size
    return some (whole, natural.trans one whole other left (natural.symm other whole right))
  let made? ← reading #[one, other] both
  let made? ← if made?.isSome then pure made? else reading #[one, other] both (byRounds := true)
  let made? ← made?.mapM fun (_, proof) => oneNumber one other proof
  modify fun answers => { answers with numbers := answers.numbers.insert (one, other) made? }
  return made?

/-- A datum computed all through, also below a variable, with each number that a variable stands in
written in one way. Where the kernel stops at another value, `value` is asked for what it is. The
state says whether there is such a number or such a value. -/
def plainly (value : Expr → KernelM (Option Expr)) :
    (fuel : Nat) → (term : Expr) → StateT Bool KernelM Expr
  | 0, term => return term
  | fuel + 1, term => do
    let whole ← computed term
    let below (name : Name) (type function : Expr) (at' : Expr → Expr) : StateT Bool KernelM Expr :=
      fun known => withVariable name type fun position => do
        let (body, known) ← (plainly value fuel (function.beta #[at' position])).run known
        return (← mkLambdaFVars #[position] body, known)
    if let .lam name type _ _ := whole then return ← below name type whole id
    if (← computed (← inferType term)).isConstOf ``Nat then
      unless term.hasFVar do return whole
      set true
      return (← plain term).1
    -- The types of the items are given at the positions below the number of items.
    if let (``Quod.Datum.GroundTy.sequence, #[count, items]) := whole.getAppFnArgs then
      let (length, is) ← plain count
      if count.hasFVar then set true
      let there := mkApp4 (.const ``Fin.cast []) length count (natural.symm count length is)
      return mkApp2 whole.getAppFn length
        (← below `position (.app (.const ``Fin []) length) (← computed items) there)
    let some (_, parameters, fields) ← constructor? whole |
      let some found ← value whole | return term
      if (← constructor? found).isNone then return term
      set true
      return ← plainly value fuel found
    return mkAppN whole.getAppFn (parameters ++ (← fields.mapM (plainly value fuel)))

/-- Whether this is the type of data in which numbers can stand, by which types are written. -/
def isData (type : Expr) : Bool :=
  let one (type : Expr) : Bool := type.isConstOf ``Nat || type.isConstOf ``Quod.Datum.GroundTy
  one type || (type.isAppOfArity ``List 1 && one type.appArg!)

/-- A proof that a position is below a number: the position is a variable of so many, or what is
left of the number without the position and one more is the value of a size, or the kernel computes
it. -/
def below? (position count : Expr) : KernelM (Option Expr) := do
  let statement := mkApp4 (.const ``LT.lt [.zero]) (.const ``Nat []) (.const ``instLTNat [])
    position count
  let round? := match ← computed position with
    | .app (.app (.const ``Fin.val _) _) round | .proj ``Fin 0 round => some round
    | _ => none
  if let some round := round? then
    let .app (.const ``Fin _) bound ← computed (← inferType round) | return none
    if let some equal ← numbers? bound count then
      return some (mkApp5 (.const ``Nat.lt_of_lt_of_eq []) position bound count
        (mkApp2 (.const ``Fin.isLt []) bound round) equal)
  if position.hasFVar || count.hasFVar then
    let made ← reading #[position, count] do
      let whole ← readNumber deepest count
      let part ← readNumber deepest position
      let plus ← whole.plus.add part.minus
      let minus ← (← whole.minus.add part.plus).add (← Sized.literal 1)
      let some (rest, proof) ← settle deepest plus minus | return none
      return some (count, mkAppN (.const ``below_read []) #[count, position, whole.minus.number,
        part.minus.number, whole.plus.number, part.plus.number, rest.number, whole.proof,
        part.proof, proof])
    return ← made.mapM fun (_, proof) => closedProof statement proof
  decided? statement (mkApp2 (.const ``Nat.decLt []) position count)

end

end QuodTests.KernelCases
