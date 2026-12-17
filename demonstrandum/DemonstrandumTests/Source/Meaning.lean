module

meta import Demonstrandum.Source.Meaning
meta import DemonstrandumTests.Support.Sources
meta import DemonstrandumTests.Support.Walk

/-!
The live code of a group against the meaning of the group's local description, by a walk of
the two processes side by side, which is the proved statement
(`Quod.Datum.ResolvedDescription.program_run`) at these
instances: every group of the roles of each description, one out of order and one that names a
role twice, at values of the declared types and of others, and at naturals and values that are
one too few and one too many. The descriptions are those of the tests of the source and some
more: a message in private and a branch among two roles, a branch in a loop, a loop in a loop,
a call in a loop, in an arm and of a description that calls another, a call whose players are
not the caller's roles in order, an operation of a role's own, and an oracle message; and,
since a list in the wrong order is the mistake to expect, a loop that carries two values of two
types and a branch that yields two, each read afterwards, and a call of a child whose roles
have witnesses and results of two types, which the caller's roles end with. A linked
description whose code is not checked is outside the statement: a control has one filler too
many, and its code calls the filler where the meaning calls the child. The addresses of the
roles are told apart from the naturals: a role that sends in private runs otherwise at other
addresses, and a verifier that only hears alike.
-/

namespace DemonstrandumTests.Source.Meaning

open Demonstrandum Quod.Datum DemonstrandumTests.Sources DemonstrandumTests.Walk

meta section

/-- The roles of a linked description. -/
def rolesOf : ResolvedDescription → Nat
  | .mk source .. => source.signature.roles.length

/-- Walks the live code of every group against the meaning of the description for the group:
the ends compared, or the first difference. A group at which no end is compared is a
difference. -/
def tied {vocabulary : Vocabulary} (I : Interpretation vocabulary) (root : ResolvedDescription)
    (sizes : List Nat) (inputs replies : List (Val I.carrier)) (depth : Nat := 5) :
    Except String Nat :=
  let roles := rolesOf root
  let addresses := (List.range roles).map (· + 10)
  let groups := sublists (List.range roles) ++ [(List.range roles).reverse, [0, 0]]
  groups.foldlM (init := 0) fun total group =>
    match root.program? vocabulary (.live group) with
    | none => throw s!"{group}: no program"
    | some program =>
      let count := group.eraseDups.length + 1
      let right := (listsOf inputs count ++ listsOf inputs (count - 1) ++
        listsOf (inputs.take 1) (count + 1)).map ((sizes ++ addresses, ·))
      let wrong := [(sizes ++ addresses.dropLast, inputs.take 1 |>.flatMap (List.replicate count)),
        (sizes ++ addresses ++ [4], inputs.take 1 |>.flatMap (List.replicate count))]
      (right ++ wrong).foldlM (init := 0) (fun compared (naturals, values) =>
        (compared + ·) <$> agree (fun _ _ _ => false) replies depth s!"{group} {naturals}"
          (meaning I program naturals values) (root.run I group naturals values)) >>= fun
        | 0 => throw s!"{group}: no end compared"
        | compared => pure (total + compared)

abbrev I := interpretation

/-- Values that a claim, a witness or a reply may be. -/
def values : List (Val I.carrier) :=
  [.tuple [], .bool true, .bool false, .nat 2, .inject 1 (.bool true),
    .sequence #[.bool true, .bool false]]

/-! ## The descriptions of the tests of the source -/

#guard agreed (tied I challengeLinked [] values values)
#guard agreed (tied I (alone branches) [] values values)
#guard agreed (tied I (alone twoCoins) [] values values)
#guard agreed (tied I (alone rounds) [2] values values)
#guard agreed (tied I (alone rounds) [0] values values)
#guard agreed (tied I echoLinked [2] values values)
#guard agreed (tied I (alone onClaim) [] values values)
#guard agreed (tied I (alone stopping) [] values values)
#guard agreed (tied I sharedCallLinked [] values values)
#guard agreed (tied I carriedLoopLinked [2] values values)
#guard agreed (tied I overLoopLinked [2] values values)
#guard agreed (tied I yieldingBranchLinked [] values values)
#guard agreed (tied I (alone naturalBranch) [] values values)
#guard agreed (tied I countedCallerLinked [] values values)
#guard agreed (tied I (alone twoVerifiers) [] (values.take 3) values 4)
#guard agreed (tied I callerLinked [] values values)
#guard agreed (tied I (alone ownStep) [] values values)
#guard agreed (tied I (alone computedBranch) [] values values)

/-! ## Controls: the walk tells two processes apart -/

/-- The live code of one group against the meaning for another. -/
def crossed (root : ResolvedDescription) (group other : List Nat) (naturals : List Nat)
    (inputs : List (Val I.carrier)) : Except String Nat :=
  match root.program? vocabulary (.live group) with
  | none => throw "no program"
  | some program =>
    agree (fun _ _ _ => false) values 5 "" (meaning I program naturals inputs)
      (root.run I other naturals inputs)

-- The verifier draws where the prover says.
#guard crossed challengeLinked [1] [0] [10, 11] [.tuple [], .bool true] =
  .error ": two operations"
-- One natural more is a fault of the code; the meaning at the right count runs.
#guard (match challengeLinked.program? vocabulary (.live [1]) with
  | some program =>
    agree (fun _ _ _ => false) values 5 "" (meaning I program [10, 11, 4] [.tuple [], .tuple []])
      (challengeLinked.run I [1] [10, 11] [.tuple [], .tuple []])
  | none => .ok 0) = .error ": fault against an operation"
-- A value that the prover cannot say is a fault at both; the walk compares the one end.
#guard crossed challengeLinked [0] [0] [10, 11] [.tuple [], .nat 2] = .ok 1

/-! ## More descriptions -/

/-- A prover that sends to role 1 in private. -/
def talker : Role := ⟨false, .bool, unit, ⟨[], []⟩, [Core.send.key], [1]⟩

/-- A prover that sends to role 0 in private. -/
def listener : Role := ⟨false, unit, unit, ⟨[], []⟩, [Core.send.key], [0]⟩

/-- A message in private, then a branch among the two provers on it: one arm computes a bit
of one role and sends it back, the other sends the bit again. Then the verifier draws and the
first prover says what the branch yields. -/
def privateTalk : Description :=
  described [talker, listener, verifier] unit (.tuple [.bool, .bool])
    [.sendTo 0 1 .bool 2,
      .branch (.roles [0, 1]) .boolean 0 [⟨.roles [0, 1], .bool⟩]
        [.mk [.own 1 (.compute .bool (.boolean false)), .sendTo 1 0 .bool 0] [0],
          .mk [.sendTo 0 1 .bool 0] [0]],
      .coin 2 .bool, .send 0 .bool 1, .shared (.compute unit (.tuple []))] [0, 0, 0, 0]

/-- A loop that carries a public bit, whose round is a coin and a branch among everyone on it
that yields the next bit: false, or a bit that the prover says. -/
def loopBranch : Description :=
  described [proverBit, verifier] unit
    (.tuple [.sequence (.tuple [.bool, .variant [.tuple [], .tuple [.bool]]]) (.parameter 0)])
    [.shared (.compute .bool (.boolean true)),
      .loop (.parameter 0) [⟨.everyone, .bool, 0⟩] []
        (.mk [.coin 1 .bool,
          .branch .everyone .boolean 0 [⟨.everyone, .bool⟩]
            [.mk [.shared (.compute .bool (.boolean false))] [0], .mk [.send 0 .bool 4] [0]]] [0]),
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1)

/-- A loop whose round is a call of `child`. -/
def loopCaller : Description :=
  described [prover, verifier] unit
    (.tuple [.sequence (.tuple [.tuple [unit, .bool]]) (.parameter 0)])
    [.loop (.parameter 0) [] []
        (.mk [.invoke 0 [] [0, 1] 2 [1, 0] unit [unit, unit] (.tuple [unit, .bool])] []),
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1)
    (protocols := [child.signature])

/-- A call of `child` whose prover is the second of the caller's two provers. -/
def otherCaller : Description :=
  described [prover, prover, verifier] unit (.tuple [.tuple [unit, .bool]])
    [.invoke 0 [] [1, 2] 3 [1, 0] unit [unit, unit] (.tuple [unit, .bool])] [2, 6, 1, 0]
    (protocols := [child.signature])

/-- A call of `caller`, which calls `child`. -/
def grandCaller : Description :=
  described [prover, verifier] unit (.tuple [.tuple [.tuple [unit, .bool]]])
    [.invoke 0 [] [0, 1] 2 [1, 0] unit [unit, unit] (.tuple [.tuple [unit, .bool]])] [2, 1, 0]
    (protocols := [caller.signature])

/-- A coin selects whether `child` is called. -/
def branchCaller : Description :=
  described [prover, verifier] unit
    (.tuple [.bool, .variant [.tuple [], .tuple [.tuple [unit, .bool]]]])
    [.coin 1 .bool,
      .branch .everyone .boolean 0 []
        [.mk [] [], .mk [.invoke 0 [] [0, 1] 3 [2, 1] unit [unit, unit] (.tuple [unit, .bool])] []],
      .shared (.compute unit (.tuple []))] [0, 0, 0] (protocols := [child.signature])

/-- The prover samples a bit by an operation of its own, and says it. -/
def ownSample : Description :=
  described [{ proverBit with own := ⟨[Core.sample.key], []⟩ }, verifier] unit
    (.tuple [.bool, .bool])
    [.perform 0 .bool Core.sample.key ⟨[], [.bool]⟩ [], .send 0 .bool 0, .coin 1 .bool,
      .shared (.compute unit (.tuple []))] [0, 0, 0]

#guard agreed (tied I (alone privateTalk) [] (values.take 3) values 4)

-- The addresses of the roles reach a private send: the prover that sends in private runs
-- otherwise at other addresses, and the same at its own. The verifier beside it, which only
-- hears, runs alike at the two lists.
#guard agree (fun _ _ _ => false) values 5 ""
  ((alone privateTalk).run I [0] [10, 11, 12] [.tuple [], .bool true])
  ((alone privateTalk).run I [0] [0, 1, 2] [.tuple [], .bool true]) = .error ": two operations"
#guard agreed (agree (fun _ _ _ => false) values 5 ""
  ((alone privateTalk).run I [0] [10, 11, 12] [.tuple [], .bool true])
  ((alone privateTalk).run I [0] [10, 11, 12] [.tuple [], .bool true]))
#guard agreed (agree (fun _ _ _ => false) values 5 ""
  ((alone privateTalk).run I [2] [10, 11, 12] [.tuple [], .tuple []])
  ((alone privateTalk).run I [2] [0, 1, 2] [.tuple [], .tuple []]))
#guard agreed (tied I (alone loopBranch) [2] values values)
#guard agreed (tied I (.mk loopCaller 0 [] [] [] [] [(alone child, [])]) [2] values values)
#guard agreed (tied I (.mk otherCaller 0 [] [] [] [] [(alone child, [])]) [] (values.take 3)
  values 4)
#guard agreed (tied I (.mk grandCaller 0 [] [] [] [] [(callerLinked, [])]) [] values values)
#guard agreed (tied I (.mk branchCaller 0 [] [] [] [] [(alone child, [])]) [] values values)
#guard agreed (tied I (alone ownSample) [] values values)

/-! ## Orders -/

/-- A loop over a said sequence that carries a bit and a natural: each round the verifier
draws a bit, and the carried bit becomes whether it equals the round's item. After the loop the
prover says the last bit and the last natural. -/
def twoCarried : Description :=
  described [{ proverBit with witness := .sequence .bool (.parameter 0) }, verifier] unit
    (.tuple [.sequence .bool (.parameter 0), .sequence (.tuple [.bool]) (.parameter 0), .bool,
      .nat])
    [.send 0 (.sequence .bool (.parameter 0)) 1,
      .shared (.compute .bool (.boolean true)),
      .shared (.compute .nat (.natural (.literal 5))),
      .loop (.parameter 0) [⟨.everyone, .bool, 1⟩, ⟨.everyone, .nat, 0⟩] [2]
        (.mk [.coin 1 .bool, .shared (.call .bool 0 [] [3, 0])] [0, 2]),
      .send 0 .bool 2, .send 0 .nat 2,
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 1) (slots := [equal.signature])

/-- A branch among everyone on a coin that yields a bit and a natural, which the prover says
afterwards. -/
def twoResults : Description :=
  described [proverBit, verifier] unit
    (.tuple [.bool, .variant [.tuple [], .tuple [.bool]], .nat, .bool])
    [.coin 1 .bool,
      .branch .everyone .boolean 0 [⟨.everyone, .bool⟩, ⟨.everyone, .nat⟩]
        [.mk [.shared (.compute .bool (.boolean false)),
            .shared (.compute .nat (.natural (.literal 3)))] [1, 0],
          .mk [.send 0 .bool 2, .shared (.compute .nat (.natural (.literal 4)))] [1, 0]],
      .send 0 .nat 0, .send 0 .bool 2,
      .shared (.compute unit (.tuple []))] [0, 0, 0]

/-- A prover whose witness is a bit and which ends with a natural. -/
def keeper : Role := ⟨false, .bool, .nat, ⟨[], []⟩, [Core.send.key], []⟩

/-- A verifier whose witness is a natural and which ends with a bit. -/
def drawer : Role := ⟨true, .nat, .bool, ⟨[], []⟩, [Core.coin.key], []⟩

/-- The prover says its witness, the verifier draws, and each role computes what it ends with;
the output is the said bit. -/
def richChild : Description :=
  described [keeper, drawer] unit (.tuple [.bool, .bool])
    [.send 0 .bool 1, .coin 1 .bool, .own 0 (.compute .nat (.natural (.literal 9))),
      .own 1 (.compute .bool (.boolean true))] [3, 1, 0] (output := .bool)

/-- A call of `richChild`, after which the prover says the natural that it ended the child
with; each role ends with what it ended the child with. -/
def richCaller : Description :=
  described [keeper, drawer] unit (.tuple [.tuple [.bool, .bool], .nat])
    [.invoke 0 [] [0, 1] 2 [1, 0] .bool [.nat, .bool] (.tuple [.bool, .bool]),
      .send 0 .nat 1] [3, 2, 1] (output := .bool) (protocols := [richChild.signature])

/-- A loop whose round is a loop of coins and then a said bit. -/
def nestedLoop : Description :=
  described [proverBit, verifier] unit
    (.tuple [.sequence (.tuple [.sequence (.tuple [.bool]) (.parameter 1), .bool]) (.parameter 0)])
    [.loop (.parameter 0) [] []
        (.mk [.loop (.parameter 1) [] [] (.mk [.coin 1 .bool] []), .send 0 .bool 2] []),
      .shared (.compute unit (.tuple []))] [0, 0, 0] (naturals := 2)

/-- `countedCaller` in an instance with one natural, which is the natural of the child's
instance. -/
def leadingCaller : ResolvedDescription :=
  .mk countedCaller 1 [] [] [(.mk holds 0 [] [] [] [], [])] []
    [(.mk countedChild 1 [] [] [] [] [], [.parameter 0])]

#guard agreed (tied I (.mk twoCarried 0 [] [] [(.mk equal 0 [] [] [] [], [])] [] []) [2] values
  values)
#guard agreed (tied I (alone twoResults) [] values values)
#guard agreed (tied I (.mk richCaller 0 [] [] [] [] [(alone richChild, [])]) [] values values)
#guard agreed (tied I (alone nestedLoop) [2, 1] values values)
#guard agreed (tied I leadingCaller [5] values values)

/-! ## A control: code that is not checked -/

/-- `caller` linked with a filler of a slot that it does not declare: code is emitted for it,
and is not checked. -/
def surplus : ResolvedDescription :=
  .mk caller 0 [] [] [(.mk holds 0 [] [] [] [], [])] [] [(alone child, [])]

#guard (surplus.program? vocabulary (.live [1])).isNone
-- Nor is the code of a description that calls it: the check reaches every instance.
#guard ((ResolvedDescription.mk grandCaller 0 [] [] [] [] [(surplus, [])]).program? vocabulary
  (.live [1])).isNone
-- The emitted code calls the filler where the meaning calls the child.
#guard (match surplus.emit (.live [1]) with
  | .ok program =>
    agree (fun _ _ _ => false) values 5 "" (meaning I program [10, 11] [.tuple [], .tuple []])
      (surplus.run I [1] [10, 11] [.tuple [], .tuple []])
  | .error _ => .ok 0) = .error ": fault against an operation"

/-! ## An oracle message -/

/-- A kind of oracle message: a word of bits, read at a position. -/
def word : KindDecl where
  key := key% "word"
  statics := ⟨1, []⟩
  payload := .sequence .bool (.parameter 0)
  index := .bounded (.parameter 0)
  answer := .bool
  read := Core.sequenceItem.key
  readArgs := ⟨[.parameter 0], [.bool]⟩

/-- The vocabulary with the kind. -/
abbrev worded : Vocabulary := ⟨[], [], [], [word]⟩

/-- An interpretation of it. -/
def model : Interpretation worded where
  checked := rfl
  carrier := fun _ => Unit
  inhabited := fun _ => ⟨()⟩
  functions := ()
  formats := DemonstrandumTests.unwritten _
  readers := ReadersAligned.of_check rfl

/-- The prover says a word of two bits as an oracle message; the verifier draws a bit. -/
def oracle : Description where
  vocabulary := worded
  families := []
  interfaces := []
  slots := []
  packages := []
  protocols := []
  signature := {
    naturals := 0
    roles := [⟨false, .sequence .bool (.literal 2), Core.unit, ⟨[], []⟩,
                [.fixed (.ofKind word.key .send)], []⟩,
              ⟨true, Core.unit, Core.unit, ⟨[], []⟩, [Core.coin.key], []⟩]
    claim := Core.unit
    output := Core.unit
    transcript := .tuple [.handle word.key [.literal 2] [], .bool]
    decisionInterface := ⟨[], []⟩ }
  body := .mk [
    .sendOracle 0 word.key ⟨[.literal 2], []⟩ 1,
    .coin 1 .bool,
    .shared (.compute Core.unit (.tuple []))] [0, 0, 0]

/-- Values that a claim, a witness or a reply may be, with handles of the kind. -/
def wordValues : List (Val model.carrier) :=
  [.tuple [], .bool true, .sequence #[.bool true, .bool false], .handle word.key [2] [] 0,
    .handle word.key [2] [] 1, .handle word.key [3] [] 0]

#guard agreed (tied model (.mk oracle 0 [] [] [] [] []) [] wordValues wordValues)

end

end DemonstrandumTests.Source.Meaning
