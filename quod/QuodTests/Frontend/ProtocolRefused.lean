module

import Quod.Frontend.File
import QuodTests.Description.Sumcheck
import QuodTests.Support.GivenVocabulary
import QuodTests.Support.KernelRfl
import QuodTests.Support.SourceText

/-!
# Texts of protocols that are refused

Each text breaks one rule of the protocols, and the test gives the stage, the rule and, with the
mark `¶`, the place. The kernel decides each.
-/

namespace QuodTests.Frontend.ProtocolRefused

open Quod.Datum Quod.Frontend

/-- The vocabulary of the tests: a field, a kind of oracle message, and one operation. -/
def vocabulary : Vocabulary :=
  { Description.Sumcheck.vocabulary with
    operations := [⟨.declared key% "hash", ⟨0, [.data]⟩, [.parameter 0 []],
      .primitive key% "field"⟩] }

/-- Whether a module with these lines is refused where the mark stands. -/
def refused (stage : Stage) (rule : Rule) (marked : List Nat) : Bool :=
  refusedBeside vocabulary stage rule marked

/-- Whether a module with these lines is accepted. -/
def accepted (lines : List Nat) : Bool :=
  (valueOf (fun _ => ()) (readBeside vocabulary ((characters% "module m\n") ++ lines))).isSome

/-! ## Who computes -/

example : refused .protocol .notPublic
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a = field::mul(¶x, y)") := by kernel_rfl

example : refused .protocol .notPublic
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a @all = field::mul(y, ¶x)") := by kernel_rfl

example : refused .protocol .notHeld
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    V:
        a = field::mul(y, ¶x)") := by kernel_rfl

example : refused .protocol .notHeld
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a @V = field::mul(¶x, y)") := by kernel_rfl

-- What was sent in private is of the two roles alone.
example : refused .protocol .notHeld
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send x privately to P
    b <- send ¶a from V to all") := by kernel_rfl

-- A new name for a value is of a role that holds the value.
example : refused .protocol .notHeld
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a @V = ¶x") := by kernel_rfl

-- A name that is marked is of that role alone, also where the value is public.
example : refused .protocol .notHeld
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    b @P = y
    a @V = field::mul(¶b, y)") := by kernel_rfl

example : refused .protocol .someHold
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a @¶(S, P) = field::mul(y, y)") := by kernel_rfl

example : refused .protocol .actor
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶r <- sample field") := by kernel_rfl

example : refused .protocol .actor
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶r <- ask hash<field>(y)") := by kernel_rfl

example : refused .name (.unknown .role)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a @¶Q = field::mul(y, y)") := by kernel_rfl

example : refused .name (.unknown .role)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶Q:
        a = field::mul(y, y)") := by kernel_rfl

example : refused .name (.unknown .value)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    P:
        a = field::mul(y, ¶b)") := by kernel_rfl

/-! ## Names -/

-- A role's name is no name of a value.
example : refused .name .used
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶P = field::mul(y, y)") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(¶P: field @P):
    a <- send P to V") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t<P: nat> roles(¶P, public V)(x: index<P> @P):
    a <- send x to V") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶x <- draw field from V to P") := by kernel_rfl

example : refused .name .neverUpdated
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    mut ¶a @P = x
    b <- send a to V") := by kernel_rfl

-- What the body of a loop gives is read and updated in the body.
example : refused .name .neverUpdated
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    for i in 0..3:
        mut ¶k = y
        a <- send field::mul(k, x) to V") := by kernel_rfl

example : refused .name .idle
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    for i in 0..3:
        ¶k = y
        a <- send x to V") := by kernel_rfl

-- The name of a role, a port, a result or a loop is no name of a declaration, and a result has a
-- name of its own.
example : refused .name .used
    (characters% "def g(x: field) -> field = given
protocol t roles(¶g, public V)(x: field @g):
    a <- send x to V") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(¶field: field @P):
    a <- send field to V") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(¶t: field @P):
    a <- send t to V") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t<¶hash: nat> roles(P, public V)(x: index<hash> @P):
    a <- send x to V") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(x: [field for ¶P in 0..2] @P):
    a <- send x to V") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(y: field @all) -> ¶P: field @all:
    return y") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(y: field @all) -> ¶y: field @all:
    return y") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t<n: nat> roles(P, public V)(y: index<n> @all) -> ¶n: index<n> @all:
    return y") := by kernel_rfl

example : refused .name .used
    (characters% "protocol t roles(P, public V)(y: field @all) -> ¶hash: field @all:
    return y") := by kernel_rfl

example : refused .tree .twice
    (characters% "protocol t roles(P, public V)(y: field @all) -> (z: field @all, ¶z: field @P):
    return (y, y)") := by kernel_rfl

-- Two protocols have two names.
example : refused .name .used
    (characters% "protocol c roles(P, public V)(x: field @P):
    a <- send x to V

protocol ¶c roles(P, public V)(x: field @P):
    a <- send x to V") := by kernel_rfl

-- The name of a protocol is no name of a value.
example : refused .name .used
    (characters% "protocol c roles(P, public V)(x: field @P):
    a <- send x to V

protocol t roles(P, public V)(x: field @P):
    ¶c <- send x to V") := by kernel_rfl

example : refused .name .idle
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶a @P = x
    b <- send x to V") := by kernel_rfl

example : refused .name .fixed
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a = field::mul(y, y)
    ¶a := y") := by kernel_rfl

/-! ## Messages and coins -/

-- Two roles hold a sequence that a loop gives item by item: one of them takes the part.
example : refused .protocol .twoHolders
    (characters% "protocol t<n: nat> roles(S, P, public V)(xs: [field; n] @S, y: field @all):
    (a, b) <- send (xs, xs) privately to P
    for i in 0..n:
        c <- send field::mul(¶a[i], y) from P to all
    d <- send b from P to all") := by kernel_rfl

-- Everyone holds the value.
example : refused .protocol .whose
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send ¶y to V") := by kernel_rfl

-- Two roles hold the value.
example : refused .protocol .whose
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send x privately to P
    b <- send ¶a to V") := by kernel_rfl

-- No role holds both parts.
example : refused .protocol .whose
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- draw field from V to P
    b @V = field::mul(a, y)
    c <- send ¶(b, x) to V") := by kernel_rfl

-- A value that is refused for a reason of its own is refused for that reason.
example : refused .name (.unknown .value)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send field::mul(y, ¶b) to V") := by kernel_rfl

example : refused .protocol .receiver
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send x to ¶P") := by kernel_rfl

example : refused .protocol .receiver
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- draw field from V to ¶V") := by kernel_rfl

example : refused .protocol .receiver
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send x privately to ¶S") := by kernel_rfl

example : refused .protocol .someHear
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send x to ¶V") := by kernel_rfl

example : refused .protocol .someHear
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- draw field from V to ¶P") := by kernel_rfl

example : refused .protocol .privateTo
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send x privately to ¶V") := by kernel_rfl

example : refused .protocol .privateTo
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send x privately to ¶all") := by kernel_rfl

example : refused .protocol .privateTo
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send y from V privately to ¶P") := by kernel_rfl

example : refused .protocol .privateOracle
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    a <- send [x, x] privately to P as oracle ¶codeword<2, field>") := by kernel_rfl

example : refused .type .kind
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send [x, x] to V as oracle ¶3") := by kernel_rfl

example : refused .name (.unknown .kind)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send [x, x] to V as oracle ¶tree<2, field>") := by kernel_rfl

example : refused .protocol .drawer
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- draw field from ¶P to V") := by kernel_rfl

example : refused .name (.unknown .role)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send x from ¶Q to V") := by kernel_rfl

example : refused .name (.unknown .role)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send x to ¶Q") := by kernel_rfl

example : refused .name (.unknown .type)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- draw ¶colour from V to P") := by kernel_rfl

/-! ## Checks -/

example : refused .protocol .checker
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    guard @¶P y == y") := by kernel_rfl

-- No role is the one public verifier.
example : refused .protocol .checker
    (characters% "protocol t roles(public A, public B)(y: field @all):
    guard @¶A y == y") := by kernel_rfl

example : refused .protocol .notPublic
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    guard @V y == ¶x") := by kernel_rfl

-- The verifier's own values are not public.
example : refused .protocol .notPublic
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    b @V = field::mul(y, y)
    guard @V ¶b == y") := by kernel_rfl

example : refused .type .truth
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    guard @V ¶field::mul(y, y)") := by kernel_rfl

example : refused .code .noReturn
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    guard @V:
        ¶a = field::mul(y, y)") := by kernel_rfl

/-! ## Loops -/

example : refused .protocol .quietLoop
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶for i in 0..3:
        a = field::mul(y, y)") := by kernel_rfl

example : refused .protocol .unsaid
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    for i in 0..3 collect (all_a = ¶a):
        a = field::mul(y, y)
        b <- draw field from V to P") := by kernel_rfl

-- A private message is not in the transcript.
example : refused .protocol .unsaid
    (characters% "protocol t roles(S, P, public V)(y: field @all, x: field @S):
    for i in 0..3 collect (all_a = ¶a):
        a <- send x privately to P") := by kernel_rfl

-- The name is of one role.
example : refused .protocol .unsaid
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    for i in 0..3 collect (all_a = ¶b):
        a <- draw field from V to P
        b @P = a") := by kernel_rfl

example : refused .protocol .updater
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    mut a @P = x
    P:
        a := field::mul(a, x)
    ¶a := y") := by kernel_rfl

example : refused .protocol .updater
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    mut a = y
    P:
        ¶a := x") := by kernel_rfl

example : refused .protocol .updater
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    mut a @P = x
    V:
        ¶a := y") := by kernel_rfl

example : refused .protocol .notHeld
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    mut a @P = x
    b <- draw field from V to P
    c @V = field::mul(b, y)
    P:
        a := ¶c") := by kernel_rfl

example : refused .code .notCarried
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    mut a = y
    a := field::mul(a, a)
    for i in 0..3 carry (¶a: field):
        b <- send field::mul(a, x) to V") := by kernel_rfl

example : refused .type .sequence
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    for i in 0..3:
        b <- send field::mul(y¶[i], x) to V") := by kernel_rfl

example : refused .name (.unknown .value)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    for i in 0..3:
        b <- send x to V
    guard @V ¶b == y") := by kernel_rfl

/-! ## Calls -/

example : refused .name (.unknown .protocol)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    () <- ¶d(y, x)") := by kernel_rfl

-- A protocol does not call itself.
example : refused .name (.unknown .protocol)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    () <- ¶t(y, x)") := by kernel_rfl

example : refused .protocol .player
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(A, public V)(y: field @all, x: field @A):
    z <- ¶c(y, x)") := by kernel_rfl

example : refused .name (.unknown .role)
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- c(y, x) roles (¶Q = P)") := by kernel_rfl

example : refused .name (.unknown .role)
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- c(y, x) roles (P = ¶Q)") := by kernel_rfl

example : refused .type (.arguments 2)
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- ¶c(y)") := by kernel_rfl

example : refused .type (.statics 0)
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- ¶c<3>(y, x)") := by kernel_rfl

example : refused .type .argument
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- c(y, ¶(x, x))") := by kernel_rfl

example : refused .protocol .notPublic
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- c(¶x, x)") := by kernel_rfl

example : refused .protocol .notHeld
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- c(y, ¶x) roles (P = V, V = P)") := by kernel_rfl

example : refused .protocol (.results 1)
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶() <- c(y, x)") := by kernel_rfl

example : refused .protocol (.results 1)
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶(a, b) <- c(y, x)") := by kernel_rfl

-- What the prover gets is of the prover.
example : refused .protocol .notPublic
    (characters% "protocol c roles(P, public V)(y: field @all, x: field @P) -> z: field @P:
    a <- send x to V
    return a

protocol t roles(P, public V)(y: field @all, x: field @P):
    z <- c(y, x)
    b = field::mul(¶z, y)") := by kernel_rfl

/-! ## Results -/

example : refused .code .noReturn
    (characters% "protocol ¶t roles(P, public V)(y: field @all) -> z: field @all:
    a <- send y from P to V") := by kernel_rfl

example : refused .code .returnLast
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    ¶return y
    a <- send x to V") := by kernel_rfl

example : refused .protocol (.results 0)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send x to V
    ¶return a") := by kernel_rfl

example : refused .protocol (.results 2)
    (characters% "protocol t roles(P, public V)(y: field @all) -> (z: field @all, w: field @P):
    ¶return y") := by kernel_rfl

example : refused .type .gives
    (characters% "protocol t roles(P, public V)(y: field @all) -> z: bool @all:
    return ¶y") := by kernel_rfl

-- Results are in the order of the head. A name that the head gives to another result is refused.
example : refused .protocol .otherResult
    (characters% "protocol t roles(P, public V)(y: field @all) -> (b: field @all, a: field @all):
    a = field::mul(y, y)
    b = field::add(y, y)
    return (¶a, b)") := by kernel_rfl

-- A body may give a value the name of the result that it is returned for.
example : valueOf (·.protocols.length) (readBeside vocabulary (characters% "module m
protocol t roles(P, public V)(y: field @all) -> (b: field @all, a: field @all):
    a = field::mul(y, y)
    return (y, a)")) = some 1 := by kernel_rfl

example : refused .protocol .notPublic
    (characters% "protocol t roles(P, public V)(x: field @P) -> z: field @all:
    return ¶x") := by kernel_rfl

example : refused .protocol .notHeld
    (characters% "protocol t roles(P, public V)(x: field @P) -> z: field @V:
    return ¶x") := by kernel_rfl

-- `_` can stand for one of several results, and a name that nothing reads is refused.
example : refused .name .idle
    (characters% "protocol c roles(P, public V)(x: field @P) -> (a: field @all, b: field @P):
    m <- send x to V
    return (m, x)

protocol t roles(P, public V)(x: field @P):
    (¶a, b) <- c(x)
    d <- send b to V") := by kernel_rfl

/-! ## What is said, drawn and sampled -/

-- The values of the type of a coin can be drawn, and so can those of the type of a sample. A type
-- that is empty at a value of the static naturals has no coin.
example : refused .type (.ofClass .coin)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- draw ¶bytes from V to P") := by kernel_rfl

example : refused .type (.ofClass .coin)
    (characters% "protocol t<n: nat> roles(P, public V)(y: field @all, x: field @P):
    a <- draw ¶index<n> from V to P") := by kernel_rfl

example : accepted (characters% "protocol t<n: nat> roles(P, public V)(y: field @all, x: field @P):
    a <- draw index<n + 1> from V to P
    b <- draw index<2 ^ n> from V to P
    c <- draw ([field; n], bool) from V to P") := by kernel_rfl

example : refused .type (.ofClass .coin)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a @P <- sample ¶bytes") := by kernel_rfl

example : refused .type (.ofClass .coin)
    (characters% "protocol t<n: nat> roles(P, public V)(y: field @all, x: field @P):
    a @P <- sample ¶index<n>") := by kernel_rfl

example : accepted (characters% "protocol t<n: nat> roles(P, public V)(y: field @all, x: field @P):
    a @P <- sample index<n + 1>") := by kernel_rfl

-- What is sent as it is, and what is sent in private, is data.
example : refused .type (.ofClass .data)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send [x, x] to V as oracle codeword<2, field>
    b <- send ¶a from P to V") := by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "protocol t roles(S, P, public V)(w: Oracle<codeword<2, field>> @S):
    a <- send ¶w from S privately to P") := by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "protocol t<n: nat> roles(P, public V)(x: index<n> @P):
    a <- send ¶x to V") := by kernel_rfl

example : accepted (characters% "protocol t<n: nat> roles(S, P, public V)(x: index<n + 1> @P):
    a <- send x from P to all
    b <- send x from P privately to S") := by kernel_rfl

-- An oracle message has the type that its kind says, and the kind takes types of its classes.
example : refused .type .gives
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send ¶[x] to V as oracle codeword<2, field>") := by kernel_rfl

example : refused .type (.ofClass .data)
    (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send [x, x] to V as oracle codeword<2, ¶Oracle<codeword<2, field>>>") := by kernel_rfl

example : accepted (characters% "protocol t roles(P, public V)(y: field @all, x: field @P):
    a <- send [x, x] to V as oracle codeword<2, field>") := by kernel_rfl

/-! ## The check of the datum

The description is checked at the end, at the vocabulary around the text. Here this declares one
type twice, which is no rule of the text. No units give such a vocabulary, so the declarations of
the text are read in it by themselves. -/

example : refusedIn (fun text => do
      declareAll { vocabulary := { vocabulary with types := vocabulary.types ++ vocabulary.types } }
        (← parse text).items)
    .code (.check (.order "types")) (characters% "protocol ¶t roles(P, public V)(x: field @P):
    a <- send x to V") := by kernel_rfl

/-! ## Definitions have no roles -/

example : refused .code .ofProtocol
    (characters% "def f(x: field) -> field:
    ¶a <- send x to V
    return a") := by kernel_rfl

end QuodTests.Frontend.ProtocolRefused
