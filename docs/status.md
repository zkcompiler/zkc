# Status

## Active Core build

The compiler admits named functions and protocols in definition order. On valid inputs satisfying
a function's declared requirements, admission proves its summary and recorded bounds. Protocol
admission checks each role's projected body. The public role-safety theorem excludes an
undefined stop for valid inputs and permitted replies, including calls with checked preconditions.
See the [Core guide](../lean/compiler/Zkc/Core/README.md) and the
[active build targets](development.md).

## Interactive source proofs on typed Core

The frontend emits the protocol into typed Core. Admission checks the program,
and projection gives the process for each role. The formal theorems describe the admitted
entry or its selected reduction call. The source clients check that the typed call and its
emitted attachment select the same operands and function instance. For the table extension
and GKR summand they also check the formal symbol named by that instance's `external` declaration.
Interpreting the symbol in the mathematical model is a separate obligation. The tests exercise
this source path with trusted elaboration and lowering.

| Entry checked | Result and assumptions |
|---|---|
| Sumcheck verifier | A false sum is accepted with probability at most `n/S` for `n` rounds and a challenge set of size `S`, under the arithmetic and reached-challenge laws. The written-charge client also derives the VCVio bound over an answering uniform service from the closed rational ceiling and all emitted draw addresses at 0, 1 and 10 rounds. It checks the deciding role, public operands, sum relation and source table extension. Each executed member may use the verified barycentric or affine interpolation. |
| Honest joint Sumcheck | A valid table of length `2ⁿ` with its true sum returns successfully for every reply under the table and arithmetic laws. Full reply mass at reached calls gives return probability one. |
| GKR layer verifier | At the four-round `Reduce<Gate>` call, a false incoming claim yields a correct residual with probability at most `8/S`, under the gate, reached-challenge and polynomial laws for those four rounds. The issued component binds the source summand, admitted call, gate primitive and four degree-two challenges. Its VCVio bound assumes an interpretation of that summand and the gate and restriction laws. Whole-circuit soundness also needs the wiring, line reduction, layer composition and terminal evaluation. |

Run `just test-interactive` for the source checks, their mutation controls and the
kernel audit. The [formal package guide](../lean/formal/README.md) gives the
theorem entry points and the [source checks](../lean/formal/ZkcFormalTools/InteractiveChecks.lean)
exercise the certificates.

## Judgment with fees

Written soundness issuance records each resolved goal and its deciding clause in the package of its scheme. The source record carries the scheme's qualified path and defining file module. This distinguishes an imported scheme from a nested scheme with the same path, even when both deploy the same protocol with the same roles. The issuer selects goals from that compilation and shares a decision when both its source position and its instantiated function agree. A kernel-checked lookup ties each goal to one row. The source comparison reads the operands from the original clause and checks that the lookup and the numerical fields refer to the selected goal. What a goal publishes, its named views and the facts of its table of caps are declared by commands of the formal library over the typed subject; the issuer writes a data module without a proposition, and a challenge, a views module and a fees module that are each one command. [Compiler issuer](../lean/compiler/Zkc/Frontend/Written/Subject.lean) · [Independent consumer](../lean/formal/ZkcFormalTests/WrittenSource.lean)

The `zkc-check written-goals` command issues each requested written soundness goal independently. It preserves an issued goal when a sibling fails selection, admission, model coverage or statement generation. Aliases share a target, and any refused required goal makes the command exit unsuccessfully. Each successful result identifies its admitted package and challenge. A `requires` whose absence from the soundness experiment cannot be established receives an SX7 diagnostic. Proof acceptance requires the subsequent comparator judgment. See the [frontend guide](../lean/compiler/Zkc/Frontend/README.md#issuing-written-soundness-goals).

A process is judged within a budget when, at every effect, a fee chosen before the reply pays for the replies excluded there and every other permitted reply is judged within what is left. The budget is a nonnegative rational. Under the fees of samplers, a fee pays for a set of replies whose probability under the sampler of the effect is at most the fee. One theorem takes the judgment to VCVio's probability for any signature: a process judged within a budget not to return badly returns badly with probability at most the budget, under every service with a state that answers only permitted replies and draws as the samplers do. The run against a service is VCVio's simulation: a process is a computation that asks the oracles of its effects, a service is a handler of their queries with a state and a possible failure, every such handler is the handler of a service, and the run is `simulateQ` of the one by the other (`ZkcFormal.OracleProcess`). A result about a compiled program is stated about that simulation. Draws are VCVio's uniform sampler of the type drawn. A test on one uniform draw of a field of five elements meets the hypotheses with a service that answers, reaches the bound of one fifth, for the run and for the simulation, and shows that no budget below one fifth judges the process.

A fee can also be held to what its effect is allowed: under the fees within allowances, a fee is paid by the sampler of the effect and is at most the allowance of that effect. A written charge gives the allowance. In a run of the definition that owns it, it allows each effect at one of its draws its ceiling and every other effect nothing; in a run of another definition it allows nothing. Its draws together are allowed its budget, which as a probability is the total that the earlier endpoints state. The allowance is of the event at an address: the role that owns a draw and a role that hears it are allowed the same, and which of them can pay is said by the samplers. The occurrence of a draw is defined where no loop with a count read at run time, no application and no attempt stands around the instruction.

The form of a stored program is its computation written out: the queries of its effects, the monad's bind, `for` and `if`, the reading of a called definition, and the values of the program at their own types. The formal library states what the computation of a stored definition is by one recursion on the stored syntax, proves once that it is the reading of the definition's meaning, and a command writes the computation out for a definition, with the equation as one application of that theorem, which the kernel checks (`ZkcFormal.Form`). `publish_forms` declares and registers the forms of every definition in a written subject's reach. A form is checked, before the kernel sees it, to be type-correct as a tactic compares types (without unfolding a definition that is not reducible): the type of what a role has of a value, the vocabulary of a package and the header of a definition are reducible for that, the state of a loop and the results of a call are read by their places, and a numeral is written as Lean's elaborator writes one. A value that is no variable is named once in a form by a `let`, so a value that the program uses twice is written once. `lean/formal/checks/ProgramForms.lean` publishes the forms of eleven sources (a loop with a carried value and one that collects, a choice, a stepped loop, applications of protocols that call functions, a callee with two callers, a callee whose roles are bound in another order, one that is passed a value that both roles hold, a chain of values each used twice, a draw of a vector with functions over matrices, a count over a sequence) and refuses two controls; `checks/FormProof.lean` proves two goals on registered forms. The walk does not read a choice among the alternatives of a variant or an attempt yet, and refuses each by name.

The Count check reads both tolerances and their caps from the source, changes the comparison in the relation and compares the deployed definitions and tables. It also checks that a goal is issued at its ceiling, below the total of its charges too (a goal whose bound is one or more, and a goal on a verifier with a coin that the prover does not hear, are refused; a goal with a ceiling is issued without a table of caps where its root reaches what a table has no place for yet: a charge on an application or an attempt; a charge on a site of an applied protocol; a charged draw, or any application, under a loop whose count is read at run time or in an attempt; a goal without a ceiling is refused there, though the language gives such charges a total. For a goal without a ceiling the challenge's command decides by the kernel that the counts of the goal's table are those of the stored program and that the table adds up to the bound; the caps, the set of charged draws and whether the source writes the bound are the issuer's reading of the source, compared with the source by the checks only), and that rows whose reach the standard interpretation does not cover get views and no step to the published result. The other four charge subjects exercise repeated draws, applications, choices and the field-order charge of Freivalds.

A goal publishes two theorems, stated by the formal library from the goal's row: the result (coverage, and the bound for every admitted program at the goal's bound) and the receipt (a served model and a rejected input). A goal is issued at its bound, the ceiling that it writes or else the total of its charges; the fee facts of a row are declared where the table's budget is within the bound.

The proofs of the views check, of the fees check (a draw followed for free, and a fee paid within its cap), of Operands and RenumberedOperands, the always-true relation's two endpoints and the Honest fixture have comparator challenges. The charge subjects check their source data.


## Printed packages

The frontend prints an admitted package as a Lean module that holds the program by names and nothing computed from it. In the module the kernel elaborates each definition against the headers of those before it; the typed definition is the kernel's normal form of what the elaboration returns, with the equation between the two, and the typed program is those definitions in order. The header of each definition is marked reducible, so that a tactic reads the types of a definition's inputs and results from it. The program of any admission of the program by names is then that typed program. The frontend's own elaboration is not read by the module, so a module cannot hold a typed program that differs from what the Core elaborates. The printer has a case for every constructor of the program by names and reads no source identifier. The module imports the Core's admission theorems, the vocabulary of a package and the kernel command, and nothing of the frontend.

The command that asks the kernel to compute (`kernel_ok` of `Zkc.Kernel`) is meta code outside the audited libraries. Each definition and each equation it adds is checked by the kernel like any other; Lean's unifier is not asked to compute. An equation that these commands prove is stated by `Zkc.Kernel.evaluated`, which names both of its sides; the audit reads those marks and the decisions of a proof, and refuses a definition of a library among what they make the kernel evaluate that reaches `Classical.choice` through definitions. A generated data module is checked by the same rule where it is built. A normal form takes the parameters and the indices of a constructor from the expected type and not from the computation that produced the term, a proof is stated at the proposition of its field, and a numeral is written as Lean's elaborator writes one (`OfNat.ofNat` at a literal), since a tactic that matches terms as they are written tells the two apart.

A module holds one printed form of a program, so the kernel cannot find a wrong print that still elaborates. `just test-packages` covers that in two ways: the program and the association that Lean read from each module are compared, by value, with those that the frontend gave to admission; and a fixture is printed, read by Lean and compared with the fixture by value. A check computes, from the types of the fixture, every constructor that a program by names, an association and the rows of a project can hold, with the keys of the standard vocabulary and the parameters of a project primitive, and fails when the fixture lacks one; a constructor added later makes `just test-packages` fail until the fixture holds it. The comparison is by constructor, not by field, and numbers and strings are not counted. The fixture is data for the printer and is not elaborated.

`just test-packages` prints every admitted root of eight examples: Schnorr, Chaum–Pedersen, Sumcheck with two rounds and with ten (sixty-five definitions), a client that applies the reduction of Sumcheck twice with two representations of a round, GKR with its fifteen project primitives, the inner-product argument, a protocol over variants and the fragments. Lean checks each of the sixteen modules, and four controls are refused: a call of a definition that the program does not have, which the kernel command refuses as an elaboration error; a key changed in a definition, which elaborates and which only the comparison with the source refuses; the comparison with the program of another source; and an association with a claim that the package was not printed with, which admits and which only the comparison of the association refuses. The packages of this check are printed with no association of a scheme.

## Written three-message knowledge

The source-issued Schnorr and Chaum–Pedersen knowledge theorem covers the admitted verifier, extractor and relation. The extractor takes a sized sequence of nominal run records for the selected closed protocol. Source-level checks cover the owning contract, explicit roles and available statement fields. Both protocols use the same exact returning-trace characterization, row interpretation laws and group-action proof. An independent companion can prove the Core target directly. Finite-model controls falsify it after deleting a verifier guard or changing a selected function. Oracle names and opening operands survive resolution; full source oracle elaboration is pending. Run `just test-written-knowledge` and `just test-interactive`. See the [proof and model boundaries](written-knowledge.md).

Resolved goals and contracts retain declaration identity and named statement arguments. Ordinary resolution enforces unique contract ownership. The compiler checks its property catalog against the language and library references. A per-use environment closes specification-only numerals independently of the deployed callee. Two uses of `Count<8>` share an admitted verifier and close the declared charge to `3/8` and `3/4` respectively. The emitted returning-record equality compares ordered keys and nominal types. A named `special_soundness` goal at `written` selects a scheme and its knowledge clause. A `soundness` goal at `written` reads the `proves` or `reduces` clause that it names by `clause = label`, or the only one of the contract (GL3): the clause is given as the source wrote it, with its kind, label, deciding role, the relation it applies and the operands in the order of the relation's parameters, and its deciding role is the verifier of the scheme. A label that no clause has, or that a clause of another kind has, refuses the goal. GL3 refuses a goal that names none of several clauses, and a goal on a protocol without a clause of the kind. That is enforced where a claim is formed, not where a goal is read: such a goal still reads the charge at a site, which states no claim, because a caller without a contract reads the charges of its callees through its goal. Extra scheme context remains in the public statement. The independent consumers supply their own role inputs, function arguments and observed addresses. The formal arithmetic model constructs the group interfaces from a Mathlib field action. A separate process interpretation uses VCVio for challenge probabilities. Run `just test-formal` to build and audit the public package.

## Source conformance

For each concrete module instance the frontend records the applied interface that declares each
member. Signature elaboration, member-body checking and row emission read that binding.
Function calls on a concrete receiver check the selected member’s own static bounds
and `where` conditions after resolving the static arguments, for both bodies and primitive rows.
The default search chooses the first fully formed module that satisfies the required applications.
It evaluates interface conditions with access to the members each predicate reads through `Self`.
Eligibility checked with a provisional receiver produces a judgment. The frontend discards
its direct and indirect query results even when the predicates hold. It forms the real module
and checks its conditions before committing their dependencies. Stable instance numbers,
diagnostics, budget consumption and observations of project primitives survive the eligibility check.
A module reached only through a member selection can stay unformed and receive none of the
checks of SP8, including when a signature uses its type or natural, a literal constructs its
record or enum, a call uses its own `pub def` or its protocol member, a clause uses its
relation, or a `use` imports its function.
A bound that no module can satisfy is not diagnosed where it is written.
In the opaque typing of an application at a fresh type, the first of two applications
that declare the member gives its signature.
Before a module is given, a member name that two interfaces of a bound declare resolves to
the first, so the order of the bound can change the verdict.

`just test-frontend` exercises parsing and formatting across the reference corpus, compares
assembly and name resolution with the expected rules, takes every reference case through the typing of the program and fixes the counts of the outcomes, and checks generated views at closed
protocol instances. It also checks that guarded indexing survives a send at its sender,
requires local evidence at the receiver, and reports the role missing a bound at a shared
binding. The admission controls emit and check their positive roots. Resolution checks the statement/witness split of a top-level relation in
`proves`, `reduces` and `through`, the form of knowledge branches, named algorithms and loop references.
Where a `proves` clause or the source of a `reduces` clause applies a relation, the application is typed at the instance of the protocol as an application in an expression is: the static arguments of the relation are inferred from the operand types, a `where` on its head holds at the instance, the operands have the types of its parameters, and its body is typed. Where a goal or an application gives values to specification-only parameters, the `where` is checked at those values and the body of the relation is typed at them, so an index or a size that is a proof argument is checked against the value of each use. A relation or a specification function that a specification item calls is reached at the values of its own specification-only parameters, which it shares with the caller or is given in a specification argument; a call that leaves one out is refused (SP11). A definition generic over a module parameter waits where one place of its text is typed more than once and stands for different functions at an instance: members of two modules, as in a loop whose receiver goes from a value of one module's type member to a value of another's, or a member in one typing and a function of the type's own module in another. The typing at the instance reads one resolution for a place, and before this such a program was admitted and called one function for all (39 written out, 99 as a loop). `just test-formal` runs thirteen such programs, which wait, and nineteen written-out forms and places with one member, which mean what the source says (`ZkcFormalTests.MemberResolution`): dot calls and an operator, functions and a protocol, and module parameters among naturals and under a section. A clause runs nowhere, so an operand or a body of a relation that waits for a later layer of the language leaves the clause untyped and the protocol unaffected; an operand that waits is met before the instance of the relation, so the `where` is then not checked, at a goal either. No clause of the examples is left so: each is typed with its body. The short application of a relation with witness parameters, at the top of a `proves` clause or of the source of a `reduces` clause, is typed on its statement operands (SX3); before this it was refused there.

What written soundness goals of one scheme claim is read as one package (`Written.goalClaims`): the definitions of the scheme's protocol first, with the keys and the stored definitions of its own package, then the relation of each goal's clause at the goal's proof values, instantiated in one state so that each has a key of its own; the operands at the statement and at the witness are inputs of the deployed header, given by their places there. `checks/GoalClaim.lean` compares the stored definitions, and Lean's kernel accepts that the processes of the root's roles in that package are those of the deployed package.

The formal library also accepts an explicit bound at a package's selected decision. A Lean author can prove that return bound directly or derive it from a fee judgment and an inequality on its total. Coverage and the existence of a valid rejected input with a served model have separate statements. The source issuer publishes soundness at the goal's bound (`Soundness.Result` at the bound's limit); a judgment by fees is one way to prove it. [Formal interface](../lean/formal/ZkcFormal/Written/Soundness.lean)

The contract of a protocol generic over a module parameter is typed in both typings of SP12, as its body is: a clause reads of a type member what the interface declares, calls the members that a body may call, and the instance keeps the resolutions for the typing at a goal. A specification argument of an application that reads the index of a loop that is one loop for every iteration is refused (SP11); in a loop typed per iteration each application gives its own value. A sum of naturals over a static range is written term by term where its index is an operand of arithmetic in the term, which is TY8's condition, and is one loop where the index is read as a position or in a condition; before this every sum whose term named the index was written term by term, so that the count of a relation over a table of `n` entries was `n` blocks. No deployed function of an example changes. An operand that is no port is not read yet, and a claim whose relation links a primitive that no deployed definition links is not compared with the deployed package. Not typed yet: the relation of a `knowledge` clause, what a clause states under the results or under the index of a loop, a formula that applies no relation, and `requires`. Typing the full contract at each instance remains open. A bound that a `where` writes is known in the opaque typing as the bound in place (SP12), on an application of a type member too, whatever its static arguments are, and from the `where` of an interface as from one in scope. A conjunct that mentions a specification-only parameter is read by a `spec def` and a `relation`, for its bounds and for its equations, and by no deployed item: a member that only such a conjunct gives is refused in a deployed body. The clauses of a protocol that has a specification-only parameter are typed as a specification item reads. Where the instance has no value for a specification-only parameter that a bound or an equation with a type names, a contract whose clauses are all typed without the specification conjuncts, as the body reads, is typed so (a clause that waits there is left untyped, as above). A contract with a clause that is refused so waits as a whole, also where another of its clauses needs no conjunct, and the wait does not end at a goal: the opaque typing of clauses at the values that a goal gives is not done, so a goal over such a protocol is refused, because the protocol is not emitted. A bound that names a specification-only parameter, in a `where` or in place, is read by the opaque typing of no deployed item; it is not refused in itself (SP11), and the instance still evaluates it where it is formed. Where the application of a protocol or a goal gives the value, such a bound is not checked at it: `X: Sized<e>` with `spec e = 2` is admitted at a module that is `Sized<1>` only, and a goal is issued; a comparison (`e <= 1`) and an equation are checked there, and the application of a function checks the bound too. Inside one operand of a comparison that also names a specification-only parameter without a value, a member written after the parameter is not read (`e + X::n <= 8` against `X::n + e <= 8`). In the clauses of a protocol with a specification-only parameter, an operator that the opaque typing resolves to a member of the interface (`x + x` over `X::T`) is refused at the instance as an operator of the carrier. A conjunct of a `where` that waits in the opaque typing makes the definition wait. Not done in the opaque typing: a type member of a type member of a module parameter (`X::T::Scalar` with `type T: Group`) waits; a conjunct in scope that names one makes the definition wait, and a conjunct of the `where` of an interface that names one is not read (`Pairing` and `Linear` of the libraries have such a conjunct): a definition over that interface is typed without what the conjunct says, so one that needs it is refused, and one that does not has a fresh type where the conjunct gives a type. A second application of an interface that has a member, at static arguments that the reading does not find to be those of the first (two fresh types, two module parameters, or types that would match part by part), makes the definition wait, though the instance has one application (SP8): the two fresh types are not one type in the opaque typing, so the signature of a member is that of neither application. An equation between two fresh types that the definition writes is likewise no ground for a requirement of a callee. An equation of a type member with a type at a module parameter (`X::T == Wrap<Y>`) opens nothing yet, though no fresh type occurs in it: the member stays a fresh type, and a body that uses it as that type is refused. A text whose reading has no end by name (two interfaces whose `where`s apply each other at ever larger arguments) is an incomplete check at the budget `opaqueReading`, though an instance may meet it. The budget counts what the reading of one definition reads, by its size, over all rounds, and a fact that is needed to read the next takes a round: a chain of some hundred and fifty bounds in a `where`, each naming a type member that the one before gives, reaches the default budget (146 in the plainest form; larger arguments reach it sooner). The same chain written as bounds in place, or over separate parameters, does not reach it at several hundred bounds. What an interface requires of its own parameters, by a bound in place or by a conjunct of its `where` on a parameter, is checked in the opaque typing where the definition writes the application (a bound in place of a parameter, a `where` in scope); where the application comes from the `where` of another interface or from the bound of a module member, the instance checks it (SP4). A second application that is read as the first (SP8) is not checked for it, and a specification conjunct of a deployed item is not either. An equation of the `where` of an interface between structured types over members (`[T; 2] == [U; 2]`) is not read: a definition over the interface is typed without it. A law generic over a module parameter is not typed in the opaque typing: one that observes the carrier (`a + 1 == 1 + a` over `X::T`) is not refused. A law of a module that is generic over a module parameter is typed opaquely where a definition over that parameter makes the module, and is issued at real modules only. The bound of a module member that names a sibling member in its static arguments (`module Elems: Holder<Elem>`) is not checked. The
[language and frontend review](source-elaboration.md) describes the proposed boundary.

The frontend driver checks locations in the reference tables, compares emitted programs across
formatting, and runs independent conformance cases.

The frontend types and places the oracles of primitive kinds: the types `Oracle<K>` and
`Pending<K>`, the placement `@H -> R` of a handle and of a claim at a port and a result, an
oracle `send`, a `query` at one handle with one position or a sized collection of positions,
`deferred`, `open` with held claims and claims in place, the functions of the oracle library on a
handle and a claim, and `+`, `-` and `*` on handles of a kind that implements `Linear`. A claim
is linear, and the placement pass gives each event its committing holder, its opener and its
reader.

The frontend emits such a protocol as a stored program, under no commitment scheme. A value with
a handle or a claim in it is three parts, each at the roles that hold it: the token of a sealed
type at the holders and the reader, what the commitment keeps with the data or the position at
the holders, and the linear record of a claim at the reader; a port, a result and an argument of
such a type are one operand a part. An oracle send is the holder's `commit` request and the
flow of the token. A query is the rows that the opener computes by the kind's `answer` and their
flow; a deferred query leaves its claims. An `open` is an `opening` request for each block of
claims on one token, one flow of the proofs, and a `check` request for each block: the claims
that one deferred query bound are one block, also where a loop in sequence collects them, and any other claim is a block of its own. Handles and claims are
collected by a loop in sequence. The keys of the requests, the sealed name of the token and the
key of the claims are functions of the kind's module instance.

A scheme with `construction interactive` over such a protocol runs its roles as they are, and
its requests are the world's; with a `commit` line it waits. A scheme with `construction derived`
or `authored` whose protocol sends an oracle or takes a handle of a primitive kind has one
`commit` line a kind (SC5): no line, two lines that match one kind, a module that does not
realize the kind, a key written where the module has none and a key not written where it has
one are refused. Under `derived` the frontend constructs the line. The kind's token is the
commitment scheme's digest, what the committer keeps is its state and the proof of a block of
`n` rows is its `Proof<n>`; the line of the core names the members `commit`, `opening<n>` and
`check<n>` that the protocol's requests are at, and the kind's `answer`. The numbers `n` are
read from the core's reading of the protocol emitted under no commitment scheme. A kind taken
at a port has its digest in the statement. The trees of `zkc::merkle` are in source over shared
functions of nodes and paths: `FieldTree`, whose leaf is the bytes of an element of a prime
field as large as a digest, deploys; `Tree`, which hashes a row of any type, waits for the
generated `write`. `examples/fri_example.zkc` deploys FRI over the scalar field of BLS12-381
(2^20 rows, 14 layers, 40 queries) under the hash chain and `FieldTree`: the frontend admits
its package of 396 definitions and the core resolves its lines. Lean has not read that package
printed as a module: at these sizes the printed protocol passes the elaborator's default limits,
and with the limits raised the run passed 64 GB of memory; no check of printed packages has
it. A scheme waits where
its commitment scheme has a key, hides, or has a member that waits. The hand-written rows of the core
(`Zkc/Tests/CoreExec/LineOracles.lean`) put the same stored form through the lines of a scheme.

Not done: a commitment scheme with a key or a blinding; a block of claims that stays one
block across an application or a rebinding; `+`, `-` and `*` on handles in a stored program; a send whose
data several roles hold; a loop of one typing that collects handles or claims, and a loop over
a collection of them; a `match` on such a value; an update of a `mut` name of handles; a claim
taken out of a collection by its place; an `oracle def` and derived kinds; the generated fields
of a run for an event in a loop; and the scaling of a point whose type is a type member of a
module parameter, which waits in the opaque typing.

A specification function, relation or instantiated law can wait for the checked form of a
specification. The rational sum in `bound` and the quotient in `fragments::birthday` wait
because the frontend cannot decide body facts across these operations. A reachable signature
with a rational or a formal library type such as `MvPoly` can also leave a root waiting, as
in `sumcheck::PartialSum` and the laws of `Round`. Indexing a sequence inside a rational
quotient waits both with and without a bounds guard, and so does every other fact of such a
body: an index beyond a fixed length, or any fact of a natural body behind a signature with a
formal type. The local typing fixtures and the Layer A reference suite compare every waiting or
typed-only report with its expected instance or counted family, class and reason. This includes
reports beside an admitted or refused root. A waiting or typed-only report that is missing or
unexpected fails either suite; an admitted report that goes missing is not compared here.
A required source refusal can be deferred only for its recorded block and rule. Only core
admission counts as an admission. A function bound to a vocabulary row has no package report.
The example and library suites report waits separately. Selected library modules also require
admitted default instances of their public functions with bodies.

Selecting a member of an applied module checks its interface conditions, applicable member
bodies and laws. Concrete associated types are checked against their declared sorts. Protocol heads
are checked even when a sibling member is the only one used. An open head equality that the
checker cannot decide leaves that use waiting. Ordinary checking counts declarations reached
through those checks before choosing public defaults. Written issuance checks the modules
used by each selected goal in its protocol, proof arguments, clause, charges and ceiling. See the [frontend guide](../lean/compiler/Zkc/Frontend/README.md#checking-selected-module-members).

The function member `pair` of the catalogue's BLS12-381 module is the standard row
`pairing.pair`. A module instance
stores the row name of each function member. Calls use the member's interface for its mode,
static arguments and operands. A concrete call checks the selected row against that signature.
In a generic definition the opaque pass uses the interface alone.

A kernel (`#[kernel("…")]`) is checked by the rule FN5 and kept by the frontend in the lowered declaration of its definition. It is no field of a Core definition and no byte of a scheme's identity. No artifact lists kernels yet, and nothing runs one: every executor runs the body.

The format of a type is a composition over the leaves of a layout (`Format.compose`,
`Zkc/Core/Format/Compose.lean`): the leaves are how a natural below a bound is written and
read, for every bound, and how a value of each nominal type is; a Boolean and an index are
naturals below their bound, a `nat` and the length of a collection with no size are naturals
below `2^64`, a collection is its elements, a tuple and a record their fields, a variant its
tag and its payload. A writer and a reader may refuse (a natural that does not fit; units that
are no encoding). Where every leaf reads back what it writes, so does the composition, on the
values that cross (the valid values whose naturals and lengths are below `2^64`); where every
leaf reads only what it writes, so does the composition. The canonical format is the
composition at the canonical leaves (a natural below a bound in the fewest bytes that hold
it, and a model's codecs), so a `nat` is eight bytes; a scheme's identity keeps LEB128 for its
numbers. A scheme's transport writes and reads by the same composition, over the leaves of
the scheme's layout: the record of a scheme holds, for the types that its proof holds, the
writer and the reader that the layout's module gives at each of their leaf types
(`Ty.leafTypes`, `Lines.leaves`), and a scheme whose layout lacks one of them is refused. A
leaf's reader gives the value with the number of units that it took, or nothing, and cannot
stop. The format of a type under a layout is one format, whose refusals name no place
(`Lines.format`, `LayoutRefusal`); the transport gives a refusal its place: a value that does
not cross stops the prover `refused` at the value's occurrence, and units that are no value
stop the verifier `reject` there. The library's `Layout` and the language reference state the
same leaves: the natural leaf takes its bound (`write_natural<s>`), and `canonical` writes a
natural below `s` in `bytes(s)` bytes, a size operator of the language (TY2). A scheme of the
source is resolved over the library's leaves (below, "A scheme of the source, deployed").

The Core library (`Zkc.Core`) implements canonical wire formats (`canonicalFormat`),
canonical scheme identity (`schemeIdentity`), the resolution of a scheme's declaration into
its lines (`Declaration.resolve`, below) and a total fuel-bounded reference executor of a
process (`runProcess`), with kernel-checked proofs of `Statements.formats`, `resolveKeeps`
(the record that the resolution gives holds the program and the declaration that it was given,
and its entry is the protocol that the declaration names), `identityReads`,
`executorRuns`, `completeOnARun` and `completeOnEveryPath` (below). A scheme is deployed as its lines and in no other way. The stack of handlers
that deployed a scheme before the lines, its ideal random-oracle deployment and the
specialization of a role with its handlers to closed code are removed with their theorems.
**A scheme is complete on a run** (`Lines.complete_on_run`,
`Zkc/Core/Scheme/LinesComplete.lean`; `Statements.completeOnARun`, which every record meets).
For a scheme with no samples declared, a model whose layout is lawful and a number `k` below
the scheme's attempts (its retry's bound, or one): where the protocol
under the scheme's lines, with the retried attempt at each number before `k`, stops naming the
prover with the reason `abort`, and at `k` returns, each on a run whose wire's values cross
(they are valid and every natural and length in them is below `2^64`), and at `k` every
message that the layout recovers is what the recovery computes from the statement and what the
proof holds of that run; then the prover under the scheme's lines, alone, returns its part of
the result with a proof, and the verifier, alone on that proof, returns its part. It holds for
either layout, with a retry or none (with one, where the shape reaches the retried attempt at
most once on a path), for a derived and for an authored scheme, and in either world of a
derived scheme's coins. The statement
is about one run and asks nothing of another value of a public coin, so it holds of a protocol
whose abort reads its challenge. It is met at seven instances of the tests, each on a run that
the evaluator of a protocol makes (`runProtocol`, sound for the runs of a protocol): Schnorr
read as it comes, Schnorr with its challenge carried and its commitment recovered, the retried
scheme whose attempt `0` aborts, an authored scheme with no line, a scheme whose entry applies
a callee of two blocks (against nonces that differ by the block), a retried scheme whose
prover aborts where the challenge that it hears is a given scalar (two attempts abort and the
third returns), and Schnorr in the world that asks a service, whose answer makes another
challenge than the derived one. A control has a recovery that gives the statement's point,
which is not that run's commitment: the theorem's hypothesis on the recovery
(`Lines.Recovers`) is false of that run, and the verifier
refuses the prover's proof (`Zkc/Tests/Core/Deployment/LineComplete.lean`; the native rows on
the proofs' units and on changed proofs are in `Zkc/Tests/CoreExec/Lines.lean`).

**Where a scheme's protocol is complete on every path, the scheme is accepted at its first
attempt that does not abort, or a coin is exhausted there, or every attempt aborts**
(`Lines.complete`, `Zkc/Core/Scheme/LinesEveryPath.lean`;
`Statements.completeOnEveryPath`, which every record meets). The theorem on a run asks things
of runs; this one asks them of the protocol as written. For a scheme with no samples declared,
with a retry or without one, a model whose layout is lawful, a shape that reaches a retried
attempt at most once on a path, and inputs whose statement crosses: where the protocol as
written is complete against a source for a condition on its results (`Lines.CompleteFor`),
the scheme's outcome is one of three (`Lines.Outcome`). At some number below its attempts,
every number before which aborts (`Lines.AbortsAt`: the run of the protocol under the scheme's
lines at that number stops naming the prover with the reason `abort`), the scheme is accepted
(`Lines.Accepted`: the run at that number returns results that the condition holds of, and on
it the prover under the scheme's lines, alone, returns its part with a proof and the verifier,
alone on that proof, returns its part), or the scheme is derived and on that run a coin is
exhausted (`Lines.DrawsRunOut`: the reading of a coin stops `exhausted`); or the scheme
declares a retry and every number
below its attempts aborts. A scheme with no retry has the one number `0`, so it is accepted or
a coin is exhausted (`Lines.Outcome.single`). A run against a source at a number is the
only one (`GRun.unique`), so the accepted case follows where the runs before a number abort
and the run at it returns (`Lines.Outcome.accepted`); the other two cases are statements about
runs. An authored scheme has no coin that is exhausted. Nothing bounds
how often a coin is exhausted or how many attempts abort, and where every number aborts
the theorem does not state how the retried prover stops. It holds where the coins are
derived, and for an authored scheme. The statement is
beside the specification's sentence on a derived scheme's completeness
([meaning](spec/core/meaning.md#runs)) and is no case of it: it fixes what the world gives
where that sentence ranges over every sampler; it asks that the law of a coin that a role
hears allows every valid value of the coin's type, and that every such value crosses; and it
has the outcome that a coin is exhausted where that sentence supposes that no decoder
gives nothing up to its bound.
`Lines.CompleteFor` is a property, at each number below the scheme's attempts, of every path
of the protocol as written at that number (`Lines.writtenAt`: with a retry, the retried
attempt has that number, so the prover's private coins inside it are asked at their
occurrences under the attempt's frame, where the deployed prover asks them) whose coins that
a role hears are any values that their laws allow and whose other given values are the
source's: the source has an answer where a value is asked of it; each message of the prover
crosses; at each coin that a role hears, every valid value of the coin's type is one that its
law allows there, and crosses; where the protocol returns, the condition holds of its results
and each message that the layout recovers is what the recovery computes from the statement
and what the proof holds of that path; and the protocol stops only where the scheme declares
a retry, naming the prover with the reason `abort`, so a scheme with no retry never stops. It
is the protocol's completeness, an abort of the retried attempt apart, together with the
recovery's correctness on the protocol's paths; a retried protocol that aborts on every path
meets it, and its outcome is then that every number aborts. No hypothesis is about a run. With a retry, the scheme's line lets the prover's private
coins through, so the protocol under the line at a number is the line's run on the protocol
at that number (`Channel.LetsCoinsThrough`, `Zkc/Core/Projection/CoinsThrough.lean`). The
line's own computations are defined by admission and the record's cover: a function
that the telling line calls (the suite's `start`, `absorb` and `squeeze`, a decoder, a writer
of the suite's unit layout) cannot stop and gives valid results on valid operands, so a leaf
of that layout writes every valid value, and each label that the line computes is shorter than
`2^64` bytes, which the cover now decides. Each case of the outcome is met at records of the
tests, with the protocol's property proved by an evaluation in the kernel over the eleven
scalars at each challenge, at every number (`Process.followsBy`). Accepted at the number `0`:
Schnorr read as it comes, Schnorr with its challenge carried and its commitment recovered
(the recovery at each of the eleven challenges), an authored scheme, and a scheme whose entry
applies a callee of two blocks (a hundred and twenty-one paths). Accepted at a later number,
the numbers before it aborting: the retried scheme at the number `1`, and the scheme whose
abort reads the public coin at the number `2`, whose protocol aborts on one of the eleven
paths at every number. A coin is exhausted: at the Schnorr scheme over a suite whose
decoder gives nothing for most bytes, where every hypothesis holds and the scheme is not
accepted; and at the retried scheme over that suite at the number `1`, after the number `0`
aborts. Every number aborts: the scheme whose abort reads the public coin, against a source
whose nonce gives the aborting challenge at each of its four numbers. Each of those protocols
has no output, so the condition on the results is the trivial one there. The cases other than
"accepted" are shown from the runs, with the theorem's hypotheses met at the same records.
Four controls, each by one path: the scheme whose recovery gives the statement's point fails
the hypothesis by the recovery's condition (its protocol is Schnorr's); at a witness that is
not the statement's the protocol of a scheme with no retry stops; at the retried scheme and
such a witness the protocol stops with the verifier's refusal, which is no abort of the
prover's; and the protocol whose abort reads the public coin, under a scheme that declares no
retry, stops with the prover's abort, which only a declared retry allows
(`Zkc/Tests/Core/Deployment/LineEveryPath.lean`).

**In the world that asks a service, the question of a coin names the statement and
everything that the verifier has got from the prover** (`Zkc/Core/Scheme/LinesQuestion.lean`,
`Zkc/Core/Scheme/AbsorbOrder.lean`). The statements before these hold whatever a line absorbs:
with the statement left out of the derived world's transcript, every one of them holds as it
is stated (two proof scripts need a repair, and no statement changes).
`Lines.Derived.verifier_asks`: on every path of the verifier's meaning under the scheme's own
lines in that world (what `Lines.verifies` runs under the transport's reader), whatever
replies it is given, each request at the occurrence of a coin's request (the coin's under
the line's key, `Lines.coinOf`) is of the line's service, asks
units of the suite's unit type, and has as its operands the session's bytes and the
transcript (`Lines.Derived.transcriptOf`) of the statement and of the view at that coin. The
view is, in order, each message that the verifier has got from the prover, with its site,
type and value, and each coin that the prover hears, with its site and its reach; the
record's table of what is absorbed is not in its definition. The view at a
request ends with the coin that asks, and each of its elements is at a place of the record (a message at
a site and of a type that the table has, a coin at a site and with the reach of a plan of the
record). It has no hypothesis
beyond that the scheme is derived. It rests on what the line does
(`Lines.Derived.asking_names`), on the order (`roleMeaning_absorbsFirst`: the verifier of a
typed protocol asks no coin that the prover hears after a message of the prover that the
analysis of the shape leaves out, from the role's conformance to the shape, with the cover's
clause that the table has what the analysis flags, `Lines.derived_flagged`), and on that the
meaning of a role asks at occurrences of the program (`roleMeaning_atProgram`), which tells a
coin's request of the line from a request of the program's own.
`Lines.Derived.transcriptOf_injective`: two statements of the entry's types whose values
cross, and two views whose elements are at places of the record and whose messages' values
cross, with one transcript, are one statement and one view. It asks the law of the suite's
unit layout at the scheme (`Lines.UnitsLawful`: the format of bytes reads back each label
that the scheme's line computes, and the format of each type of the statement and of each
absorbed type reads back every value that crosses), which follows where every leaf of the
unit layout reads back what it writes. The cover decides one thing more for it: two messages
that are absorbed at one site have one type, since a label names the site alone. It decides
as well that two entries of the record's table of derived coins at one site have one type,
one law and one reach (`Lines.Derived.Covered.oneCoin`). With it the reach in a question is the
record's and not only the one that the request asks: two coins of a view at one site, each at
a place of the record, have one reach (`Lines.Derived.placed_reach`). The cover is read by
name (`Lines.cover`, `Lines.Covered`, `Lines.Derived.Covered`): one theorem reads the decided
proposition by the order of its clauses, and every other names the clause that it uses.
`Lines.Derived.asksOf_injective` is the two together: two requests with the same operands,
each at the occurrence of a coin's request, that the automaton allows from two statements and two views have
one statement and one view, for statements of the entry's types (`Lines.statement_types`) and
values that cross. `Lines.Derived.verifier_question_names` is that of two runs: the verifier
at two parts of inputs, on two paths of replies (`Process.Path`) that each arrive at a coin's
request with the same operands, has one statement and has seen the same along the two paths
(`Lines.seenAlong`; by `Process.Follows.at_path`, `Zkc/Core/Process/Paths.lean`: what an
automaton allows on every path it allows where a path arrives). A view has a coin's site and
reach, not the units that the service answered. Nothing is stated at the end of a run: a
message that is got after the last request is in the view and in no transcript. **And the
scheme**: two requests with the same operands, each at the occurrence of a coin's request, that the automata
of two records allow are of records that start their transcripts on the same bytes
(`Lines.Derived.asksOf_session`); the bytes that a resolved
record of a derived scheme starts its transcript on are those of its declaration's session
(`Declaration.resolve_session`, `Zkc/Core/Scheme/Theorems.lean`), and two declarations whose
resolved records start on the same bytes are one declaration with the same definitions
reached (`Declaration.resolve_session_names`, from `resolveSessionBytes_injective`, for an
injective encoding of the vocabulary); so the verifiers of two resolved declarations, each on
a path that arrives at a coin's request, ask with the same operands only where the
declarations are one (`Declaration.question_names_scheme`). Five faults
put into the core, one at a time, each leave the rest of the core building and stop one
theorem: the closure of the flags over sites made false (`closeAbsorbSites_raises`); the flag
of the last message inside an application, and of the last message of a loop's body
(`Shape.Conforms.absorbsFirst`, at that case); the asked line absorbing nothing
(`Lines.Derived.asking_names`); the cover's clause on what is absorbed removed
(`Lines.derived_flagged`). With the stopped step assumed, the native row of that shape fails
under the second, the third and the fourth. Before these statements the second and the third
left the core and its kernel-checked tests building whole.
Instances (`Zkc/Tests/Core/Deployment/LineQuestion.lean`): the unit layout's law at the
Schnorr record (its three labels by an evaluation in the kernel, the point's leaf by its
proof), two statements and two commitments with two transcripts; on one path of the Schnorr
verifier, read off the run, the one question with its service, occurrence and operands, in
which the response is not; on one path of the verifier of two blocks under an application,
the two questions, the second with the first block's response in it; a request that names
its statement and its view, and a run of the Schnorr verifier at any inputs, on any path that
arrives at a coin's request with that question's operands, which has the statement `13` and
has seen the commitment `9`; and the Schnorr record's session, which names its declaration, so
that the record of two blocks allows the Schnorr path's request from no statement and no
view, and no run of its verifier arrives at a coin's request with those operands. Seven native rows
(`Zkc/Tests/CoreExec/LineIdeal.lean`) ask the same of shapes that the kernel-checked fixtures
do not have: each request of the verifier's run is of the fixtures' service, at the occurrence
of its coin's request, and carries the record's session bytes and the transcript of the statement and of
the view written by hand, and does not carry the transcript of the view without one message.
At two rounds in a loop, at two applications and in a loop under an application, that message
is the first round's response (the last message of the loop's body, and the last inside an
application); at a commitment before a choice whose arm draws, before a guard, inside an
attempt that a draw follows, and before an application under which the drawing role is the
verifier by the application's renaming alone, it is the commitment. Four faults of the
analysis in the last four cases, which pass every kernel-checked test, each fail the row of
their case once the proof step that they stop is assumed. A coin
whose reach is more than one unit has native rows only (`ideal_two_coins_*`), and a coin whose
plan reads nothing has a row of the frontend's deployment only (one `squeeze` at the reach
`0`).

**The verifier that deploys is the asked verifier under a service that replays the suite**
(`Zkc/Core/Scheme/LinesReplay.lean`, `Zkc/Core/Process/Within.lean`). The statements above are
of the world that asks a service; what deploys squeezes a coin's units from the suite's
state. `Lines.Derived.verifier_derived_within`: the constructed verifier of a derived scheme
where the coins are derived is within its constructed verifier where they are asked, under
`Lines.Derived.served`, a channel with no state that answers each request of a coin by the
last units of the suite's replay (`Lines.Derived.replayed`: `start` on the
bytes that the request carries, then `absorb` on each entry's units and `squeeze` at each of
its reaches) and asks every other effect below as it is; the count that a request asks units
for is not read, the transcript's last reach is. "Within" (`Process.Within`): on every path
of replies, until the deployed verifier stops, the same effects in the same order, and where
it returns, the same result. It may stop where the suite's `start` or an `absorb` is not
defined, the asked world's transcript only recording until its next coin. Where it stops with
a stop that `start` or an `absorb` at some state gives (`Lines.Derived.StopsFirst`, a
condition on the stop and not on the place), nothing is said of the asked verifier, which may
go on, return or stop with another stop. Where it stops with any other stop, the asked verifier stops there
with that stop. It has no hypothesis beyond that the scheme is derived. On a run
(`Lines.Derived.deployed_draws`): on a returning path of the deployed verifier there is a
returning path of the asked verifier with the same result, whose steps without its coins'
requests are the deployed path's (`Lines.Derived.served_carried`), on which no
two of those requests carry the same operands, and on which the reply at each such request is
the replay's last units at the session's bytes and the transcript of the verifier's statement
and of everything that it has got, with the coin. The replay applies the suite's members by the functions that the derived line
applies them by, and reads the units and the labels that both lines write: a fault inside
one of those is in both and stops nothing here. Three faults in how the derived line uses
them each stop this module, once the older proof steps that they stop first are followed or
assumed: its first state taking no statement (the theorem, at the first state); its label of
a coin made one constant (`Lines.Derived.telling_begin`); its source dropping the state after
a `squeeze` (`Lines.Derived.telling_source_ok`). Instances
(`Zkc/Tests/Core/Deployment/LineReplay.lean`): at the Schnorr record and at the record of two
blocks, on the honest proof, the deployed verifier returns and the asked verifier under the
service takes the same steps to the same end, each run evaluated; at the Schnorr record the
replay of the transcript at the coin gives the byte that the decoder reads as the proof's
challenge, and the asked verifier answered with that byte returns, with the deployed run's
steps and one request more. The native rows of the replay (`ideal_replay_*`) use the core's replay, at two
coins of the reach four. Not stated: that the two are one process where the statement and the
messages cross (the suite's members are then defined, and the deployed verifier does not stop
first); anything of two deployed runs that drew the same units (the replay is not said to be
injective); the prover's line and the protocol's, whose asked form hears the verifier's request
and has no operands to replay from; completeness in the asked world.

**No two coins of one run of the verifier ask one question**
(`Zkc/Core/Scheme/LinesApart.lean`). A transcript has an entry for each input of the statement
and for each element of the view, so two views with one transcript have as many elements
(`Lines.Derived.transcriptOf_length`), and each request adds the coin that asks. On a path of the constructed
verifier of a derived scheme in the asked world (`Lines.constructedVerifier`: the role as
written under the scheme's own lines, with the messages as values), two requests of coins, at
two steps, do not carry the same operands (`Lines.Derived.verifier_questions_apart`), and the
operands of those requests, in order, have no two the same
(`Lines.Derived.verifier_questions_nodup`). No hypothesis beyond that the scheme is derived:
no law of the suite's unit layout, and no condition on the values, since it counts the
transcript's entries. `Lines.Derived.deployed_draws` has it of the asked path that it
gives for a returning deployed run. It is of the verifier, of one path, of requests at the
occurrence of a coin's request: a request of the program's own with a coin's operands is not
excluded, and
nothing is said of the prover's line. Instances (`Zkc/Tests/Core/Deployment/LineQuestion.lean`):
the path of the verifier of two blocks has two such requests, by an evaluation, and no two
carry the same operands; its two transcripts record one coin and two. Those two questions
differ by their messages too. At two coins with no message between, two native rows ask that
the two questions of a run are different: of a run answered by its world
(`ideal_two_coins_questions_differ`), and of a run answered by the replay
(`ideal_replay_questions_differ`).

Not stated of either world: that the values which the verifier is given cross
(of its inputs a condition on who runs it, of the messages the transport's reader's part, on
units that no writer wrote); a request of the program's own to the same service, and the replies to requests of
the verifier's own to any service, which no question names; injectivity at values that do not cross; a coin of the
verifier that nobody hears, which the verifier of a derived scheme asks of the world and no
question names.

The core has no theorem yet for: completeness under the sampler (both theorems ask that no
samples are declared); completeness for every path in the world that asks a service, or for
every sampler; a bound on how often a coin is exhausted or a retry's attempts abort; that
the retried prover stops `exhausted` where every attempt aborts (a native row shows it at a
fixture); a retried attempt that the shape reaches more than once on a path; a coin whose
law's support is smaller than its type's valid values; that a role under its lines never stops
`undefined` (`Statements.deployedSafe`, stated on the lines and not proved); what a role under
its lines asks; and the link of the asking world to an ideal random
oracle with the separation of its queries. Each enters `Statements` with the
definitions that it is stated on. A scheme with an
offline role or a service has no lines. Closed code does not return as a second form of a
role: a backend reads the record. A standard runtime model for participant programs and CLI
execution commands remain pending.
The historical commands to run, prove, verify and read trees have been removed.
Written scheme selection checks the deployed roles (SC3) and checks that the statement operands
of a written claim come from inputs held by both prover and verifier (SC4).

**A scheme of the source, deployed.** The frontend deploys a `scheme` as a declaration of the
core (`Zkc/Frontend/Scheme/Deploy.lean`, the phase `schemes` of the checker, after the
packages). It asks the core what the scheme asks of its modules (`Declaration.asks`, on the
admitted package of the protocol: the leaf types that are absorbed and written, the coins
that are derived), makes the instance of each member of the source that serves one (the
layout's natural, prime-field and group leaves, and the library's leaf of a field element
that is not zero; the suite's `start`, `absorb`, `squeeze` at a count, `challenge`,
`position<n>`, and the library's `nonzero_challenge<S>`), emits them with the protocol, has
the core admit that package, and has the core resolve the declaration (`Declaration.resolve`,
with the encoder of the package's keys, `Bindings.encoder`, which is injective). A function
bound to a row that a scheme names is a definition of the package that applies the row.
`zkc-check types` prints a line a scheme. Deployed today: a scheme with
`construction derived(S)` where `S` is a suite in source, an optional `prover` line and a
`layout` line without entries; of the examples, Chaum–Pedersen's, Schnorr's, Sumcheck's, the
OR proof's and the two inner products'. A scheme under `construction interactive` is reported
as running as it is. The rules of the language that a scheme can break are checked before
the core is asked, on the source's terms and with the language's messages: who proves and
who verifies, from the flows of the protocol (SC3: only the prover sends, only the verifier
draws, not the same role, `prover P` where none does either and never against the protocol,
exactly two online roles, and under `interactive` two or more); an input of the verifier
alone that is not marked `private` (SC4); a draw that the suite does not decode, a line that
the construction does not admit, a role of an `offline` or `ideal` line that is no role or is
named twice, a suite or a layout that is no module of its interface (SC5). These are checked
before a wait is answered, with two limits: the rule on draws reads the suite's unit, so
under a suite bound to the vocabulary the scheme waits and the rule is not checked; and the
rules of a line that waits (`commit`, `pin`, `carry`, `recover`, `samples`, `retry`, the flows
of an offline role) are not checked. The language's conformance tables are the measure: of
their blocks that expect SC3, SC4 or SC5, thirteen wait for one of these reasons, and the
test of the deployment lists them. A refusal of the core after the rules is reported as a
defect of the frontend: no table gives a check of the core a rule. A suite one of whose
members is refused is no suite of a deployed scheme. A scheme *waits*,
with its reason in its report and nothing in the log, for: a suite bound to the vocabulary
(the catalogue's suites have no member in source); the lines `context`, `samples`, `retry`,
`commit`, `pin`, `grind`, `offline`, `ideal`, and `carry` or `recover` under `layout`;
`construction authored`; a guard with the reason `abort` (the frontend does not construct an
attempt); a private input of the verifier; a value of a type with no leaf (an element of an
extension field, a primitive type of a project, as GKR's
circuit). One deployed scheme of the source is run: Sumcheck's of the examples at two rounds,
by `zkc-interactive-checks` (`ZkcFormalTests/DeployedScheme.lean` of the formal package), with
the prover and the verifier under its lines in the formal library's standard model at the
field of eleven elements; the prover's proof is accepted, and the proof at another claim,
with a unit changed, with a unit appended and cut short is rejected. The model there carries
four rows that the standard interpretation does not have (`field.to_nat`, `field.to_bytes`,
`field.from_nat` and a hash, which is a function of the run's own and no standard hash), in a copy of the
standard model's record. Not built: a run of a scheme whose package links a row of a project
(the group leaf of `canonical`: Schnorr's, Chaum–Pedersen's), since no model interprets one;
a model of the standard vocabulary in the compiler package; the declaration in a printed
package; and the generated members of a scheme (§8).

A protocol's process is also given with the marks of its attempts (`protocolMarked`): the owner
of an attempt begins it and ends its body as events of the protocol, and the beginning's reply
is the attempt's number. The projection theorem is proved for that process
(`projectionMarked`), and the theorem for the protocol as written (`projection`) is that one
with every mark resolved at the number `0`. A numbering of the attempts of an owner at a site,
one number for each occurrence at which the attempt begins, is a pair of channels, on the
protocol's process with marks and on a role (`Numbering.onProtocol`, `Numbering.onRole`). At a
numbering (`Marked.atAttempts`, `Program.atAttempts`) the owner's process and every other
role's program are projections of the protocol for every typed program (`projectionAt`,
`projectionAtOther`): the body of an attempt may read its number, the attempt may be in a loop,
and the owner may hold private coins outside it. What a retry adds to an occurrence is the
attempt's frame in front of its path (`Occurrence.under`); every occurrence of a typed
protocol's meaning as written, from a path of applications and iterations, is one of a program
(`protocolMeaning_occsOfProgram`), so none of them is under that frame. Three facts of a typed
protocol hold of its process with the marks, for every reply to a beginning, and so at every
number of an attempt: every event is an event of the header's shape, at its site, its class, its
type and the types of its operands (so a request's operand type is read from the shape); no
occurrence is asked
twice; and where the shape is straight (no choice and no loop) the events are the shape's in
order (`protocolMarked_matchesShape`, `protocolMarked_occsOnce`,
`protocolMarked_followsEvents`; `Zkc/Core/Meaning/Occurrences.lean`,
`Zkc/Core/Meaning/ShapeEvents.lean`). Each is kept by a numbering, which moves no event to
another site and puts what it moves under the frame of an attempt
(`protocolMarked_atAttempts_matchesShape`, `protocolMarked_atAttempts_uniqueOccs`,
`protocolMarked_atAttempts_followsEvents`; `Zkc/Core/Projection/AtAttemptFacts.lean`), and
the facts of the protocol as written are their case with every beginning resolved as `0`. That
no occurrence is asked twice is one induction over the fold of any semantics, inside its
module (`Zkc/Core/Meaning/Occurrences.lean`); the other two are inductions over the fold with
marks. Completeness on a run reads the first and the third at a number, as automata over
events (`Zkc/Core/Scheme/Line/Shown.lean`).

The shape of a protocol is also the type of each role's process. A process conforms to a
shape (`Shape.Conforms`, `Zkc/Core/Meaning/Conformance.lean`), by recursion on the shape and
as a condition on what follows it: an event that the role takes part in is its effect, then
for every reply the rest; one arm of a choice that the role performs, and the rest alone for a
role outside it; some number of iterations of a loop, each under its frame; a block's body
under its frame; the callee's shape under an application, at the role that it plays there by
the role map of the application's roles; the two marks around an attempt's body for its
owner; a guard that goes on or stops with its reason at its site; and at every point a stop
that a function may make. The meaning of every role of every typed protocol conforms to the
protocol's shape (`roleMeaning_conforms`, `Zkc/Core/Meaning/ConformanceRole.lean`), so a fact
about a role's process that does not depend on how many times a loop runs is an induction over
the shape, with no environment and no semantics. The shape holds no count of a loop's
iterations, and a process conforms at some number of them, so a fact about that number (the
verifier of `n` rounds draws `n` challenges) is not had this way.
The first such fact: where the attempt at a site is reached at most once on a path, the role
alone owns it, every guard of the reason `abort` is inside it and no function has such a
guard, each a decision on the shape or the program (`Shape.atMostOnce`, `Shape.ownsAt`,
`Shape.abortsOutsideTarget`, `Defs.fnsNoAbort`), the role's meaning begins the attempt once
with every abort inside its body (`roleMeaning_abortsInside`,
`Zkc/Core/Scheme/AbortsInside.lean`). Instances at protocols with an application, an
application that exchanges the roles, a loop, a choice and blocks, with a control of each of
the three decisions on the shape, are `Zkc/Tests/Core/Deployment/Conformance.lean`; the
decision on the functions has its control in the native suite (a scheme with a retry over a
program that has a function with such a guard is refused). An application's roles have one
reading, the role map `RoleMap.ofRoles`: the role's process, the events of a shape and the
checks of a scheme use it. Not built: conformance of the protocol's own process with marks; a
derivation of the three facts above from conformance.

A channel answers the effects of a process from a state and stops with the stop alone
(`Channel`). For a channel on the protocol's process with marks and a channel on a role, a law
at one effect (`Projects`) lifts to every process: the role under its channel is a projection,
with marks, of the protocol under the protocol's (`MProj.under`); pairs compose
(`Projects.over`), and a numbering of attempts is such a pair. The law is a law for one role: a
line of the protocol that stops naming no role meets it for every role, whatever the roles'
lines do. That a protocol's line names a role of the protocol at each of its stops is a
condition of its own (`Channel.Blames`, for a list of roles that its user gives), which a
statement about a deployment is to ask beside the laws. What such a line needs of the process
under it holds of every typed protocol: every stop of it names a role of the protocol
(`protocolMarked_blames`, `Zkc/Core/Projection/Blames.lean`), since a computation has a role,
a guard is of those who perform it, and a callee's roles are roles of its caller. What is given at each effect of a process (`Process.Each`) is kept by a channel whose
clause keeps it at one effect; the conditions on a role's process under its lines are stated
with it, and one predicate of the same form is still a definition of its own
(`Protocol.OccsIn`). A scheme's transcript, layout and samples are lines on channels, below
("A scheme with a proof is given as its lines").

The retry of an attempt is also a function on a role's process (`Program.retry`), whose bodies
are answered by the numbering's clause. For a role alone, to which nothing gives a message: if
the process with its first attempt at the numbers before `k` stops inside the body with `abort`
and with it at `k` returns, below the bound, the retry returns the same
(`Program.retry_returns`). Where nothing begins the attempt again after its first body, the
attempt at `k`, its marks of stops dropped, is the process at the constant numbering `k`, so the
attempt that returns is the process that the projection at a numbering is about; where a stop
is, inside the body or after it, the process at a numbering does not say, and the earlier
attempts are asked on the attempt itself. For an attempt that begins again after its end (an
attempt in a loop, which the resolution of a scheme admits) that step is not proved. A
returning run of a protocol restricts to a run of each role that is given its messages
(`Proj.restricted`), which is a run of the role alone where it gets none (`Served.alone`). Each
relation of runs is a path of the process with a condition on its steps and a reading of them
(`Zkc/Core/World/RunsAsPaths.lean`): a run of a protocol against a source (`GRun.iff_path`),
a run of a role alone and a legal prefix of one (`Alone.iff_path`, `AlonePrefix.iff_path`),
and a run of a role that is given its messages (`Served.iff_path`). The relations keep their
inductive definitions, which the proofs by cases on a run use. A path of a process under
a channel is a path of the process and what the channel carried (`Channel.run_returned`,
`Channel.run_stopped`). Together: where a role's attempt begins once and the role at the
constant numbering `k` is a projection of a protocol, a returning run of that protocol in which
the role gets no message, with the role's earlier attempts aborting inside the body, gives that
the role's retry returns a result that the projection relates to the protocol's
(`Proj.retry_returns`). Where the attempt begins once and each stop outside its body is no
abort (`Program.AbortsInside`), an attempt that stops with `abort` stops inside the body, so
the retry returns where the process at the numbers before `k` aborts and at `k` returns
(`Program.retry_returns_at`), with nothing asked of where a stop is. A role's channel that
asks the marks of an attempt and a coin that nobody hears below as they are, and asks none of
them in answer to another effect, lets attempts through (`Channel.LetsAttemptsThrough`,
`Zkc/Core/World/AttemptsThrough.lean`): the process under it at a numbering is the process at
the numbering under it, and a process whose attempt begins once, its stops outside the body
meeting a condition that the channel's stops meet, stays one under it. "Begins once", "inside
the first body" and "begins none" are the three phases of one automaton over a process's
effects (`Program.Phased`). An automaton over effects (`Process.Follows`,
`Zkc/Core/Process/Follows.lean`) allows an effect from a state by a proposition and moves by
the effect and its reply, so a state can hold what the process was given; its sequencing, its
map of results, its change of stops, its recovery and its iteration are proved once, and so is
its lifting under a channel, with a relation between the state above, the state below and the
channel's state (`Process.Follows.under`, `Zkc/Core/Process/Channel.lean`). What holds at each
effect of a process (`Process.Each`) is the automaton of one state, by definition, and its
rules are the automaton's. One automaton is followed where another is and the two agree at one
effect (`Process.Follows.simulates`). Completeness on a run is proved with these: what a
telling line shows of a protocol is three automata over its events. A prover under its
lines is retried by `Program.retry` (below). A line above the retry starts each
attempt in the state that it had at the attempt, and the statements here reach such lines; a
line below the retry keeps what the failed attempts did, and no statement relates it to the
protocol at a numbering.

A typed protocol meets three conditions about who acts. A computation has a role
(`ProtocolOp.compute` holds that its roles are not empty): a computation can stop, and before
this a computation of no role was typed, erased by every projection and still run by the
protocol's meaning, where its stop named nobody. Inside an attempt only the attempt's owner
stops with the reason `abort`, also through an application; and no attempt is inside an
attempt at its own site, which the numbering of attempts and the retry would close with the
inner one (`Shape.attemptsOwned`, a condition of a protocol's body beside the others). The
language states the second (GU3). No source reaches these checks today: the frontend emits no
`attempt` (a root with one waits for a later layer), so GU3 has no checker on the source's
path, and the rules bind programs given to the core by hand
(`Zkc/Tests/CoreExec/WhoActs.lean`). A refusal for one of the two conditions about
attempts names the definition and no instruction; a computation of no role is refused at its
instruction. Not covered by these conditions: a function that stops with the reason `abort`,
which a role may call inside another role's attempt; a scheme with a proof refuses a program
that has such a function (below).

A typed protocol uses a value of a linear type at all of its holders: each holder acts in the
instruction that uses the value, or holds what the instruction gives in its place
(`Term.UsedJointly`, a condition of a protocol's body beside the others; the frontend checks
the same of a source in its placement of roles and refuses with LN2). Before this, one
holder of a value that two roles hold could take it apart alone, and the other's copy was
left. The body of an attempt uses no linear value bound outside it, since a retry runs the
body again; the core refuses such a body, and the source's rule (LN2) has no checker yet,
because the frontend emits no `attempt`. What "used once" gives a statement about a run is
not proved: the conditions are decided on the stored program, and no theorem reads them.

The core has a sealed type: the values of a representation under a name, as a type of its
own (`Ty.sealed`). A typed protocol makes no value of one (`Term.KeepsSeals`, a condition of a
protocol's body beside the others, refused by the rule `sealed` at the instruction): no
literal reads at one, no row and no function that a role applies has one in its signature, no
coin is drawn at a type that holds one, and a flow whose type holds one is a flow of that
sealed type itself. Its format on a wire and in a transcript is its representation's. A
request has one operand and a result that is not linear. These bind programs given to the
core by hand (`Zkc/Tests/Core/Elaboration.lean`): no construct of the source produces a
sealed type or a request, and the package has no form for a sealed type; a scheme of the core
reads both where it has a commit line (below). A role of a typed program holds a sealed value
only as an input, a message or a request's answer (`roleMeaning_keepsSealed`,
`Zkc/Core/Meaning/SealedValues.lean`): whatever holds of every sealed value of its inputs and of
the replies holds of every sealed value that it sends and returns. It is one case of a theorem
for any condition on values by type that the structural operations keep (`Defs.rTable_keeps`,
`Zkc/Core/Meaning/RoleKeeps.lean`); that a role gives valid values is another. The service that keeps a table beside each token of a role
that reads oracles, and answers the role's checks, is a definition of the core
(`Zkc/Core/Service/Ideal.lean`), on which the formal package states its theorem about a
commitment by a hash; no scheme is deployed with it. A service that answers a role's requests
in place by a function of what they carry is a pair of channels of the core with its law
(`Zkc/Core/Service/Served.lean`).

A scheme of the core may have commit lines (`Zkc/Core/Scheme/Commit.lean`,
`Zkc/Core/Scheme/LinesServed.lean`). A line names the sealed type of its token, the keys of
its three requests (`commit`, `opening`, `check`), a commitment module and the `answer` of the
oracle's kind. The resolution reads each request of the entry from the types that the shape
has for it (`CommitForm.ofRequest`: the operand is the tuple of what the module's member
takes, with the digest at the line's sealed type) and finds the member at those types, one
definition for each number of rows; it refuses a scheme with a commit line in which a request
is no line's, is heard, or is a `commit` or an `opening` of the verifier, in which the requests
of one line are not at one instance of its module (one type of the digest, of the kept part
and of the blinding, one type of the proof at each number of rows; the instance is read from
the line's requests, the first that names a type giving it, `CommitInstance.of`), in which the kind's
`answer` is no function from a data and a position to a row at the requests' types, or whose
module lacks a member (`Resolution.Check`: `commitLines`, `commitRequest`, `commitOwner`,
`commitAnswer`, `commitMember`, `served`). The service of the lines (`Lines.service`) answers
each request in place by the member, and for a `check` stops the role with the reason `reject`
at the request's occurrence where the member gives `false`; the roles with it under them are
`Lines.provesServed` and `Lines.verifiesServed`, which are the roles under the scheme's own
lines where the scheme has no commit line (`Lines.provesServed_plain`,
`Lines.verifiesServed_plain`). Native rows (`Zkc/Tests/CoreExec/LineCommits.lean`) deploy a
protocol written by hand under one line and, with oracles of two types in two rounds, under a
line for each round (its own module and its own `answer`), with toy commitment modules: the served prover asks the world nothing, the served verifier accepts the
proof and stops at its `check` on a changed one; the refusals have rows in
`Zkc/Tests/CoreExec/LineResolution.lean`. The frontend constructs the commit line of a scheme
under `derived`. Not done: a line names no site of a key, so a member's key is
the unit; no statement relates a run of a served role to a run of the role with its requests
answered below, and none relates a `check` that returns to the kind's `answer`. Of the
verifier as the program has it, in a scheme with a commit line
(`Zkc/Core/Scheme/LinesTokens.lean`): every request of it is a `check` that the lines open
and it hears none (`Lines.verifier_onlyChecks`), and it checks only tokens that it was given or
got (`Lines.verifier_checksKnown`, the hypothesis `ChecksKnown` of the formal package's
theorem of `committed`), for any tables of a commitment whose openings are on sealed values of
their payloads. What the ideal service reads of the lines is built but for its tables
(`Lines.tables`: a configuration is a line's sealed name, a digest a token with its type, a
request an opening where the lines open it; equality of the model's values, what a table is
and whether an opening agrees with one are arguments), and a reading that takes a line's
sealed type as its token has such openings (`Lines.opensHeld`). The theorem is applied at a
reading that pairs a token with nothing (`Zkc/Tests/Core/LineTokens.lean`), and a native row
reads the opening of each check of the fixtures' verifier and finds the token that the proof
gave it. Not done there: what a table of a deployed commitment is, whether an opening agrees
with it, and the reading that pairs a token with its table (`CommitmentTables.Tokens`) are
the bridge's from `committed` to `written`, and are not built; the published
statements of a scheme are about the roles under its own lines. The formal package has the
commitment module of a hash tree with an extraction bound from VCVio's bound for sequential
commitments (`ZkcFormal.Tree.treeCommitment_extracts`), and a reader written by hand as a core
program is an instance of the theorem of `committed` with it
(`ZkcFormalTests/Tree/Instance.lean`). Its leaves are values of the hash's range, and no
deployed commitment is an instance of it.

A scheme with a proof is given as its lines (`Zkc/Core/Scheme/Lines.lean`). The
declaration is resolved against the admitted program into
data (`Declaration.resolve`, `Zkc/Core/Scheme/Resolve.lean`): the entry, the prover and the
verifier, the layout and the type of its units with the layout's leaves, the definition that
recovers a message, and for a derived scheme the suite's members, named one for one: its
`start` and `absorb` with the bytes of the session, the leaves of its unit layout (for a
label, for the statement's inputs and for the messages that are absorbed), the plan of each
coin of the verifier that the prover hears, the `squeeze` at each reach of those coins, and
the plan of each coin of the prover that nobody hears with the declared sampler at each
reach of those. Each is a reference with the signature that was checked, in tables by slot, by
leaf type or by reach, with the order in which a layout that is read whole reads. A slot
is the keys of the lines that added an event and the site of the program's event that it was
added at; what a line adds is at no slot of the program, so it is in no table and is not read
as the program's event at that site. The record carries that every event of the entry has the
participants of a scheme with a proof (`Lines.Data.parties`: a message is the prover's to the
verifier or passes both by, a coin is heard by nobody or is the verifier's heard by the prover
where the transcript derives it; decided once, where the resolution names the two roles), the
proposition that its tables cover
the entry's events, have a recovery at the slot and the type of a message of the prover to the
verifier exactly where the layout recovers its site, and have an equality at the slot and the
type of a coin of the verifier that the prover hears exactly where the layout carries its site
(`Lines.covered`; another entry of those two tables, an equality where no such coin is or a
recovery where no such message is, is not refused for being there, and no run of the scheme
reads it; every equality must be at a slot and a type that the proof holds; for a derived
scheme, each label that the line computes, a message's at an absorbed slot, a draw's at a
slot with a plan and an input's of the statement, is shorter than `2^64` bytes), and the checks that it passed, the conditions of a
scheme with a proof among them (`Lines.closed`: every role online, a guard of the reason
`abort` the prover's alone, no function with such a guard, no input of a derived scheme the
verifier's alone), so that a record made by hand does not skip them; that a role under its
lines then finds every member is not proved. The resolution alone gives a scheme its lines.
A refusal of the resolution names its check
(`Resolution.Check`, 45 checks, each made at one place but for the two of the commit lines,
which are made at two each; `Resolution.Refusal`) and, for a check
of one event, the site of the first event in the shape's order that fails it. The order of
the checks is the resolution's own. Five things the resolution refuses, each something that no
role of the scheme would run or bind: a role that is not online (so a scheme with a proof has its two roles and no third);
a guard of the reason `abort` held by another role than the prover (inside an attempt a typed
protocol has such a guard of the attempt's owner only, so this is about whose attempt it is);
a function with a guard of that reason, since a header does not say why a function stops;
an input of a derived scheme that the verifier alone holds; and a coin with no draw under the
suite (a law that the suite binds to a definition that is no decoder at the coin's type, a
type with no decoder). A declared bound on draws that names no decoder of the suite, names
one twice or is zero is refused by a check of its own. The third is about what is written and about the
whole program: a function with such a guard refuses every scheme with a proof over the
program, also where no role calls it, so an author cannot yet write a helper that aborts in
the prover's attempt. Of the 45 checks, 42 have a row that holds the check and the site
(`Zkc/Tests/CoreExec/LineResolution.lean`, 96 rows), which is a compile-time theorem about the static row table
(`every_check_has_a_row_or_a_reason`): 39 by a declaration that is refused for the check, and
three (that the tables cover the events, that the transport's tables hold members of the
declared layout, and that the requests' table serves the requests of the commit lines) by a
record altered by hand, since no declaration of the tests reaches them
(that none can is not proved). The three without a row are named with
why: that a coin's law has a signature and that its output is the coin's type are expected
of every admitted program by the coin's typing, which a shape does not carry (argued, not
proved), and no vocabulary of the tests has a law with an operand. From that
record each of the two roles is a composition: its meaning under a list of lines, under the
transport of the proof, for the prover the retry of the declared attempt around them, as
the function `Program.retry`, the marks of every other attempt resolved as the protocol as
written does (`Program.plain`), and for the prover under the sampler where the scheme derives
its samples
(`Lines.provesUnder`, `Lines.verifiesUnder`, for any list; `Lines.proves`, `Lines.verifies` on
the scheme's own). The transport is one of two: a layout read as it comes, and a layout that
recovers a message, whose proof the verifier reads whole before it runs (`Lines.streaming`,
`Lines.compact`). What a transport does along a run is stated on a list, the wire: the
messages of the prover to the verifier and the told values, in the run's order
(`Zkc/Core/Scheme/Line/TransportRuns.lean`). A role under the writer returns where the role
returns and the transport's fold over the wire of its steps is defined, with what the fold
holds, and a role under the reader returns where the role returns and the transport reads the
wire of its steps (`Transport.writer_returns`, `Transport.reader_returns`), for every
transport. The prover's wire and the verifier's wire of one run are two lists: their messages
are the same, and each role tells a coin at an occurrence of its own, at one slot of the coin
(`Lines.SameWire`). A transport carries what was sent as what is received where what it wrote
for the first opens, the second is read back value by value with every told value accepted,
and what is left closes (`Transport.Carries`). Both transports of a scheme carry the prover's
wire of values that cross as the verifier's under the law of the layout, which is stated on
the record's leaves (`Lines.LayoutLawful`: for a valid value of a leaf's type the writer gives
units, and the reader on those units followed by any others gives the value and their number;
the equality holds of a value and itself). The law of the leaves is a law of every type that
the proof holds, by the composition's theorem (`Lines.format_readsBack`). The transport read
as it comes carries every such wire (`Lines.streaming_carries`), and the one read whole
carries one where what the proof holds of it is the record's `wire` in order, those slots are
distinct, and each recovered message is what its definition computes from the statement and
what the proof holds (`Lines.compact_carries`, `Zkc/Core/Scheme/LinesCarry.lean`). The record
holds that its leaves and its equalities are members of the declared layout's module
(`Lines.ofLayout`), so the layout's law follows from a law of that module's members
(`Lines.LayoutLawful.of_members`); the fixtures' layout has it, the Schnorr scheme's
transport carries every two such wires, a scheme whose response is a pair of a scalar and a
Boolean, which is no single leaf, has the law from its three leaves (the index below two by
an evaluation at each of its two values) and its transport carries every two such wires
(`Zkc/Tests/Core/Deployment/LineLeaves.lean`; natively, with a layout that lacks the leaf
refused at the pair's site, a `nat` of `2^64` stopping the prover `refused`, and a reader
that reports another count refusing an honest proof, `Zkc/Tests/CoreExec/LineLeaves.lean`),
and the transport of the scheme with its commitment
recovered carries two wires that hold the values of one run of the scheme, written by hand:
the units that the transport writes for the prover's wire are the proof that the scheme's
prover gives in that run, which the scheme's verifier accepts
(`Zkc/Tests/Core/Deployment/LineCarries.lean`, with end-to-end `linedProve`/`linedVerify` tie-ins in
`Zkc/Tests/CoreExec/LineCarriesExec.lean`). Each statement says what follows where the
prover's transport wrote the wire, and nothing of a wire that it cannot write. Not proved:
that the prover's transport writes the wire of a run; that the wire of a run of a typed
protocol meets the three conditions of the transport that is read whole; and that the
prover's and the verifier's steps of one run have wires that are the same in that sense; no
statement of completeness uses these yet.
The prover's lines are above its retry (`Zkc/Core/Scheme/Line/AboveRetry.lean`,
`Zkc/Core/Scheme/LinesRetry.lean`). The prover's side of every telling line and the writer of
every transport let attempts through, and those of a scheme do not stop with the reason
`abort`: no function of its program does (`Defs.fnTable_noAbort`,
`Zkc/Core/Scheme/FunctionStops.lean`), by the record's check that none has a guard of that
reason, and a line stops otherwise `undefined`. So for a scheme with a retry, where the
prover's meaning begins the retried attempt once with every abort inside its body, and alone
against a source its attempts at the numbers before `k`, under the lines and the writer,
stop with `abort` and its attempt at `k` returns, with `k` below the bound, the prover under
the lines and the writer with its retry, asking its private coins of the world
(`Lines.provesUnder`; not the prover under its sampler, `Lines.proves`, where the scheme
derives its samples), returns the same (`Lines.provesUnder_returns` for any lines that let
attempts through and do not abort; `Lines.provesOwn_returns` for the scheme's own lines in
either world). The first hypothesis is from the record where the entry's shape reaches the
retried attempt at most once on a path (`Lines.prover_abortsInside`): the resolution checks
that the prover alone owns the attempt, that every guard of the reason `abort` is inside it
and that no function has such a guard, and `Shape.atMostOnce` is a decision that it does not
make, since a scheme whose retried attempt is in a loop has lines. So `Lines.provesOwn_returns`
takes that decision and the runs of the attempts, and at the retried Schnorr fixture, where
the attempt `0` aborts and the attempt `1` returns with its proof, the prover with its retry
returns that proof (`retried_prover_returns`,
`Zkc/Tests/Core/Deployment/LineRetries.lean`). That a line may not abort is needed: under a line that lets attempts through
and aborts after the body, the retry stops with the line's abort though the attempts meet the
other hypotheses (`line_abort_control`, `Zkc/Tests/Core/Retry.lean`). Not proved: anything
of the retried prover of a scheme whose retried attempt begins more than once on a path (an
attempt in a loop); that the runs of the hypotheses are the prover's parts of runs of the
protocol at the numbers, which is completeness with a retry. A line that asks a coin of its own that nobody hears, as the
tests' grind does, does not let attempts through: these statements do not reach a list with
such a line.
A line that changes events is a record (`Line`, `Zkc/Core/Scheme/Line.lean`): the protocol's
state, start and channel, what each of the two roles runs of it (`RoleLine`: a state, a start
and a channel), a view of the protocol's state
for each role, and as fields that each role's start is its view of the protocol's start, the
law of the pair of channels at one effect for each role, and that a stop of the protocol's
channel names the prover or the verifier. For every list of lines each of the two roles under
its sides of the lines is a projection, with marks, of the protocol under the lines, and a
protocol whose stops name a role stops only so under the lines (`underLines_prover`,
`underLines_verifier`, `underLines_blames`; for a typed program `Lines.prover_projects`,
`Lines.verifier_projects`, and `Lines.protocol_blames` where the prover and the verifier are
roles of the entry, which the theorem takes as hypotheses and the record does not hold), with
no proof for a combination of lines. Not lines in this
sense, and outside these statements: the transport, the retry and the sampler.
A scheme's own list has one line for a derived construction and none for an authored one: the
line that tells the public coins (`Telling`, `Zkc/Core/Scheme/Line/Telling.lean`). It draws
a coin of the verifier that the prover hears and each of the two roles tells it to
the lines below, as a flow to nobody at the coin's occurrence under the role's key of the
line (`Frame.line`). No occurrence of a typed program's meaning is under such a frame
(`Occurrence.addedByLine_ofProgram`), and the transport knows a told value by that form, a
message to nobody at an occurrence that a line added (`Occurrence.addedByLine`), so a line
names no key to be heard. The marks of an attempt that no retry takes do not leave a role
under its lines: it resolves them as the protocol as written does (`Program.plain`,
`Program.plain_asks_no_mark`).
The line is one schedule over a source of units. What is absorbed is made units by the
composition over the leaves of the suite's unit layout, a label as bytes and then the value,
and the state takes them. A coin has a plan (`Draw`, `Zkc/Core/Scheme/Draws.lean`), which the
resolution builds from the coin's law and type: the decoder that the suite binds to the law;
or the suite's unit, or a sized collection of it, as the units as they are; a
Boolean as an index below two; a sized collection element by element; a tuple component by
component; and at any other type the suite's decoder with that result. The reach of a plan is
the most units that reading by it takes (`Draw.reach`: a decoder's count times its bound, the
number of units read as they are, the sum over parts). The units of a coin's reach are
obtained once and the value is read from them by a function (`Draw.read`): a decoder reads
its count of units and gives a value or nothing, and is tried on the units that follow, up to
its bound, which the declaration gives by the decoder (`1` where it gives none); at the bound
both roles stop `exhausted` at the coin's occurrence, under the line's own key
(`readWithin`, `Telling.exhaustedAt`). A coin whose reach is zero asks as the others do, for
no unit. The source
is the suite's `squeeze` at the coin's
reach, from the suite's state (the transcript of a derived construction), or the answer of a
service of the world to a question (the ideal transcript); the line's law is proved once for
both, the clause of a coin being one request and one reading (`Telling.coin_projects_prover`,
`Telling.coin_projects_verifier`, `Telling.projects_prover`,
`Telling.projects_verifier`, `Telling.blames`). Which of the two a role runs is the world, an
argument that every use names (`Challenge`). The sides of a scheme's own lines are what each
role makes from its part of the input, and the two begin with one state
(`Lines.lines_prover`, `Lines.lines_verifier`, `Lines.statement_same`). A suite that draws
each coefficient of an extension's element in a loop of its own is not one decoder and is not
expressed. The keys of the
lines come from their tags and are apart (`LineTag.key`, `LineTag.key_injective`). A line
that is not a scheme's own, a grind's nonce with its law, is put above the scheme's lines in
the tests: the statements apply to the list, and the run stops `undefined` where the line's
message meets the transport, since what a line adds has no entry
(`Zkc/Tests/Core/Deployment/LineProperties.lean` and `Zkc/Tests/CoreExec/LineLists.lean`). On the fixtures (the Schnorr scheme derived,
with a session tag, with application bytes and with the two, with its challenge carried in
the proof, with its commitment recovered from the challenge and the response, with a retried
attempt, and with the last two together;
several public coins; an application twice; a loop; a choice; a chain of applications eight
deep; an authored scheme; two laws of one type, and a suite that gives both laws one member)
the verifier under its lines accepts the proof that the prover under its lines gives and
refuses at least five of eight changes of it or of its statement, over a field of eleven
elements; a proof under one session tag or under one application's bytes is refused under
another
(`Zkc/Tests/CoreExec/Lines.lean`). Five more declarations differ from those in the one
respect that a clause of the lines depends on, each seen to fail with the clause changed: a
statement of two inputs (the order and the labels of its absorption), a commitment given as an
opening (the kind of an absorbed message), a suite with no unit leaf for the last message
(only a message that a coin follows is absorbed), one attempt allowed (the retry's bound), and
the two laws' decoders exchanged (`Zkc/Tests/CoreExec/LineShapes.lean`); the retried prover asks its private coin once in each
attempt, under the attempt's frame. The proofs that the rows pin are computed a second time by
the schedule written out in the fixtures (a label as its length and its bytes, the state's
start and its taking of units, a squeeze, a decoder), and the two are compared. The reading of
a coin has rows of its own (`Zkc/Tests/CoreExec/LineDraws.lean`): a decoder that gives nothing
on a coin's first unit and a value on the second, with the proof accepted; a decoder that gives
nothing at a bound of one, where the prover and the verifier stop with one stop, `exhausted`
at the coin's occurrence under the line's key; the same decoder under a declared bound of
four, where the fourth unit of the coin's reach gives the value; a coin of a pair of a scalar
and a Boolean and a coin of two units as they are, each of the reach two; and a suite whose
unit is a natural.

The samples are the prover's lowest line, with no state (`Samples.onRole`,
`Lines.Derived.sample`): a coin of the prover that nobody hears is read by the record's plan
for its slot and law, the same kind as a public coin's and with the suite's decoders, from
the units of the declared sampler: the sampler at the coin's reach is applied once
(`Lines.Derived.samplerAt`) to the prover's inputs, the session, the bytes of the coin's
place and the number of its attempt, and gives the units of the reach. The declaration names
the sampler at each reach; a decoder that gives nothing at its bound stops the prover
`exhausted` at the coin, under the sampler's own key.
The place is a tag of its own (`zkc.core.sample/0`), the frames of the coin's path in order,
each under a tag, then its key (`encodePlace`); its bytes name the occurrence, the attempt of
a retried coin included (`encodePlace_injective`). On five fixtures, in a world that gives
no coin, the prover gives the bytes written in the row, the verifier accepts them and refuses
eight changes of them; the proof of one application is refused under another; and the
occurrences at which the sampler is asked in a loop, under an application made twice and in a
retried attempt are written out with their operands; and under a decoder that rejects, with
the bound four, the sampler's four units and the value read from them are written out, where
the second is taken and where the fourth is
(`Zkc/Tests/CoreExec/LineSamples.lean`).

In the world that asks a service (`Challenge.asked`, `Lines.Derived.asking`) the telling line
is the same schedule with another state and another source. The state is the transcript: what
was absorbed, as units, and the reaches of the coins that took units after each absorption, in
order (`transcriptTy`); it starts with the statement. The
units of a coin are the service's answer to the bytes of the session and the transcript with
that coin, the verifier's one request for the coin, at an occurrence of the request's own (the
coin's under the line's key, `Telling.askedAt`), which the prover hears; the decoders are the suite's,
and neither `start`, `absorb` nor `squeeze` is called. The coin that is drawn is told to the
lines below as a derived coin is, so a layout that carries the coin carries it. The question
holds what the suite's members are applied to where the coins are derived; that the squeezing
line is the asking one answered by the service that replays the question on the suite's
members is not proved. A prover that runs alone hears an answer at the occurrence, since a hearer sends no
question. On
the Schnorr fixtures the proof is accepted in the world that gave its challenge and in no
other; for a scheme of two coins of the reach four whose first is read from its second
unit, the occurrence of each request
and the session and transcript that it carries are written out; and with the service that
replays the question on the suite's members the verifier accepts the derived world's proof,
and the prover that is given that service's answers gives that proof
(`Zkc/Tests/CoreExec/LineIdeal.lean`). A run records no question, and a source answers at an
occurrence: the rows read the verifier's requests by a runner of their own. A declaration
whose suite lacks a member that the squeezing world calls has no lines in either world: the
resolution does not know the world.

Not proved: anything about a run under the sampler (that it is a run against a source with the
samples laid over it), and so the completeness of a scheme that derives its samples.

## Earlier source and execution pipeline

Use [the previous Lean compiler at `10ed903fc`](https://github.com/zkcompiler/zkc/tree/10ed903fc22d3f20b22ff2d1bbf607a740ef0718) for the historical execution commands, scheme construction and formal examples. The table records coverage at that revision.
The current default targets build the core, vocabulary, subject library, core and vocabulary tests, and audit.
The earlier receipt suite is preserved with its original Core API in the [historical package](../lean/historical-formal/README.md).

| Area | Coverage at `10ed903fc` |
|---|---|
| Source language | `.zkc` source of the frozen layer, and the scheme declarations that derive a proof by Fiat–Shamir with the canonical layout. A root that uses a form of a later layer waits, with the form it waits for |
| Admission | elaboration of a package of the core language, its types, the check of facts (an admitted program never stops `undefined`) and the check of copies |
| Construction and projection | the Fiat–Shamir and serialize steps that construct a non-interactive scheme; projection of a protocol to one program per role |
| Execution | role programs run by the total executor of the core, in Lean. Rows of G2, Gt, the pairing and the hashes other than SHA-256 have no arithmetic in it and do not run |
| Proofs | statements and proofs over the meaning of the core: the completeness of the Schnorr scheme of `examples/schnorr_example.zkc` in the model that runs, under named hypotheses about the curve; an invariant of ten rounds of `Sumcheck<Fr, 10>` in the model of any arithmetic (when the claims are the sum of the table, the verifier's ten checks pass). No statement of soundness, knowledge or zero knowledge |
| Native execution | not supported |
| WASM and EVM targets | not supported |
| Oracles of primitive kinds | typed, placed and emitted; a scheme over them is interactive, or derived under a commitment scheme of the source with no key and no blinding |
| Commitment schemes with a key or a blinding, derived kinds, STARK, constraint systems and the other forms beyond the frozen layer | not supported; being rebuilt on this structure |

The earlier implementation, a C++ compiler with a Rust runtime, is at the tag
`old-route-2026-11-14`.
