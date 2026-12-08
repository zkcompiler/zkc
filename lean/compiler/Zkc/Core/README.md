# Core

The zkc compiler uses one typed term for functions, protocols and individual role programs. A
term returns its outputs or executes one instruction and continues with its results in scope.
The core defines its meaning as a process, the projection of a protocol to the programs of its roles
with the theorem that every role program is a projection of its protocol, the elaboration of a
program of functions and protocols by names with its
erased form and the round trip in both directions, what elaboration decides about a body,
places in a term and replacement, the evidence that a statement about what a program does is
made with (claims in a scope, being assured, facts at a place, the relation "same meaning",
summaries of definitions, and what is known of the subject of an instruction, a contract or a
witness, of which the rule of a call is the instance at a call), the analysis of a term for any
dialect (a walk that checks a body and builds its skeleton, with comparison of two such skeletons), of a body under a summary of its definition, with its soundness, the summary of a function
in its header, over no written operation, whose requirements the analysis decides at a call and
whose guarantees it learns there, the judgments about a function (that it satisfies its summary,
the same meaning on the inputs that satisfy its requirements) with the two decisions that produce
them, a transformation of a function as a step from an assured function that follows its analysis
with the target and never admits the source again, the data of an admitted program and of a
scheme as its lines, the run of a role under its lines, and the types of the
functions that are still to be built with the statements that they must satisfy. It is the library
`ZkcCore` of the package `zkc_compiler` (`lean/compiler`), in the namespace `Zkc.Core`; it
imports only `Init` and `Std`. Each file is a Lean module whose definitions are exposed
(`@[expose] public section`), so that a proof in another module unfolds them. The root module,
`Zkc/Core.lean`, imports every module of the core. The standard vocabulary, its keys and its
table, is the library `ZkcVocabulary` beside the core ([guide](../Vocabulary/README.md)); it
imports the core, and the core does not import it.

## Layers

The directories are layers: a module imports modules of its own directory and of the
directories above it in this table, never of a directory below. A module of proofs, one whose
definitions if any are used only in statements and proofs, is imported only by modules of proofs
and by the root, with two exceptions, each a module that makes data with its proof:
`Transform/Assured.lean` imports `StepSound`, whose theorems the assured functions that it makes
carry, and `Admission/Admit.lean` imports `Programs`, whose theorem the admitted programs that it
makes carry. Across the directories, the rule of layers separates the modules for any dialect
from those about one dialect or about the vocabulary: a module for any dialect imports, directly
or through other modules, no module about one dialect or about the vocabulary. The audit lists the generic modules explicitly in
`coreGeneric`. They include the shared expression table, range and knowledge domains, assertion
typing, body traversal, skeleton comparison and their proofs. Its concrete roots include the
vocabulary and the dialect implementations. Each generic module's entire import closure is checked
against those roots.

| Directory | Holds |
|---|---|
| `Process/` | processes (well-founded trees of effects), the one property on every path (`Process.Every`) and its rules (iteration among them, with an invariant asked of every step or only of the steps below a count), a process that follows an automaton over its effects, from a state: an effect is allowed from a state by a proposition, and the effect and its reply move the state (`Follows`), kept by sequencing, a map of the results, a change of the stops, a recovery, weakening and iteration, and by a channel whose clause keeps it at one effect, with a relation between the state above, the state below and the channel's state (`Process.Follows.under`), with a condition of the state that each allowed effect keeps (`Process.Follows.invariant`), and two evaluations to a depth: a Boolean check with a list of the replies at each effect, sound where the list holds every permitted reply (`Process.followsBy`), and one path by a choice of a reply at each effect, on which what holds on every path holds (`Process.walk`, `Process.Follows.walked`); what is given at each effect on every path, with a condition on results and on stops (`Process.Each`), which is the automaton of one state by definition, with its rules from the automaton's, and is `Process.Every` with no condition on an effect; the conditions on a role's process under its lines are stated with it (`Protocol.OccsIn` has the same form and is still a definition of its own); channels, which answer the effects of a process from a state and stop with the stop alone, and their composition (`Channel`); the paths of a process and a path under a channel taken apart into a path of the process and what the channel carried (`Paths`); the base relation, two processes that mean the same along every path of permitted replies, an equivalence and a congruence for what a process is built with, and a value that a process can return on some path of permitted replies with its rules (`Same`) |
| `Program/` | keys, labels, occurrences, sites, places, stops and names, a name being a number that a definition binds at one place (`Identity`); the position of an item in a list (`Member`, by which a call names a definition among the headers) and lists of values of types (`HList`), which are about no vocabulary (`Lists`); types, the vocabulary, whose keys say everything that tells a nominal type, a row or a law from another, with the law that the domain row of a restricted row decides it, which types have no value, and its models (`Vocabulary`); contexts of names, a finite map from names to types behind a small interface, the names of a binding, variables (a name with the proof that the context has it at its type) and environments of names, with their lemmas, among them what an environment with one more name bound gives at that name and at another, the structural rule on contexts (a context within another) and environments that agree at some names (`Context`); lemmas about lists and `Except` that the proofs use (`Library`); terms, whose bindings carry the names that they bind, their addresses, whether their case analyses without an arm give nothing, and that every name of a definition is bound at one place (`Term.BoundOnce`) (`Term`); items placed by the low bits of a natural, the keyed collection of the decisions of distinct addresses and of single assignment and of what the check of facts knows (`BitTree`); the decisions of distinct addresses and of single assignment, with what failed and the place of a name bound a second time, each proved to decide its proposition (`Conditions`); linear use, defined by its decision, which says which value, by its name, is not used as it must be and where (`Linear`); located types and role maps (`Located`); the record of a run (`Record`); the kinds of events and the shape of a protocol, each event with its key, its class, the types of its operands and its type (`Shape`); the three dialects, the header of a function with its summary, over no written operation, and headers of which no function's summary has a requirement (`Headers.Unconditional`) (`Dialects`); projection, the translation of a protocol's term to a role's (`Project`); a typed program, its definitions with the names of their inputs and what elaboration decided about each body (of a function, that the positions that the summary of its header names are in range), one definition elaborated against the headers before it and a program extended by it, and the lookup of a definition, as a typed reference, and of a protocol, by its key, with the definitions that a definition reaches (`Ref.closure`) (`Typed`); the program by names, for any operations and any performers, with the decision of equality of its instructions and regions, by which stored programs are compared whole (`Syntax`); refusals: the rules of the core, what a rule found and the place where it found it, as data, for any types and written operations (`Refusal`); the operations of the three dialects by names, the program by names of them that a frontend gives, a function with its summary over no written operation, and a refusal of such a program (`ProgramRefusal`) (`NamedProgram`); what a program by names links of its vocabulary, the rows that its operations name and the laws of the coins that it draws, read through every region (`Links`); the elaboration of a region over the rules of a dialect, each refusal made at its place, with the equality of types that elaboration and following share (`TypeEquality`) (`Elaborate`); erasure, the program by names of a typed term, and its round trip in both directions over lawful and canonical rules (`Erase`); the written form of each operation of a function and its resolution, with both halves of the law of written forms, and the rules of the local dialect (`LocalRules`); the elaboration of a function, which refuses by the rule `summary`, at the definition, a summary of its header that names a position beyond its inputs, and for a guarantee beyond its inputs and results, its erased form and their round trip in both directions (`ElaborateLocal`); the erased form of a typed program (`EraseProgram`); what an operation with a domain asks of an application, as data, and the values that it names, the items of a list at positions (`atPositions`), by which an operand names the operands of a written operation, the ranges of naturals with what it is for a natural to be in one, and the summary of a definition, a list of requirements on its inputs and a list of guarantees on its inputs followed by its results (`Summary`), the summary with neither (`Summary.empty`), the summary of a function, a summary over no written operation (`Summary Empty`), which names inputs and results by their positions only by construction and which an analysis reads as a summary over the written operations of its dialect (`Summary.lift`), and the decision that the positions that such a summary names are in range (`Summary.misplaced`, `Summary.InRange`) (`Requirement`); a term in a wider context, with the same erased form, a term with one place left open and the term that fills it, a term split after its first instructions, and the names that a term reads (`Place`); instruction prefixes, composition and splitting (`Stepped`); the context that binds inputs to the names `0, 1, 2, …` (`Positional`) |
| `Meaning/` | events and what a role holds (`Events`); the fold of a term over the semantics of a dialect, which binds the names of each binding to its values, a value with its type and the values of a list with their types (`Semantics.Dyn`, `Semantics.dyns`) with their lemmas, the payload of a variant that satisfies a predicate (`Pick.All`), and a loop, which holds what it collects latest first and reverses it once where it becomes one value (`Fold`); what a requirement says of values: how a value reads (`Reading`), the values that the operands of a requirement name, and that it holds (`Requirement.Holds`), an order, a bound, a number or a difference saying that its values read as naturals, the language in which an operation states its domain and a definition its summary, what it is for a definition to satisfy a summary (`Summary.Holds`), and that a requirement or a summary over no written operation, read with no relation of written operations (`Empty.elim`), holds exactly when, read over the written operations of a dialect (`Summary.lift`), it holds with any relation (`Requirement.holds_lift`, `Summary.holds_lift`) (`Requirement`); the semantics of a function, of a protocol and of a role program (`Local`, `Protocol`, `Role`), with the meaning of every operation that the core owns (`Local`); the validity of values for any dialect: values valid with their types are those valid in the form `HList.All` (`Semantics.dyns_valid_iff`, the one conversion between the form of the statements about any dialect and that of the statements about functions), the values of the variables in scope, and what a loop collects (`CollectedOK`, `collected_valid`) (`ValidValues`); what it is for the functions of a table to keep validity and never stop `undefined`, how a requirement reads a value of a function (`localReading`), the relation of its written operations (`LocalReturns`), that the requirements of a header's summary hold of inputs (`FnHeader.Required`), that every function of a table satisfies the summary of its header (`FnTable.SatisfiesSummaries`), each summary read with no written operation, and so the same against any callees (`Summary.holds_tables`), the callees that a statement about a function is made against (`Callees`), that functions that satisfy summaries of which none has a requirement never stop `undefined` on valid inputs (`FnTable.safe_of_unconditional`), that every local operation keeps validity, that a type with a valid value has a value, and what a valid value of a function is (`ValidDyn`) (`Validity`); that a term of a function returns valid values on valid values in scope against callees that keep validity, and means the same against two tables of callees that agree on valid inputs (`Tables`); the meanings of a whole program (`Program`); the protocol's process with the marks of its attempts, the same fold under a semantics whose beginning and end of an attempt are events of their own, which resolved as the protocol as written does is the protocol's process (`Marked`); the occurrences of a protocol's meaning, with its marks and as written: none is asked twice on a path, and each is a program's (`Occurrences`); its events are events of its shape, in the shape's order where the shape is straight (`ShapeEvents`); that a function whose header says that it cannot stop stops only `undefined` (`Stops`); places with their meaning: a term in a wider context means the same, what it is for a run to reach a place and a fact at a place, replacement, and that a term's meaning depends only on the names that it reads (`Place`); the meaning of a prefix, in continuation-passing form and as a process of the environment that it ends in (`Prefix.denote`, `Prefix.run`, `Prefix.denote_fill_run`) (`Stepped`); a role's process conforming to a shape, as a condition on what follows it (`Conformance`), and the meaning of every role of a typed protocol conforming to the protocol's shape (`ConformanceRole`), from which every effect of a role's meaning is an event of the protocol's shape at an occurrence of a program, a request with the event's operand types (`ConformanceOccurrences`); a condition on every operation of a term, and the fold's one invariant from it for any dialect (`EveryOp`); that a role of a typed program keeps any condition on values by type that the structural operations keep (`RoleKeeps`), and the case of the sealed values that a value holds, so that a role holds no sealed value but those that it was given or got (`SealedValues`) |
| `Projection/` | the relation of a role's process to a protocol's (`Proj`); the same relation to the protocol's process with the marks of its attempts, in which the owner's beginning is related at every number (`Marked`); the proof for one term, on the process with marks (`Sound`); the theorem for every definition of a program, with marks and, resolved, as written (`Theorem`); the law at one effect of a pair of channels, on the protocol and on a role that holds a view of the state, its lifting to every process, the composition of two pairs, a channel of the protocol's events alone, and that a protocol's line blames a role at each of its stops (`Channels`); a numbering of an owner's attempts at a site as such a pair, and the protocol and a role at it, with the two projections there (`AtAttempt`); the facts of a typed protocol at a numbering (`AtAttemptFacts`); that a channel of the protocol's events that lets a role's private coins through commutes with a numbering of the role's attempts (`CoinsThrough`); that every stop of a typed protocol names a role of the protocol (`Blames`) |
| `Service/` | the reader's side of a commitment's ideal service (`Ideal`): what the service reads of a commitment (`CommitmentTables`: its tokens, tables and openings, which requests are checks, the value that acknowledges one), how tokens stand in a role's messages and statement (`CommitmentTables.Tokens`), the channel under a role that keeps the table beside each token it gets, hands the role the token alone and answers a check by comparing with the kept table, stopping the role with reason `reject` where it fails (`CommitmentTables.idealService`), the role under it from the tables beside its statement's tokens (`CommitmentTables.written`), and that every check of a process is on a token that it was given or got (`CommitmentTables.Tokens.ChecksKnown`), which holds of a process that holds no sealed value but those that it was given or got and to which no request brings one (`ChecksKnown`). The formal package's theorem of `committed` is stated on them; a scheme's commit lines give all of them but what a table is (`Scheme/LinesTokens`). A service that answers requests in place (`Served`): its answer as a function of a request's key, operands and result type, which is nothing, a reply, or no reply (`Service`); the channel under a role and the channel under the protocol, which answer a request that nobody hears in place or stop the role that asked with the answer's stop (a member's stop is the role's), the protocol's naming the owner (`Service.onRole`, `Service.onProtocol`); the law of the pair for every role that is served and that every stop names one (`Service.projects`, `Service.blames`), so that it is a line of a scheme (`Service.line`); that a role under it asks below no request that the service answers (`Service.onRole_unserved`); and what a retry around a role asks of each of its lines, that the role's side lets attempts through and that its stops are the service's (`Service.onRole_through`, `Service.roleLine_stops`); a service made from entries by key, operand type and result type (`Service.ofEntries`), which with no entry leaves a role as it is (`Service.ofEntries_nil_run`). The service of a scheme's commit lines is made from them (`Scheme/LinesServed`). |
| `Evidence/` | what every statement about what a program does is made with, for any dialect and interpretation except the rule of a call, which is for functions, with nothing of an analysis: the starts of a term that a statement is about (`Entry`), claims on every authorized start and permitted reply (`Claim`), and what it is for a term to be assured in a scope: never stopping undefined and returning valid values (`Assured`) (`Claim`); facts at a place (`Fact`), the relation "same meaning" in a scope (`Equivalent`), which composes and along which claims and being assured move (`Equivalent.claim`, `Equivalent.trans`, `Assured.transfer`), replacement under a fact (`replace_with_fact`), and laws with a premise applied where the premise is a fact (`ConditionalLaw`) (`Relation`); that the summary with no requirement and no guarantee is being assured: a definition satisfies it (`Summary.Holds`, `Meaning/Requirement.lean`) exactly when it is assured as a function of its inputs (`Summary.holds_empty`) (`Summary`); the subject of an instruction, what it runs before its continuation, a process as a function of the path and the environment (`Subject`): of an application, the operation on its operands (`Subject.op`), of a block, its body under the block's frame (`Subject.block`), the meaning of each being its subject then its continuation (`Term.op_subject`, `Term.block_subject`), and what is known of a subject in two strengths, a contract (`Subject.Satisfies`) and a witness, that it returns exactly what a function of the environment gives (`Subject.Yields`), with one rule for the continuation each (`Subject.Satisfies.then`, `Subject.Yields.then`), on terms (`Term.op_satisfies`, `Term.op_yields`, `Term.block_yields`), a witness as a contract (`Subject.Yields.satisfies`), a law lifted through witnesses (`Subject.Yields.same`, and on terms `Term.equivalent_of_yields`), and what is known of a block's body known of the block along "same meaning" of the body under the block's frame (`Subject.block_transfers`, `Subject.block_yields_transfers`) (`Subject`); for the function dialect, the contract and the law of a function at its entry in a table (`Contract`, `Law`), each knowledge of the subject of every call of it (`Contract.satisfies`, `Law.yields`), the rule of a call as the rule of an instruction at a call (`Contract.call`, `Law.call`), and a summary of a function that holds of its entry as its contract (`localSummary_contract`), so knowledge of every call of it (`localSummary_satisfies`) (`Call`); for the term in steps, the subject of every instruction (`Instr.subject`), a step being its subject then the rest, with the two rules for the rest (`Term.step_satisfies`, `Term.step_yields`), and a property on every path of a step (`Term.every_step`), of each kind of instruction in terms of its condition and its regions, a loop by an invariant over its iterations (`Instr.every_loop`), and of a prefix filled with a term (`Prefix.every_fill`) (`Stepped`). It imports nothing of `Value/` or `Facts/` |
| `Value/` | Expression identifiers, applications and selections, table lookup and semantic readings (`Expressions`). |
| `Facts/` | `Range` and `Local` supply arithmetic and the local operation catalog. `Knowledge/` stores and proves facts about the values in the expression table. `Domains/` specifies dialect and domain laws. `Contracts/` checks assertions and supplies function and role instances. `Body/` walks stepped bodies, builds and compares skeletons, records refusals and loop bounds, and proves the public verdicts. `Loops`, `SteppedLoops` and `Facts` relate the bounds to program execution. |
| `Transform/` | functions, the judgments about them, and transformations of functions, on the analysis of `Facts/`: a function elaborated against the headers before it (`TypedFn`, `typeFn`), its meaning on inputs against callees, what it is for it to be safe (to satisfy its header's summary), to have its loops bounded, to be assured with bounds, and for two of them to mean the same, as propositions against every `Callees`, on the inputs that satisfy the requirements of its header's summary, the check of facts of a function and whether a second follows the analysis of a first, each under its header's summary, as decisions, and why a step is refused (`StepRefusal`) (`Step`); the two producers of assurance, the check of facts (`TypedFn.check_assured`) and following a function that is safe by any route (`TypedFn.follows_assured`), "the same meaning" symmetric and transitive, and that a function is safe exactly when its body is assured in the sense of `Evidence/` on the inputs that satisfy its requirements and returns what satisfies its guarantees (`StepSound`); an assured function, made only with its assurance, by admission (`admitFn`, the one path by which admission's check of a definition and transformations admit a function) or by a step from an assured function (`AssuredFn.step`), which never admits its source again, and the theorems of a step (`Assured`); two untrusted transformations of a stored function, which drop the operations whose results are not used and share repeated operations, accepted only through the step (`Passes`). The operations of a function that commute, each placed in the table with its two operands in one order, are the sum and the product of naturals and the equality of naturals and of truth values (`ownedContract`, `Facts/Local.lean`); the conjunction and the disjunction of truth values, whose meaning is symmetric too, keep the order written, since the check of facts learns their operands in that order |
| `Admission/` | Named function and protocol elaboration, both round trips, and association resolution. The incremental checker and whole-program admission use the same function or projected-role checks. `Projections` collects each declared role's bounds. `CheckedTables` composes callee guarantees in declaration order, including calls at external roles. `Programs` proves loop bounds for all functions and role processes and validates function replacements. `CheckedTables` states the role tables' safety against every valid reply (`ValidReply`: a valid value at each effect, in the support of a coin's law or not), of which the permitted replies are a case, so the admission has one induction for both. `RoleValidity` holds that a role of an admitted program gives valid values where it is given valid ones, as the case of validity of the theorem for any condition on values (`Meaning/RoleKeeps`). `Functions` holds what an admitted program carries of one function of its table. `Theorems` connects these results to the core statements. |
| `World/` | the network of the roles, and the runs of a protocol and of one role alone (`Network`, `Runs`); a role's run as its part of the protocol's (`Restricted`); each relation of runs as a path with a condition on its steps, and a run that stops naming a role as a path of the role to that stop (`RunsAsPaths`); the retry of an attempt as a function on a role's process (`Retry`); a role's channel that lets attempts through (`AttemptsThrough`); the replies of a path of a protocol against a source (`Source.Replies`, `Source.Gives`), that a run against a source is the only one (`GRun.unique`), and a run read off an automaton on every path of the source's replies (`GRun.of_follows`) |
| `Format/` | a format of a type over units, whose writer and reader may refuse, with the two directions of its law and the ways of building one (`Format`); the format of every type composed over the leaves of a layout (a natural below a bound, for every bound, and each nominal type), which keeps each direction of the law of the leaves that the type reads on the values that cross, a condition on the units written and a condition on the refusals (`Compose`); the canonical format in bytes as that composition at the canonical leaves and a model's codecs (`Canonical`); the shortest LEB128 form of a natural, which a scheme's identity uses for its numbers and the canonical format does not (`Leb128`) |
| `Scheme/` | the declaration of a scheme with optional law-specific module bindings and the definitions that it names (`Declaration`), who proves and who verifies (`Roles`), the statement as values (`Statement`), the scopes of a shape that a declaration is checked against (`Scopes`), the checks of a declaration and the bytes of its session (`Checks`), references to definitions of a program and byte literals (`Refs`), a declaration resolved into data (`Resolve`), canonical versioned byte identity and injective labels of a site (`Identity`), the lookup of a module's members (`Lookup`), the requests of a commit line, read from the types that the shape has for them, with the member's inputs from a request's operand and the request's reply from the member's output (`Commit`), the service of a scheme's commit lines and the two roles with it under them (`LinesServed`), the opening that a `check` of a line is, what a commitment's ideal service reads of the lines but for its tables, and that the verifier of a scheme with a commit line asks only checks and checks only tokens that it was given or got (`LinesTokens`), the leaves of a layout as members of the program, with their formats at a model and their law (`Leaves`), the decoders of a suite, the plan of a draw and its schedule over a source of units (`Draws`), a scheme as its lines (`Line/`, `Lines`, `LinesCarry`, `LinesRetry`), among them the two roles of one run, each alone under a transport (`Line/TransportJoin`), and what a telling line shows of a protocol on every path (`Line/Shown`), completeness of a scheme on a run (`LinesComplete`), that no function of a program stops with the reason `abort`, and that a reference to a function that cannot stop and has no requirement gives valid results on valid operands (`FunctionStops`), and that a role's meaning begins an attempt once with every abort inside its body, from decisions on the shape (`AbortsInside`); `Theorems` proves the identity's, the resolution's and the completeness entries of `Statements`; what a telling line keeps at one clause on every path (`Line/Kept`), that the line of a derived scheme keeps it (`LinesKept`), and that a scheme whose protocol is complete on every path is accepted at its first attempt that does not abort, or a coin's draws run out there, or every attempt aborts (`LinesEveryPath`); what the question of a draw names where the coins are asked of a service: the transcript of the statement and of everything that the verifier has got from the prover, which names them (`LinesQuestion`), since a role asks no coin that the prover hears after a message that the analysis of what is absorbed leaves out (`AbsorbOrder`); that no two draws of one run of the verifier ask one question (`LinesApart`); and the verifier that deploys as the asked verifier under a service that replays the suite (`LinesReplay`) |
| `Run/` | how a run of the executor ends (`Run`); the total fuel-bounded reference executor of a process, sound and complete for the run of a role alone, the executor of a protocol's process, sound for its runs, and the interactive two-role runner (`Execute`); `Theorems` proves the executor's entry of `Statements` |

`Functions.lean` and `Statements.lean` come after every directory: they may import any of them.

## What is proved, what is defined, what is still to be built

Proved, with no axiom beyond `propext`, `Quot.sound` and `Classical.choice` (the audit checks
every declaration):

- the projection theorem (`Zkc.Core.projection`, `Projection/Theorem.lean`): the program of
  every role of every protocol of a typed program, run on what the role holds of one input, is
  a projection of the protocol's process; where the protocol returns, the role returns what it
  holds of the results. It is proved for the protocol's process with the marks of its attempts
  (`projectionMarked`), where the owner of an attempt begins it with the protocol at every
  number, and the statement above is that one with every mark resolved at the number `0`
  (`protocolMarked_plain`, `MProj.plain`);
- a pair of channels at one effect (`Projection/Channels.lean`): where a channel on the
  protocol's process with marks and a channel on a role meet the law at each effect
  (`Projects`: the two clauses related by the relation with marks, the role's state its view
  of the protocol's), the role under its channel is a projection, with marks, of the protocol
  under the protocol's, for every pair of related processes (`MProj.under`); two pairs
  composed meet the law (`Projects.over`), and the run under two channels composed is the run
  under the upper, under the lower (`Channel.run_over`, `Process/Channel.lean`); a channel of
  the protocol's events alone meets it by six cases (`Projects.ofEvents`) and gives the
  statement for the protocol as written (`MProj.underEvents`); what is given at each event of a
  process with marks is given at each event of it resolved as written (`Marked.plain_each`).
  The law is a law for one role: a line of the protocol that stops naming no role, or a role
  that is not the protocol's, meets it for every role whatever the roles' lines do. That a
  line blames a role of the protocol at each of its stops is a condition of its own, kept under
  a run and under composition (`Channel.Blames`, `Channel.Blames.run`, `Channel.Blames.over`).
  It is for a list of roles that its user gives, and a statement about a deployment is to ask
  it, with the protocol's roles, beside the laws; none asks it yet. A role that a stop names,
  related to it by the relation with marks, stops with it (`MProj.stops_named`). Not proved:
  that the marked process of a typed protocol stops only naming a role of the protocol. No
  line of a deployment is built on it yet;
- the protocol and a role at numbered attempts (`Projection/AtAttempt.lean`): a numbering of
  the attempts of an owner at a site, one number for each occurrence at which the attempt
  begins, is a pair of channels that meets the law for the owner and, with the channel that
  asks everything below, for every other role (`Numbering.projects`,
  `Numbering.projects_other`); the marks of every other attempt go below, so two numberings
  compose. At one numbering (`Marked.atAttempts`, `Program.atAttempts`) the owner's process
  and every other role's program are projections of the protocol, for every typed program and
  with no condition on it (`projectionAt`, `projectionAtOther`): the body may read its number,
  and the attempt may be in a loop. Only the owner's private coins take the frame: a message,
  a coin that another role hears and a request keep their occurrences at every number; where
  an owned effect is asked is one function
  (`GivenKind.occurrenceUnder`, `Numbering.occurrence`). How the protocol at a numbering steps
  is one lemma for each kind of effect, and a numbering blames a role (`Numbering.blames`).
  At a numbering the protocol keeps the three facts of its process with marks
  (`Projection/AtAttemptFacts.lean`): its events are events of the shape, in the shape's order
  where the shape is straight, and no occurrence is asked twice, since a numbering moves no
  event to another site and puts what it moves under the frame of an attempt.
  Not proved: that two
  numberings composed are what two retries applied one after the other give, which the tests
  show on two processes;
- the retry as a function (`World/Retry.lean`): `Program.retry` runs the body of each attempt
  at a site again while it stops inside the body with `abort` and attempts are left, the body's
  effects answered by the numbering's own clause. For a role alone against a source, to which
  nothing gives a message: if the process with its first attempt at the numbers `0 … k − 1`
  stops inside the body with `abort` and with it at `k` returns, with `k` below the bound, the
  retry returns the same (`Program.retry_returns`). Where nothing begins the attempt again
  after its first body, the process with its attempt at `k`, its marks of stops dropped, is the
  process at the constant numbering `k` (`Program.firstAttemptAt_eq_atAttempts`): this carries the
  attempt that returns to the statements at a numbering, and not the earlier attempts, since
  the process at a numbering does not say whether a stop is inside the body. Not proved: that
  step for an attempt that begins again after its end (an attempt in a loop, which the
  resolution of a scheme admits); that every returning run of the retry is one of an attempt;
  what the retried role did in the attempts that failed (the theorem gives a run and not its
  record). With a role's run as its part of the protocol's, below: a role whose attempt begins
  once and which at the constant numbering `k` is a projection of a protocol, a run of that
  protocol that returns and in which the role gets no message, and the role's earlier attempts
  aborting inside the body give that the role's retry returns a result that the projection
  relates to the protocol's (`Proj.retry_returns`). Where the attempt begins once and each
  stop outside its body is no abort (`Program.AbortsInside`), an attempt that stops with
  `abort` stops inside the body, so the retry returns where the process at the numbers before
  `k` aborts and at `k` returns, with nothing asked of where a stop is
  (`Program.AbortsInside.inside`, `Program.retry_returns_at`). A role's channel that asks the
  marks of an attempt and a coin that nobody hears below as they are, and asks none of them in
  answer to another effect, lets attempts through (`Channel.LetsAttemptsThrough`,
  `World/AttemptsThrough.lean`): the process under it at a numbering is the process at the
  numbering under it, and a process whose attempt begins once, its stops outside the body
  meeting a condition that the channel's stops meet, stays one under it
  (`Channel.LetsAttemptsThrough.atAttempts`, `Program.Phased.under`). A prover under its
  lines is retried by `Program.retry` (`Lines.proves`); the prover of a scheme with a retry
  returns where its attempts under its lines do (`Lines.provesUnder_returns`, below), which
  completeness on a run reaches from runs of the protocol at the numbers
  (`Lines.complete_on_run`, below). The marks of an attempt that no retry takes do not leave a role under its lines: it resolves
  them as the protocol as written does, a beginning as `0` (`Program.plain`), and asks none
  (`Program.plain_asks_no_mark`). A line above the retry starts each attempt
  in the state that it had at the attempt, and the statements here reach such lines; a line
  below the retry keeps what the failed attempts did, and no statement relates it to the
  protocol at a numbering;
- a role's run as its part of the protocol's (`World/Restricted.lean`): every run of a protocol
  that returns restricts, for every role whose process is a projection of it, to a run of the
  role that is given its messages, whose gives and gets are the role's part of the run's
  flows, in order (`Proj.restricted`). A run of a role alone is not given its messages, and no
  line that carries messages is on channels yet to join the two; where the role gets none they
  are one (`Served.alone`). Each relation of runs is a path of the process with a condition
  on its steps and a reading of them (`World/RunsAsPaths.lean`: `GRun.iff_path`,
  `Alone.iff_path`, `AlonePrefix.iff_path`, `Served.iff_path`). Not proved: the restriction
  for a run of the protocol that stops;
- a path under a channel (`Process/Paths.lean`): a returning path of a process under a channel
  is a returning path of the process and what the channel carried along it, each step a
  returning path of the channel's clause (`Channel.run_returned`); a stopping path is the
  process's stop, or a stop of the clause at an effect that the process asked
  (`Channel.run_stopped`); and parts of a path: the steps before one of them arrive at its
  effect (`Process.Path.arrives`), the state along steps and then more
  (`Process.stateAlong_append`), a returning path of a process with mapped results
  (`Process.Path.returned_of_map`), a returning path of the clause at each step that a
  channel carried (`Channel.Carried.at`), and the one step of an effect that a clause asks
  below as it is (`Process.Path.of_passed`);
- that every occurrence of a typed protocol's meaning as written, from a path of applications
  and iterations, has only such frames (`protocolMeaning_occsOfProgram`), so an occurrence
  under the frame of an attempt is none of them (`Occurrence.under_ne_ofProgram`);
- the facts of a typed protocol on its process with marks, whatever a beginning is answered
  with (`Meaning/Occurrences.lean`, `Meaning/ShapeEvents.lean`): no event's occurrence is asked
  twice (`protocolMarked_occsOnce`, from one induction over the fold of any semantics whose
  operations keep to their own address and whose marks have no occurrence), every event is an
  event of the header's shape (`protocolMarked_matchesShape`), and for a straight shape the
  events are the shape's in order (`protocolMarked_followsEvents`); the statements about the
  protocol as written are corollaries by `Marked.plain`;
- a scheme as its lines (`Scheme/Line.lean`, `Scheme/Line/Telling.lean`,
  `Scheme/Line/Transport.lean`, `Scheme/Line/Samples.lean`, `Scheme/Resolve.lean`,
  `Scheme/Lines.lean`).
  The resolution is two steps: what the scheme asks of its modules, read from the entry's
  shape and the declaration's lines with no member looked up (`Asks`, `asksProved`: who proves
  and verifies, what the proof holds, the statement, what is absorbed, the coins derived and
  sampled; the draw of a type is asked by its plan, `DrawPlan.of`, a tree with a place where
  each decoder reads, where the suite binds no decoder to the coin's law), and the lookup of
  each asked member. `Declaration.asks` gives the first step, with every check of the resolution
  that looks no member up (the first checks, the session's tag, the linear inputs of a recovery
  and of a sampler, the law of a derived coin, and `closing`), to who writes a declaration and
  has yet no member to name: the frontend. Its refusal may name another of two failed checks
  than the resolution does.
  `Declaration.resolve` resolves a declaration against an admitted program into data (the
  entry, the two roles, the layout and its unit with the layout's leaves, and tables of what a
  line applies at each event of the entry's shape, `SlotTable`, `Lines.Data`; for a derived
  scheme the suite's members, named one for one, `Lines.Derived`: its `start` and `absorb`
  with the session's bytes, the leaves of its unit layout, the plan of each coin, the
  `squeeze` at each coin's reach, and the plan of each sample with the declared
  sampler at each sample's reach), with the proof that every event has the participants of a scheme
  with a proof (`Lines.Data.parties`, decided once by the resolution where it names the two
  roles) and the proposition that the tables cover the shape's events, have a recovery at the
  slot and the type of a message of the prover to the verifier exactly where the layout
  recovers its site, and have an equality at the slot and the type of a coin of the verifier
  that the prover hears exactly where the layout carries its site (`Lines.covered`, read clause
  by clause and by name by `Lines.cover`, `Scheme/LinesCover.lean`; another
  entry of those two tables is not refused for being there, and no run of the scheme reads
  it; every equality must be at a slot and a type that the proof holds), and, for a derived
  scheme, that each label that the line computes (a message's at an absorbed slot, a coin's at
  a slot with a plan, an input's of the statement) is shorter than `2^64` bytes, which the
  format of a label asks. A refusal names its check and, for a check of one event,
  the event's site (`Resolution.Check`, each check made at one place; `Resolution.Refusal`).
  Among the checks (`runsAndBinds`, `findCoinDraw`): every role online, a
  guard of the reason `abort` the prover's alone, no function with such a guard
  (`Defs.fnsNoAbort`), no input of a derived scheme the verifier's alone, and a coin that has
  a plan under the suite (the decoder that the suite binds to its law, or a plan by its type,
  every decoder with a bound above zero); the first four are a field of the record
  (`Lines.closed`). That the two roles are not one is a theorem (`proverAndVerifier_apart`),
  not a check. The resolution alone gives a scheme its lines.
  What a line adds is at a slot of no table (`Occurrence.slot_under_line_ne`). At a model
  a role of the scheme is its meaning under a list of lines, under the transport's channel,
  for the prover the retry of the declared attempt around them, and the marks of every attempt
  that no retry takes resolved as the protocol as written does (`Program.plain`), so that a
  role asks the world for no mark (`Lines.provesUnder`,
  `Lines.verifiesUnder` for any list; `Lines.proves`, `Lines.verifies` on the scheme's own, in
  a world that every use names: `Challenge`). A line is a record (`Line`): the protocol's
  state, start and channel, each role's side (`RoleLine`: state, start and channel), a view for each role, and as fields that each role's start is its
  view of the protocol's, the law at one effect for each role and that the protocol's channel
  blames the prover or the verifier. For every list each role under its sides is a
  projection, with marks, of the protocol under the lines, and the protocol under them stops
  naming a role where it does alone (`underLines_prover`, `underLines_verifier`,
  `underLines_blames`; `Lines.prover_projects`, `Lines.verifier_projects` for a typed
  program, and `Lines.protocol_blames`, since every stop of a typed protocol names a role of
  it: `protocolMarked_blames`). A scheme's own list is the line that tells the public coins (`Telling`: the
  units of what is absorbed, how the state takes them, the plan of each coin and a source of
  the units of a coin, squeezed from the state or asked of a service), a pair of channels with
  the law proved once for both sources and stops that name
  both roles (`Telling.projects_prover`, `Telling.projects_verifier`, `Telling.blames`): a
  message of the prover to the verifier is given and then absorbed, and a coin of the
  verifier that the prover hears is read by its plan from the units of its reach, obtained by
  one request (`Draw`, `Draw.reach`, `Draw.read`, `Scheme/Draws.lean`: a decoder tried on its
  count of units after another up to its bound, `readWithin`; the units as they are;
  a tuple and a sized collection part by part; the stop `exhausted` at the bound), with no
  event of the coin where its units are squeezed, and told by each role to nobody at the
  coin's occurrence under the role's key
  of the line (`Frame.line`; the keys from the lines' tags, `LineTag.key`, apart by
  `LineTag.key_injective`). The transport's two channels (`Transport.writer`,
  `Transport.reader`) hand a message and a told value (a message to nobody at an occurrence
  that a line added, `Occurrence.addedByLine`) to a
  `Transport`, of which a scheme has one of two: read as it comes (`Lines.streaming`), or read
  whole where the layout recovers a message, which is then computed from the statement and
  what was read (`Lines.compact`). Along a run a transport is handed a list, the wire
  (`Scheme/Line/TransportRuns.lean`): a role under the writer returns where the role does and
  the transport's fold over the wire of its steps is defined, and a role under the reader
  where the role does and the transport reads the wire of its steps
  (`Transport.writer_returns`, `Transport.reader_returns`), and a transport carries the
  prover's wire as the verifier's (two lists: the same messages, and each role's own
  occurrence of a told coin, `Lines.SameWire`) where what it wrote opens, reads back and
  closes (`Transport.Carries`). A transport writes and reads a value by the format of its
  type under the scheme's layout (`Lines.format`): the composition (`Format.compose`) over
  the leaves that the record holds, which are the writer and the reader that the layout's
  module gives at each leaf type of the types that the proof holds (`Scheme/Leaves.lean`,
  `Ty.leafTypes`). The format's refusals name no place (`LayoutRefusal`), and the transport
  gives each its stop: `refused` at the occurrence of a value that does not cross, `reject`
  where units are no value. Under the layout's
  law on the record's leaves (`Lines.LayoutLawful`, from a law of the declared module's
  members by `Lines.ofLayout`; a law of every held type by `Lines.format_readsBack`), both of
  a scheme's transports carry a wire of values that cross:
  the one read as it comes every such wire, the one read whole a wire whose held values are
  the record's `wire` in order at distinct slots and whose recovered messages are what their
  definitions compute (`Lines.streaming_carries`, `Lines.compact_carries`,
  `Scheme/LinesCarry.lean`). Both say what follows where the prover's transport wrote the
  wire, and nothing of a wire that it cannot write; that a scheme's transport writes the wire
  of a run whose values cross is `Lines.writes_sent` (`Scheme/LinesComplete.lean`). The lines of the prover are above its retry (`Scheme/Line/AboveRetry.lean`,
  `Scheme/LinesRetry.lean`): the prover's side of every telling line and the writer of every
  transport let attempts through, and those of a scheme do not stop with the reason `abort`,
  since no function of its program does (`Defs.fnTable_noAbort`, `Scheme/FunctionStops.lean`,
  from the record's check of the functions). So where the prover's meaning begins the retried
  attempt once with every abort inside its body, and alone against a source its attempts at
  the numbers before `k`, under the lines and the writer, abort and its attempt at `k`
  returns, the prover under the lines and the writer with its retry, asking its private
  coins of the world (`Lines.provesUnder`; not the prover under its sampler, `Lines.proves`),
  returns the same
  (`Lines.provesUnder_returns` for lines that let attempts through and do not abort;
  `Lines.provesOwn_returns` for the scheme's own in either world, which takes in place of
  the first hypothesis the decision that the entry's shape reaches the retried attempt at
  most once on a path: `Lines.prover_abortsInside`, from the record's checks by
  `roleMeaning_abortsInside`). Not proved: anything of the retried prover of a scheme whose
  retried attempt is in a loop. A line that asks a coin of its own that nobody hears, as the
  tests' grind does, does not let attempts through, and these statements do not reach it. A
  told coin is written, and compared, where the layout
  carries its site; a channel takes a value as told by that form, which no
  occurrence of a program has (`Occurrence.addedByLine_ofProgram`). The sides of a scheme's own lines are what each role makes
  from its part of the input, and the two begin with one state (`Lines.lines_prover`,
  `Lines.lines_verifier`, `Lines.statement_same`). On their fixtures the tests evaluate
  the two roles under their lines against each other and on changed proofs. The samples are the
  prover's lowest line, below the retry and with no state (`Samples.onRole`,
  `Lines.Derived.sample`): a coin that nobody hears is read by the record's plan for it, the
  same kind as a public coin's, from the units of the declared sampler: the sampler at the
  coin's reach, applied once (`Lines.Derived.samplerAt`) to the prover's inputs, the session,
  the bytes of the coin's place
  (`encodePlace`: the tag of a sample, the frames of its path in order, then its key) and the
  number of its attempt; the bytes name the
  occurrence (`encodePlace_injective`). In the world that asks a service
  (`Lines.Derived.asking`) the telling line is the same schedule with another state and
  another source: the state is the transcript, what was absorbed and the reaches of the coins
  that took units after each absorption, in order (`transcriptTy`), and the units of a coin are
  the service's answer to the bytes of the session and the transcript with that coin, the
  verifier's one request for the coin at an occurrence of the request's own
  (`Telling.askedAt`), which the prover hears. So the question holds what the suite's members are applied to where the coins are
  derived, and neither `start`, `absorb` nor `squeeze` is called.
  That the squeezing line is the asking one answered by the service that replays the
  question on the suite is not proved, and a prover that runs alone is answered at the
  occurrence, since a hearer sends no question.
  **A scheme is complete on a run** (`Lines.complete_on_run`, `Scheme/LinesComplete.lean`;
  `Statements.completeOnARun`, which every record meets, `lines_completeOnARun`). The protocol
  of a scheme's runs is the protocol under the scheme's own lines with the retried attempt at
  a number (`Lines.protocolAt`), and the wire of a run is a function of its events as each
  role has it (`Transport.wireOf`, `Lines.sent`, `Lines.received`). For a scheme with no
  samples declared, a lawful layout and a number `k` below the scheme's attempts
  (`Lines.attempts`: its retry's bound, or one): where that protocol at each number before `k` stops
  naming the prover with the reason `abort` on a run whose wire's values cross, and at `k`
  returns on a run whose wire's values cross and whose recovered messages are what the
  recovery computes from the statement and what the proof holds of that wire
  (`Lines.Recovers`), the prover of the scheme alone returns its part of the result with a proof and the verifier alone on that
  proof returns its part, in either world; with a retry the shape reaches the retried attempt
  at most once on a path. Nothing is asked of another value of a public coin than the run's.
  The proof: each role alone under a transport does its part of one run of a protocol that it
  is a projection of, where the prover gets no message, the verifier gets from the prover
  alone, the fold over the prover's wire is defined and the transport reads the verifier's
  (`Scheme/Line/TransportJoin.lean`, for every transport; a run that stops naming a role
  restricts to a path of the role to that stop, `Proj.restricted_stopped`); and three facts
  of the protocol under the lines, each an automaton over events that the typed protocol
  follows with no line and that a telling line keeps at one clause
  (`Telling.onProtocol_flow`, `Telling.onProtocol_told`, `Telling.onProtocol_given`;
  `Scheme/Line/Shown.lean`), carried through the resolution of marks and a numbering once for
  every automaton that a value given by the world leaves where it is
  (`Marked.plain_follows`, `Marked.atAttemptsFrom_follows`): every flow is the shape's at an
  occurrence of the program or a tell (`GOp.ShownOf`; with who takes part in an event,
  `Lines.Data.parties`, and the record's cover, the two conditions on messages and the fold); the
  two roles' tells are paired (`Tells.allowed`, `Telling.pairs`, so the two wires are the same); and on a straight
  shape what the proof holds comes in the order of `wire` (`Held.allowed`, `Telling.orders`).
  **Where a scheme's protocol is complete on every path, the scheme is accepted at its first
  attempt that does not abort, or a coin is exhausted there, or every attempt aborts**
  (`Lines.complete`, `Scheme/LinesEveryPath.lean`; `Statements.completeOnEveryPath`, which
  every record meets, `lines_completeOnEveryPath`). For a scheme with no samples declared,
  with a retry or without one, a lawful layout, a shape that reaches a retried attempt at most
  once on a path and inputs whose statement crosses: where the protocol as written is
  complete against a source for a condition on its results (`Lines.CompleteFor`), the
  scheme's outcome is one of three (`Lines.Outcome`). At some number below its attempts,
  every number before which aborts (`Lines.AbortsAt`), the scheme is accepted
  (`Lines.Accepted`: the run of the protocol under the scheme's lines at that number returns
  results that the condition holds of, on which the two roles do their parts, each alone,
  `Lines.RolesReturn`), or the scheme is derived and that run stops with a coin's draws run
  out (`Lines.DrawsRunOut`); or the scheme declares a retry and every number below its
  attempts aborts. A scheme with no retry has the one number `0`
  (`Lines.Outcome.single`). A run against a source at a number is the only one
  (`GRun.unique`), so the accepted case follows where the runs before a number abort and the
  run at it returns (`Lines.Outcome.accepted`; the other two cases are statements about
  runs), and
  an authored scheme has no coin that is exhausted (`Lines.not_drawsRunOut_of_authored`).
  Nothing bounds how often a coin is exhausted or how many attempts abort.
  `Lines.CompleteFor` is one automaton, at each number below the scheme's attempts, over the
  protocol as written at that number (`Lines.writtenAt`: `protocolMeaning` with no retry;
  with one, the protocol with the retried attempt at the number, `Marked.atAttempts`, where
  the prover's private coins of the attempt are asked under the attempt's frame). Its state
  is the wire of the path as the prover has it under the lines (`Telling.wireStep`), on every
  path whose coins that a role hears range over their laws and whose other given values are
  the source's (`Source.Replies`): the protocol stops only where the scheme declares a retry,
  naming the prover with the reason `abort` (`Lines.AbortStop`); each event meets
  `Lines.Meets` (a message of
  the prover crosses; at a coin that a role hears every valid value of its type is one that
  its law allows there and crosses; at every other given value the source has an answer); and
  where it returns the condition holds and the recovery computes the recovered messages of
  the path's wire (`Lines.Recovers`). So it is the protocol's completeness, an abort of the
  retried attempt apart, together with the recovery's correctness on the protocol's paths. A record that recovers nothing has it from a
  `Process.Each` (`Lines.completeFor_of_each`). No hypothesis is about a run. The proof: with
  no retry the protocol under the lines is the telling line's run on the protocol as written,
  the marks of an attempt resolved as the protocol as written resolves them
  (`Marked.plain_run`); with a retry the telling line lets the prover's private coins through
  (`Telling.onProtocol_letsCoinsThrough`), so it commutes with the numbering of the attempts
  (`Channel.LetsCoinsThrough.run_numbering`, `Projection/CoinsThrough.lean`) and the protocol
  under the line at a number is the line's run on the protocol at that number; what the line
  reads of an event's occurrence is that it is above every line (`Occurrence.Unlined`,
  `GOp.OfShapeUnlined`), which the frame of an attempt keeps; the line keeps the automaton (`Telling.Kept`,
  `Telling.onProtocol_kept`, `Telling.run_kept`, `Scheme/Line/Kept.lean`: at one clause, from
  a state in an invariant, by `Process.Follows.under`; what it owes of its own source of
  units is a condition on that source's process, which a source that computes meets by being
  defined), below which the replies are the source's alone (`Source.Gives`) and the state is
  the wire that `Transport.wireOf` reads of the events; the line of a derived scheme keeps
  "the suite's state is valid" (`Lines.telling_kept`, `Scheme/LinesKept.lean`), because each
  of its computations is defined on valid values that cross: a reference to a function that
  cannot stop and has no requirement gives valid results on valid operands
  (`TypedFnRef.eval_valid`, from `Admitted.fn_returns` and `Admitted.fn_valid`,
  `Admission/Functions.lean`), a leaf writes every valid value and the composed format every
  value that crosses (`Format.Writes`, `Format.compose_writes`), a label of fewer than `2^64`
  bytes crosses, the reading of a coin gives a valid value where it gives one
  (`Draw.read_valid`), and the cover gives the unit leaves, a coin's plan with a `squeeze` at
  its reach, and the lengths of the labels that the line computes (`Lines.Derived.Covered`,
  `Lines.coin_planned`); at each number a run is read off the automaton (`GRun.of_follows`),
  its wire's values cross, where it returns and where it stops
  (`Process.Follows.invariant`), so it returns, aborts or stops with a coin exhausted
  (`Lines.ends_of_kept`); the first number that does not abort is found by induction on the
  bound (`firstEnd_or_all`), and `Lines.complete_on_run` at it gives the two roles. Not
  proved: completeness
  under the sampler (both statements ask that no samples are declared); that the retried
  prover stops `exhausted` where every attempt aborts; a retried attempt that the shape
  reaches more than once on a path;
  the world that asks a service, for every path; the form for every sampler (the source of
  the private coins is one, by occurrence); the validity of the prover's messages from
  admission (they are asked to cross); a law of a coin whose support is smaller than its
  type's valid values, and a coin whose type holds a `nat` or a collection with no size
  (its valid values do not all cross); that the transport is no pair of channels is by
  its form (the verifier's cells are no function of the protocol's state), not a theorem;
- a returning send preserves its sender's local payload. A receiving role gets its own
  typed value. `UnaryMeasurements.lawful` supports a measurement whenever its interpretation
  respects the preserved subject. A guard and a dynamic loop both register numeric comparisons
  through `Knowledge.rememberComparison_sound`. This lets the sender index the original
  array using the loop bound on the sent array, including when the range starts above zero.
- the rules of proof on every path (`Process.every_bind`, `every_mono`, `every_iterate`,
  `every_iterate_below`), and the rules of an instruction (`Evidence/Subject.lean`): every
  instruction that binds results is its subject, then its continuation (`Term.op_subject`,
  `Term.block_subject`), and what is known of a subject, of an application of an operation, a
  call or a block alike, has one rule for the continuation: a subject that satisfies a contract,
  followed by a continuation correct on every result that the contract promises, is correct
  (`Subject.Satisfies.then`, `Term.op_satisfies`), and a subject that yields a function, followed
  by a continuation, is the continuation on what the function gives (`Subject.Yields.then`,
  `Term.op_yields`, `Term.block_yields`); a witness is a contract with no stop
  (`Subject.Yields.satisfies`); two subjects that yield functions which agree on the authorized
  starts are the same process there, so two instructions with them and the same continuation
  mean the same (`Subject.Yields.same`, `Term.equivalent_of_yields`); and what is known of a
  block's body is known of the block, along "same meaning" of the body under the block's frame
  (`Subject.block_transfers`, `Subject.block_yields_transfers`). The rule of a call
  (`Contract.call`, `Law.call`, `Evidence/Call.lean`), a contract or a law of a function, a
  property of its entry in a table, installed at an actual call with the operands and the
  continuation taken from the term, is their instance: a contract and a law of a function are
  knowledge of the subject of every call of it (`Contract.satisfies`, `Law.yields`);
- that the process with the record of a run is, without the record, the process of the term
  (`Term.observe_fst`), and the lemmas on `Proj`, on what a role holds and on literals;
- the round trip in both directions: for rules whose laws hold, the erased form of a term whose
  case analyses without an arm give nothing elaborates in its context to the term
  (`elabBody_erase`, `Program/Erase.lean`), and elaboration gives only such terms
  (`elabBody_armed`, `Program/Elaborate.lean`); for rules whose written forms are canonical, a
  term that elaboration gives erases to what was elaborated (`eraseBody_elab`); the local rules
  are lawful over headers with distinct keys and canonical, and the written form of a local
  operation names it (`localRules_lawful`, `localRules_canonical`, `LocalOp.print_injective`,
  `Program/LocalRules.lean`); the erased body of every typed function elaborates as its input
  names, its body and its conditions, and a function that elaboration gives erases to the region
  that was elaborated (`elabFn_erase`, `eraseFn_elab`, `Program/ElaborateLocal.lean`); the erased
  form of every typed program elaborates as the program, and a program that
  elaboration gives erases to the program by names that was elaborated
  (`elaborateProgram_erase`, `erase_elab`, `Admission/Elaboration.lean`);
- that every local operation keeps validity: on valid operands, the results that it gives are
  valid (`localOp_valid`, with `localOp_row_valid`, `localOp_owned_valid`,
  `localOp_literal_valid`, `localOp_call_valid` and `ownedOp_valid` for the operations that the
  core owns, `Meaning/Validity.lean`);
- the decisions of distinct addresses and of single assignment: the first repeated address, or
  none exactly when the addresses are distinct (`Term.repeatedAddress_eq_none`), and the first
  name bound a second time, or none exactly when every name of a definition is bound at one
  place (`Term.rebound_eq_none`, `Program/Conditions.lean`); elaboration refuses a name bound a
  second time by the rule `assignment`, at the instruction that binds it again. Linear use is
  defined by its decision, by name (`Term.UsedOnce` is `Term.misuse … = none`,
  `Program/Linear.lean`), so it has no separate statement to prove; the body of an attempt, which
  a retry runs again, uses no value of a linear type from around it, as the body of a loop uses
  none. In a protocol the count by name says that one instruction uses a value and not at which
  of its holders, so a second decision says that the instruction uses it at all of them
  (`Term.UsedJointly` is `Term.usedApart … = none`, `Program/Jointly.lean`, refused by the rule
  `jointly`): each holder of a linear operand acts in the instruction (a computation, a
  narrowing, a case analysis, the owner of what the world gives, the holders of a callee's port)
  or holds what a flow gives in its place. A third decision is of sealed types (`Ty.sealed`: the
  values of a representation under a name, which no literal reads at): no instruction of a
  protocol makes a value of one (`Term.KeepsSeals` is `Term.unsealedAt … = none`,
  `Program/Sealed.lean`, refused by the rule `sealed`), because no row and no function that a
  computation applies has a sealed type in its signature, no coin is drawn at a type that holds
  one, and a flow whose type holds one is a flow of that sealed type itself; the core's own
  operations carry a sealed value and give only what their operands held, and a request may
  give one (its result is any type that is not linear). From it, a role's meaning holds no
  sealed value but those that it was given or got (`roleMeaning_keepsSealed`,
  `Meaning/SealedValues.lean`);
- the laws of the base relation (`Process.SameWhen`, `Process/Same.lean`): an equivalence, a
  congruence for `bind`, `map`, `mapHalt`, `recover` and bounded iteration, which carries a
  property on every path; between processes without effects it is equality
  (`Process.SameWhen.eq_of_noSig`); and the rules of a value that a process can return
  (`Process.CanReturn`);
- places (`Program/Place.lean`, `Meaning/Place.lean`): a term in a wider context, by the one
  structural rule on contexts, erases to the same program (`eraseBody_reindex`) and means the
  same on environments that agree (`Term.denote_reindex`); a term is its first instructions
  filled with what follows them (`Term.fill_splitAt`); replacement: two terms that mean the same
  wherever a run reaches a place give wholes that mean the same (`Hole.fill_same`); and the
  meaning of a term depends on its environment only at the names that it reads
  (`Term.denote_reads`);
- `Term.denote_step` runs the instruction and binds its results for the continuation.
  `Prefix.denote_fill_run` composes a prefix with the rest of a term. The rules
  `Term.step_satisfies` and `Term.step_yields` apply contracts and witnesses to that same
  instruction process. `Term.everyLoop_step` covers nested instructions and the continuation
  on permitted returns. `BodyAnalysis.prefixFact` gives the analysis invariant at the hole
  reached after an accepted prefix.
- For any dialect, `BodyAnalysis.checkFacts_safe` gives loop bounds, safety, valid results and the
  stated guarantees on valid inputs satisfying the requirements. Its hypotheses include lawful
  rules and assertion typing, distinct addresses, and evidence for reached annotations.
  Operation requirements are checked on shared and ordered operations alike. A refused obligation
  carries its place, clause index, assertion, cause and the operand ranges supplied by the dialect.
- `BodyAnalysis.followChecked` checks each definition in its own context. Both walks allocate
  their own leaves while sharing the expression table. The checker compares their skeletons and
  reports the candidate's refusals and places that differ, or its bounds in traversal order.
  `follows_checked_assured` relates the candidate to an independently safe source. The public
  function theorems specialize these judgments to a model and callees satisfying their contracts.
- `FunctionContracts.lawful` discharges the operation laws from the concrete local semantics.
  `Facts/LocalLaws.lean` proves the operand range, return and domain facts used by those laws,
  including `localCall_holds`, `ownedOp_defined`, `ownedOp_yields` and `row_yields`.
  The comparison of printed typed operations uses `Rules.skel_lawful` and the elaborator's laws.
  Every accepted function satisfies its summary and keeps validity. Its loop bounds use the
  places with no role. Each protocol's bounds use the actual projected role under every
  invocation path. Together these give `typed_program_sound` and `Typed.Assured`
  (`Admission/Programs.lean`). The callees of a
  function, the functions before it, stop only `undefined` where their headers say that they
  cannot stop with no check of facts (`Defs.fnTable_stops_undefined`, `Meaning/Stops.lean`), keep
  validity with no check of facts (`Term.denote_valid`), and satisfy their summaries against the
  whole table as against the functions before them, since a summary of a function applies no
  written operation (`Summary.holds_tables`); read over the written operations of a dialect, it
  holds whatever the relation of written operations it is read with (`Summary.holds_lift`);
- the evidence layer (`Evidence/`), for any dialect: a claim moves along the relation "same
  meaning" in a scope, stops included (`Equivalent.claim`), which composes (`Equivalent.trans`),
  so that a term that means the same as an assured term is assured (`Assured.transfer`); two
  terms that mean the same where a fact holds give wholes that mean the same, at any place where
  the fact holds (`replace_with_fact`, from `Hole.fill_same`), and so does a law with a premise
  where the premise is a fact (`ConditionalLaw.apply`); the summary with no requirement and no
  guarantee holds of a definition exactly when, on valid inputs, it never stops undefined and
  returns valid values (`Summary.holds_empty`); and for the function dialect, a summary holds of
  a function's entry in a table exactly when the entry has the contract (`Contract`) whose
  precondition is valid inputs that satisfy the requirements, whose postcondition is valid
  results that satisfy the guarantees, and whose stops are not `undefined`
  (`localSummary_contract`, `Evidence/Call.lean`), so it is knowledge of every call of the
  function (`localSummary_satisfies`);
- the judgments about a function and transformations as steps from an assured function
  (`Transform/StepSound.lean`, `Transform/Assured.lean`, `Meaning/Tables.lean`,
  `Admission/Programs.lean`): each is said on the valid inputs that satisfy the requirements of
  the function's header's summary. A function that the check of facts accepts under its header's
  summary carries safety and bounds against `Callees` (`TypedFn.check_assured`). A successful
  comparison with an independently safe function gives the candidate's assurance and equality
  of meaning on those inputs (`TypedFn.follows_assured`). A function is safe exactly
  when its body is assured, in the sense of `Evidence/`, in the scope of the empty path and its
  inputs bound to valid values that satisfy its requirements, and on each such input every return
  satisfies its guarantees (`TypedFn.safe_iff_assured`); "the same meaning" of functions is
  symmetric and transitive (`TypedFn.SameAs.symm`, `TypedFn.SameAs.trans`). An assured function
  (`AssuredFn`) is made only with its assurance: by admission (`admitFn`), which the check of a
  definition of a program uses too, or by a step from an assured function (`AssuredFn.step`),
  which never admits its source again. A step relates
  functions with the same meaning (`AssuredFn.step_same`); two steps compose with no condition
  on the middle function (`AssuredFn.step_then`); two steps from one function give functions
  with the same meaning (`AssuredFn.step_both`); and the stored form of what admission and a step
  return is what they were given (`admitFn_erases`, `AssuredFn.step_erases`). On valid values in scope, a term of a function returns valid values
  against callees that keep validity (`Term.denote_valid`), and means the same against two tables
  of callees that agree on valid inputs when one keeps validity (`Term.denote_tables`); so a
  program whose functions follow those of another over the same headers, of which no summary has a
  requirement and only the other is accepted by the check of facts, gives every function the
  meaning on valid inputs of the function of the other with its header, the callers of a replaced function included, and its
  functions are safe and keep validity (`Defs.functionsFollow_sound`); the protocols of the two
  programs are not compared, and nothing is said of them. This is the family of relations "the
  same meaning", stated for functions as equality of what they return; the other families
  (guards compared by segment, representations, reductions) are not built;
- what every admitted program carries, of one function of its table
  (`Admission/Functions.lean`: it never stops `undefined` on valid inputs that satisfy its
  requirements, returns valid values on valid inputs, and on valid inputs that satisfy its
  requirements does not stop where its header says so), from which
  the statements about functions and what a scheme computes through a reference are both read;
- a program that extends another (`Admission/Extension.lean`): the tables of a program's
  definitions recur on the definitions before each one, so a definition that is added does not
  change the meaning of a definition that the program already has. A program that further
  definitions elaborate to, after a program, holds each protocol and each function of that
  program with the same header and, under every model, the same meaning (`Typed.Extends`). The
  program of an admission is what the rest of the stored definitions elaborate to after the
  program of the first (`admitted_continues`), so it extends that program
  (`admitted_extends`). The relation carries a definition's header and its meanings; it does
  not carry the bounds of loops, a body, an entry or what a definition reaches, which start
  from `admitted_continues`. It is about definitions *after* a definition: that a meaning
  depends only on what the definition reaches is not stated;
- the proved statements of `Statements.lean` (`Admission/Theorems.lean`): each theorem
  has the statement as its type: for every record of functions whose `admit`, `check` and
  `elaborate`, those that the statement reads, are the definitions `admit`, `check` and
  `elaborateProgram`, and for every admitted program. A program that elaboration gives erases
  to the program by names that was elaborated (`eraseOfElaborated`), and the erased form of a
  typed program elaborates as the program, including protocols
  (`roundTrip`). What `admit` returns is the elaboration of what was given, with the association
  resolved in it (`admitsWhatWasGiven`); `check`, one definition at a time from no headers, gives
  the headers of the admitted program (`checkAgrees`). An admitted program carries that it is
  assured with its annotation (`Admitted.assured`), which `admit` gives it from the theorem of the
  check of facts for a program, that every function satisfies its summary; so of every admitted
  program, however it was made, a function never stops `undefined` on valid inputs that satisfy
  its requirements (`functionsSafe`), returns valid values on every valid input
  (`functionsKeepValidity`), the program respects its annotation (`annotationHolds`), and a
  function whose header says that it cannot stop does not stop on such inputs
  (`headersSayWhoStops`), since such a function stops only `undefined`
  (`Defs.fnTable_stops_undefined`, `Meaning/Stops.lean`); a function that follows the analysis
  of a safe function is assured and means the same (`functionsSame`, which is
  `TypedFn.follows_assured`); a step of transformation from an assured function relates functions
  with the same meaning (`transformSound`, which is `AssuredFn.step_same`), and, over headers of
  which no summary has a requirement, every function of a program whose functions follow those of
  a program that the check of facts accepts means what the function of the other with its header
  means, and the second's functions are safe and keep
  validity (`replacedFunctionsSame`, which is `Defs.functionsFollow_sound`). An execution of the
  network is replayed from its record: a step with a given record has one successor under any
  source (`Step.unique`), so two executions from one configuration with one record end in one
  configuration (`replayed`, which is `Reach.unique`, `World/Network.lean`);
- canonical wire formats, scheme identity and execution (`Format/Canonical.lean`,
  `Format/Theorems.lean`, `Scheme/Identity.lean`, `Scheme/Checks.lean`, `Scheme/Theorems.lean`,
  `Run/Execute.lean`, `Run/Theorems.lean`):
  `canonicalFormat` satisfies `Statements.formats` (`canonicalFormat_formats`): on the values
  that cross (the valid values whose naturals and lengths are below `2^64`) it reads back
  what it writes, reads only what it writes, and writes bytes;
  `schemeIdentity` emits canonical bytes, is injective under an injective vocabulary encoder
  (committing `application` bytes and `ModuleRef.lawMembers`), and satisfies
  `Statements.identityReads` (`schemeIdentity_identityReads`), with versioned injective
  domain tags and full-site labels (`zkc.core.proof/0`, `zkc.core.stmt/0`, `zkc.core.msg/0`,
  `zkc.core.draw/0`) and injective `resolveSessionBytes`;
  `Declaration.resolve` satisfies `Statements.resolveKeeps`
  (`declarationResolve_resolveKeeps`);
  every record of a scheme satisfies `Statements.completeOnARun` (`lines_completeOnARun`) and
  `Statements.completeOnEveryPath` (`lines_completeOnEveryPath`);
  `runProcess` satisfies `Statements.executorRuns` (`runProcess_executorRuns`).

- the world that deploys against the asked one (`Scheme/LinesReplay.lean`,
  `Process/Within.lean`). `Process.Within permitted early R p q`: on every path of permitted
  replies, until `p` stops, `p` asks the effects that `q` asks; where `p` returns, `q`
  returns a related result; where `p` stops with a stop that `early` does not hold of, `q`
  stops there with it; where `p` stops with a stop that `early` holds of, nothing is said of
  `q`. Kept by sequencing and maps, and on a path a returning path of `p` is one of `q`
  (`Process.Within.returned`). The suite's replay (`Lines.Derived.replayed`: `start` on a
  session's bytes, then `absorb` and `squeeze` along a transcript's entries) and the service
  that replays (`Lines.Derived.served`, a channel with no state that answers a coin's request
  by the replay of what it carries). **The constructed verifier where the coins are derived is
  within the constructed verifier of the asked world under the service**
  (`Lines.Derived.verifier_derived_within`; no hypothesis beyond that the
  scheme is derived), by the invariant that the suite's state is the replay of the transcript
  (`Lines.Derived.Replays`, with `replayed_take`, `replayed_drawn`,
  `replayedFrom_statement`), a clause at a time (`Lines.Derived.served_clause`,
  `Lines.Derived.served_run`), a coin's one request by `Lines.Derived.served_draw` (the
  suite's `squeeze` at the coin's reach is the service's answer to the coin's question).
  On a run: `Lines.Derived.deployed_returns` (a returning path of the deployed verifier is
  one of the asked verifier, carried by the service, `Channel.Carried`),
  `Lines.Derived.served_carried` (the steps below are the steps above without the coins'
  requests, `Lines.drawRequest`) and `Lines.Derived.deployed_draws` (no two of
  those requests carry the same operands, and the reply at each is the replay's last units
  at the session's bytes and the transcript of the statement and of everything got, by
  `Lines.Derived.verifier_asks`). Not proved: the equation of the two where the values
  cross; anything of two deployed runs that drew the same units; the prover's line and the
  protocol's.
- no two coins of one run of the verifier ask one question (`Scheme/LinesApart.lean`). The
  transcript has an entry for each element of its view, so two views with one transcript have
  as many elements (`Lines.Derived.transcriptOf_length`); along a path the view does not get
  shorter (`Lines.seenAlong_length_le`) and a request adds its coin
  (`Lines.Seen.length_afterDraw`). So on a
  path of the constructed verifier in the asked world two requests of coins, at two
  steps, do not carry the same operands
  (`Lines.Derived.verifier_questions_apart`), and the operands of those requests
  (`Lines.drawRequest`, `Lines.requestOperands`) have no two the same
  (`Lines.Derived.verifier_questions_nodup`, by `List.pairwise_filter_of_apart`). No
  hypothesis beyond that the scheme is derived. Not proved: anything of a request that is no
  coin's, of two runs, or of the prover's line.
- what the question of a coin names (`Scheme/LinesQuestion.lean`, `Scheme/AbsorbOrder.lean`).
  Every statement of a line above holds whatever the line absorbs. Here: the view of the
  verifier under its asking line (`Lines.Seen`: a message that it got from the prover with
  its site, type and value; a coin that the prover hears, with its site and its reach), the transcript of a statement and a view (`Lines.Derived.transcriptOf`, which does
  not call the line's clause), and three theorems. **The invariant**
  (`Lines.Derived.verifier_asks`): the constructed verifier of the asked world
  (`Lines.constructedVerifier`: the verifier's meaning under the scheme's own lines, with the
  messages as values; the lines are `Lines.verifierLines_asked`) follows an automaton over the events below the
  line whose state is the view (`Lines.seenAfter`; the record's table is not in it), which
  allows a request at the occurrence of a coin's request only of the line's service, for units of the
  suite's unit type, with the view after the request ending with the coin that asked and each of its
  elements at a place of the record (`Lines.Derived.Placed`), and with the session's bytes
  and the transcript of the statement and of that view as operands
  (`Lines.Derived.asksOf`); no hypothesis beyond that the scheme is derived. Under it:
  `Lines.Derived.asking_names` (the line, for a process that asks at occurrences of a
  program and follows the order; by `Process.Follows.under` with the order's automaton above
  the line; a coin is one request and a reading that asks nothing); the order, `Scheme/AbsorbOrder.lean`:
  a role's process that conforms to a shape, as the role that draws the heard coins, asks
  none of them after a message of the prover that `absorbs` refuses
  (`Program.AbsorbsFirst`, `Shape.Conforms.absorbsFirst`, by induction on the shape over
  `Shape.Conforms` with what follows split by the analysis's own flag; `Shape.Conforms.quiet`
  for a shape with no heard coin), where `absorbs` holds wherever the analysis of what is
  absorbed asks (`AbsorbsFlagged`; the closure of the flags keeps it,
  `closeAbsorbSites_raises`), so the verifier of a typed protocol does
  (`roleMeaning_absorbsFirst`), and the cover's clause gives the hypothesis at a record
  (`Lines.derived_flagged`); and `roleMeaning_atProgram`
  (`Meaning/ConformanceOccurrences.lean`). **Injectivity**
  (`Lines.Derived.transcriptOf_injective`): two statements of the entry's types whose values
  cross and two views of typed elements (`Lines.Derived.Typed`: placed, with a value that
  crosses) with one transcript are one statement and one view, under the suite's unit
  layout's law at the scheme (`Lines.UnitsLawful`; from the leaves' law by
  `Lines.UnitsLawful.of_leaves`); by the labels' injectivity and distinctness,
  `Format.ReadsBack.cancel` and the cover, which also decides that two absorbed messages at
  one site have one type (`Lines.Derived.Covered.oneType`). The cover decides as well that two
  entries of the table of derived coins at one site have one type, one law and one reach
  (`Lines.Derived.Covered.oneCoin`); a coin of a view is at a place of the record with its
  reach, so two coins of a view at one site have one reach (`Lines.Derived.placed_reach`): the
  reach in a question is the record's. **The two together**
  (`Lines.Derived.asksOf_injective`): two requests with the same operands, each at the occurrence
  of a coin's request, that the automaton allows from two statements and two views have one statement
  and one view, for statements
  of the entry's types (`Lines.statement_types`, from `statementValues_types`) and values
  that cross; and of two runs (`Lines.Derived.verifier_question_names`): the verifier at two
  parts of inputs, on two paths (`Process.Path`) that each arrive at a coin's request with
  the same operands, has one statement and has seen the same (`Lines.seenAlong`), by
  `Process.Follows.at_path` (`Process/Paths.lean`, with `Process.stateAlong` and the
  computable `Process.pathBy`). No clause is stated at the end of a run.
  **The session** (`Lines.Derived.asksOf_session`): two requests with the same operands, each
  at the occurrence of a coin's request, that the automata of two records allow are of records with one
  session; a resolved record's session is its
  declaration's (`Declaration.resolve_session`, `Scheme/Theorems.lean`, through
  `resolveDerived_session` and `resolveProved_session`), which names the declaration and the
  definitions that it reaches (`Declaration.resolve_session_names`); on two runs,
  `Declaration.question_names_scheme`. Not proved: that the
  values which the verifier is given cross; the derived world as the asked one under a
  replay of the suite; a request of the program's own to the line's service; injectivity at
  values that do not cross.

Stated on a scheme's lines and not proved: `Statements.deployedSafe`. The core has no statement yet of completeness under the sampler,
or for every path in the world that asks a service, of what a role under its lines asks,
of what the tables of a record cover, or of the asking world's link to an ideal random oracle
with the separation of its queries; the handlers that deployed a scheme before the lines had each, and
they are removed with the specialization of a role to closed code, which does not return (a
backend reads the record of the lines).

Defined: everything else, from the terms and their meanings to the network and its runs.

Still to be built:

- `elaborateProgram`, `admit`, `check`, `canonicalFormat`, `Declaration.resolve`,
  `schemeIdentity` and `runProcess` implement their entries of `Functions`. The open entries
  are `eraseRole` and `schedule`;
- `rolesSafe` holds for every admitted open role on valid inputs and permitted replies, as
  the case of the same safety on every valid reply (`rolesSafe_validReply`).
  Its projection establishes the requirements of each function it calls.
  Remaining statements include `realized`, `anyOrder`, `recordsAreValid`,
  `schedulerRuns`, `deployedSafe`, and the completeness of a scheme's lines
  with derived samples and, for every path, in the world that asks a service.
  A partial external source can leave the network quiescent while a role waits for a draw.
  The current scheduler contract then requires a report other than `limit`, but its `blocked`
  report recognizes only a missing message. This case needs a progress premise or a reporting rule.
- for transformations, only the family "the same meaning" is built, for functions, as a step
  from an assured function (`AssuredFn.step`). Not built: a transformation as a record of its
  contract, its relation and its evidence; the other families of relations (guards compared by
  segment, representations, reductions); facts carried from one program to another by a
  correspondence of their places; the comparison of two programs whose functions have
  requirements (`Defs.functionsFollow_sound` asks that no summary has one: its general form needs
  that the requirements hold at every call that a run reaches); lines for programs whose
  suite, layout, or sampling helper functions have requirements (the resolution takes
  helpers whose headers have none);
  deciding, where a definition returns, a guarantee that names an application of a
  written operation (it is refused there: the analysis does not know that the application has a
  value); a guard whose condition is
  already known true dropped or added on either side (every guard of the second term must be the
  skeleton's next entry); a loop or a choice that only computes and that nothing uses dropped,
  and two loops fused (every form of control stays in the skeleton); the comparison of the
  protocols of two programs;
- the index of a definition (bindings, uses, captures of a region, summaries, each query with
  its lemma) and the facts that the analysis knows at a place, as one thing that a
  transformation and a proof can ask: of the index only `Term.reads` is built, and the analysis
  keeps what it knows to itself;
- single assignment is decided for every admitted function and no theorem uses it yet: the
  value form reads names through a scoped context of identifiers. It is, for now, a contract of
  the stored form and of the untrusted transformations.

`Process/`, `Program/`, `Meaning/` and `Projection/`, and the data of `Admission/`, are what
the projection theorem and the meanings stand on; `Evidence/`, `Value/` and the analysis of
`Facts/` are built for any dialect, with the instance of the function dialect in
`Facts/Local.lean` and `Facts/LocalLaws.lean`; `Transform/` is built for functions; `Format/`,
`Scheme/` and `Run/` hold the canonical wire format, a scheme as its lines and the executor
with their proofs. `World/` is defined and
type-checked, with the network scheduler still to be built.

## Tests

The tests of the core are the library `ZkcCoreTests` (`Zkc/Tests/Core/`), whose checks the
kernel runs when they are built:

- `Shapes.lean`: protocols of different shapes written as typed programs by names, with what
  elaboration decides about each, and meanings that compute; what holds of every result
  holds on every path; it gives the other tests `var`, the
  notation for a variable of a typed term written by hand, whose proof that the context has the
  name is decided by evaluating the context;
- `Controls.lean`: controls at the edges of the definitions (the world, the scheduler, the
  retry of an attempt, distinct keys, codecs, linear use, who proves, forks, laws and contracts of functions at their calls, the lookup of a definition), and
  the theorems that are the reasons for the definitions' shape;
- `Consumers.lean`: each consumer's side, written against the core;
- `Operations.lean`: for each written name of an operation that the core owns, a function that
  elaborates, whose erased form elaborates back and is the function by names; written forms
  with other types, numbers or item types refused;
  the operations that would copy or drop a part refused at a linear type, and so is giving a
  sequence of linear items a size; each meaning at a value, and each domain at a value outside
  it;
- `Elaboration.lean`: for each rule of elaboration that a program of functions can break, except
  `row` (over the standard vocabulary, `Tests/Vocabulary/Core.lean`), `association`
  (`Admission.lean`) and `summary` (`Summaries.lean`), and each condition of a body, a program by names that is accepted and one
  that is refused, compared with the whole refusal (rule, place and what the rule found); where
  a refusal is at each construct (a name not in scope, the number of results, a refusal inside
  or after a region, the first missing name); the literals of each type; linear use at each
  construct, each refusal naming the value, and each kind of type that is linear, with a
  vocabulary whose nominal type is linear; single assignment at each place that binds a name (a
  result bound twice in one body, two results of one instruction, an input of the definition
  bound again by a result and two inputs with one name, an input of a region with the name of a
  value around it, sibling regions of a choice and sibling arms of a case analysis, the blocks
  of a stepped loop, a name bound again as the results of a choice, of a case analysis and of a
  loop, and of a choice inside a block, whose place has the block), each refused by the rule
  `assignment` with its place and the name, and one
  name in two definitions accepted; the case analysis without an arm that the erased form
  cannot tell apart; and the round trip of each accepted program in both directions;
- `Facts.lean`: the check of facts on functions written by names, typed (`typeFn`) and checked
  (`TypedFn.check`): the conformance cases of the
  reference that a function can express, by their identifiers, accepted or refused as the case
  says with the whole refusal, except one that the table accepts since it places the operands of
  a sum in one order, named for what it shows (`facts-commutativity-recovered`: a fact on
  `i + 1` holds of `1 + i`, as it does of a new name bound to `1 + i`); for each operation with a domain and for a restricted row, an
  application accepted and one refused; sharing and the scope of facts in sibling regions, in
  loops, after a choice, and of a new name where a program would bind a name again (which
  elaboration refuses by the rule `assignment`); a loop over a range whose end is a
  run-time value; a power too large to compute, and the limit; what the check does not conclude
  (a range from a comparison with a value whose range is not one number, an order with an
  offset, the range of a sum from its first value), each refused with the whole refusal; which
  code does not run: the body of a loop of the written count zero, an arm whose payload has no
  value, a function with an input that has none, and not the arm that a loop's index never
  takes (`N-TY9e`) nor the code after a guard that contradicts what is known; what each
  condition teaches (`and`, `or`, `==`, `!=`, an order, a sum, a difference, the shapes of a
  choice), and that the operands of a conjunction are learned in the order written: `e && t`
  accepted and `t && e` refused, where `e` gives a number that `t` needs, and that an equality
  learned false teaches the same in either order of its operands; what case analyses, choices,
  blocks, payloads and carried sums give of a natural;
  the ranges of each arithmetic operation and conversion; code that does not run after an
  operation or a loop whose results have no value; the place of a refusal and of a bound inside
  a block, and the order of the bounds; and which types have no value;
- `Following.lean`: whether a function follows the analysis of another, on pairs of functions
  written by names with one header, typed (`typeFn`), the second following the analysis of the
  first (`TypedFn.follows`), with whether the second differs nowhere (`decided`) and the whole
  verdict, no place that differs and no refusal (`safelyFollows`): a repeated computation shared, computations reordered between
  guards or moved around them with the guards in their order, a computation moved out of a loop,
  other names for the values, a call of a function that cannot stop shared, `x + y` against
  `y + x`, `x == y` against `y == x` of naturals and of truth values, and a product and a sum with
  their operands exchanged in a loop after a guard, each accepted; `x - y` against `y - x`,
  `(x + y) + z` against `x + (y + z)` (following does not know associativity), a row of the
  vocabulary with its operands exchanged, `e && t` against `t && e` (a conjunction keeps the order
  written), guards in the other order, one of two guards dropped, a call of a function that can stop moved
  across a guard, two loops against one (following does not fuse loops), and another key on a
  guard, each refused; each instruction kept in order, accepted: a choice, a case analysis, a
  block, a loop as often as a value says and a call of a function that can stop, each with other
  names, a value moved out of and into a region of a choice, and a value moved across a call of a
  function that can stop; pairs that differ in one thing, each refused by the comparison of that
  thing: a guard's condition or reason, a choice's condition, the subject of a case analysis, a
  loop's initial values or count, a block's number or key, and the operand, the callee or the key
  of a call of a function that can stop; the theorem for functions applied to two pairs accepted
  whole, `x + y` and `y + x` the second; and, on the walk of the analysis over a toy dialect, an
  attempt followed by the same attempt with other names, accepted, and by one with another key,
  which differs at the attempt. Comparison distinguishes returning an input from returning
  a fresh reply to the same question, and the two terms give different answers. An attempt
  whose settlement cannot return runs its actual skeleton. The failing continuation alone cannot
  run the return skeleton;
- `Transform.lean`: transformations of functions as steps from an assured function: a function
  with unused and repeated operations, in its body and in a loop, admitted (`admitFn`), a step to
  what `removeUnused` gives and a step from the result to what `shareRepeated` gives of it, each
  stored result compared whole, each step accepted, and the chain composed by
  `AssuredFn.step_then`, its middle function never admitted again; the two passes on a function
  with a choice, a case analysis and a block, with unused and repeated operations inside and
  around them, each result compared whole and each step accepted, the second from the result of
  the first; one admitted function whose loop runs as often as a value with an upper end, and one
  step from it, with the bounds of both, `TypedFn.check_assured`, the safety and the bounds that an
  assured function carries, `TypedFn.safe_iff_assured`, `admitFn_erases`, `AssuredFn.step_erases`
  and `AssuredFn.step_both` applied to them; a target refused by elaboration; three targets that
  read a value with a domain before what justifies it (an inverse moved above the guard that it
  is not zero, read before a choice in whose region it was justified, read before a loop in whose
  body a guard justified it), which follow their source with no place that differs and which the
  analysis refuses while it follows, so that the step refuses each with the target's refusal, and
  the control that, in the field of two elements written there, the first of these targets stops
  `undefined` on the input zero where the source stops at its guard; a target refused while it
  follows that also differs, refused with both; a target that differs from its source (two guards
  exchanged), refused with the place where it differs; a source that the check of facts refuses,
  which `admitFn` refuses with its whole refusal, so that no step can be asked of it; a target
  that computes another result, refused where it returns; a target with the operands of a sum
  exchanged, accepted; three functions as the passes treat them, each with its whole verdict: two
  linear values that `shareRepeated` shares, which the step refuses by the rule `linear`, `a + b`
  then `b + a`, which `shareRepeated` leaves as they are and whose sharing written by hand is
  accepted, and an unused restricted subtraction after the guard that justifies it, which
  `removeUnused` drops, accepted; a program of two functions whose callee is replaced by what
  `removeUnused` gives, which follows the first, with `Defs.functionsFollow_sound` applied, from
  the first program's acceptance and that no summary of its headers has a requirement, to the
  caller and to the safety and validity of the second program's functions; and a callee replaced by one that computes another result, which
  does not follow and whose meaning on a concrete input is another;
- `Domain.lean`: the domain of an operation kept in order, what an operation kept in order
  guarantees, and a body under a summary, on a dialect written there with a natural and a positive
  natural and four operations, each kept in order: the decrement, from either type to a natural,
  which stops `undefined` on zero and otherwise asks the world one question and returns its operand
  less one, and whose written form requires its operand to be at least one; the half of a natural,
  which asks one question and returns the half of its operand, and whose written form guarantees
  that its result is at most its operand; the opaque half, which computes the same and guarantees
  nothing; and the subtraction, which stops `undefined` when its second operand is larger than the
  first and whose written form requires it to be at most the first: its rules lawful for its
  semantics, with every law and for every permitted reply (`domainRules_lawful`); the decrement
  applied to a positive input accepted by the check of facts, with `BodyAnalysis.checkFacts_safe` applied
  to give that it never stops `undefined`; applied to a natural input, refused at the operation
  with the requirement that is not justified and what was known of the operand; the control that
  on the input zero the term on naturals is the stop `undefined`, and on a positive input the
  question followed by the return; the term on positive naturals with other names, which follows
  the first and is accepted; the decrement applied to a natural input under the summary that
  requires the input to be at least one, accepted, with `Summary.Holds` for it from
  `BodyAnalysis.checkFacts_safe`, and the control that the input zero is excluded by the summary's
  requirement; a body that returns its input under a summary that guarantees the result to be at
  least one, accepted when the summary also requires the input to be at least one and refused at
  the definition's exit by the rule `guarantee` when it does not; and the subtraction of the half of
  the input from the input, accepted, since what the half guarantees is learned where it returns,
  and with the opaque half refused at the subtraction, each with the whole verdict;
- `Summaries.lean`: summaries of functions, on functions written by names over the vocabulary
  with a field of `Facts.lean`, each with its whole verdict: a function that divides by its second
  input, admitted under the summary that requires that input to be at least one and refused at the
  division under the empty summary; a caller that guards that its divisor is at least one and calls
  it, admitted, and one that calls it on inputs of which nothing is known, refused at the call with
  the callee's requirement, and the same call of the function with the empty summary admitted; a
  decrement after a guard whose summary guarantees that its result is at most its input, admitted,
  and refused at its exit by the rule `guarantee` under a guarantee that its body does not
  establish; a caller that subtracts the decrement's result from its input, admitted, the
  guarantee learned where the call returns, and refused at the subtraction when the guarantee is
  removed from the callee's summary; `Summary.Holds` for the dividing function in every model,
  from what admission carries and from `TypedFn.check_assured`, and the control in the field of two
  elements of `Transform.lean`: on the divisor zero, which the summary's requirement excludes, the
  function's process is the stop `undefined`, and on the divisor one it returns the quotient; a step
  from the dividing function admitted with an unused product to what `removeUnused` gives,
  accepted, with `AssuredFn.step_same` applied; summaries that elaboration refuses by the rule
  `summary` at the definition (a requirement on the result's position, a guarantee on a position
  beyond the inputs and the result), and one whose guarantee names the result, elaborated (a
  requirement on an application of a written operation cannot be written: a summary is over no
  written operation); and the round trip of a program of a function with a summary and its caller
  in both directions, the summary in the header that elaboration gives;
- `Subjects.lean`: what is known of a computation, said of the subject of the instruction that
  runs it, on the vocabulary with a field of `Facts.lean`: one function, the sum of two products
  `a * b + c * d` of naturals, presented three ways in a caller of four inputs, as typed terms
  written with `var`: a callee whose body computes it, called by the caller (its body is the callee
  by names, which the check of facts accepts); a block in the caller whose body is the same
  instructions; and the instructions in line. For each, a witness, in every model, that the subject
  yields the function: the call by the law of the callee (`Law.yields`), the block by its body, and
  the last instruction in line, the sum, on the starts that the two products before it give, each
  body known from the operations that the core owns (`ownedOp_yields`) and the rule of an
  instruction (`Term.op_yields`). One law of the function, proved once as mathematics, that
  exchanging the two products gives the same number, and from it, for each presentation, by the
  same lemma (`Term.equivalent_of_yields`), that the caller means the same as the caller with the
  two products exchanged (the call's operands, the operands that the block's body reads, the last
  instruction's operands). The controls: the call of the sum of two products and the call of a
  callee that returns the first product only both satisfy "the result is at least zero", and the
  second yields no witness of the sum of two products (a contract is not a witness); and a callee
  that stops at a guard on some valid input, whose call satisfies the contract that it returns the
  sum of two products with that stop allowed, and does not yield it;
- `Stepped.lean` checks splitting and filling prefixes on the function bodies of `Subjects.lean`,
  and exact erasure of the elaborated choice inside a loop in `N-TY9e`. It proves the meaning
  of the sum of two products from the instruction equations, including the process of the first
  two steps as a prefix. A loop that runs twice satisfies a bound of two and violates a bound
  of one.
- `Place.lean`: places inside a term, on a dialect of truth values written there (it has guards
  and attempts): replacement (`Hole.fill_same`) of a value that nothing uses in the body of a
  loop inside an attempt, and there of the carried value by the input, which differ only on
  environments of the body that no run reaches; a replacement after a guard that differs only
  where the guard stops, accepted, and the control, one that differs where the guard holds, for
  which the premise of replacement fails and the wholes do not mean the same; a term that means
  the same in two environments that agree on what it reads (`Term.denote_reads`), and gives
  different results in two that differ there; a term split after two of its instructions and
  after more than it has, each filled back (`Term.fill_splitAt`); and a term in a wider context,
  with its meaning (`Term.denote_reindex`), and the control of an environment that does not
  agree, on which the meaning differs, and with its erased form (`eraseBody_reindex`);
- `Admission.lean`: `admit` and `check` on programs of functions: a program of two functions
  admitted with its whole annotation; admission stopped at the first refused definition, with
  every refusal of it and nothing of a later one, for a refusal of the check of facts and for
  one of elaboration; `check`, one definition at a time, giving the headers of the admitted
  program; an association whose key names a definition, resolved in the admitted program, and
  one whose key is no definition, refused by the rule `association`; a protocol refused. The headers
  are compared whole, by the kernel;
- `Deployment.lean` and `Deployment/{Fixtures,WitnessFixtures,LineGrind,FunctionTerms,LineCarries,LineLeaves,LineRetries,LineComplete,LineEveryPath,LineQuestion,LineProperties,Conformance}.lean`:
  concrete non-vacuous, kernel-checked witness instantiations of the proved Core theorems
  (including `Statements.formats`, `canonicalFormat_lawful`, `Lines.LayoutLawful`,
  `Lines.streaming_carries` at a scheme of nominal leaves and at one whose message is composed of three leaves, `Lines.compact_carries`, `Lines.provesOwn_returns` at the
  retried fixture, `Lines.complete_on_run` at seven instances (read as it comes; a carried challenge and a recovered commitment; a retry whose attempt `0` aborts; an authored scheme with no line; blocks under an application; a retry whose abort reads the public coin; the world that asks a service), each on a run made by `runProtocol`, and a control whose recovery gives the statement's point, where the theorem's hypothesis on the recovery (`Lines.Recovers`) is false of the run, `roleMeaning_conforms` and `roleMeaning_abortsInside` at protocols with an
  application, a loop, a choice and blocks, `Lines.complete` at each case of its outcome, with `Lines.CompleteFor` proved by `Process.followsBy` in the kernel at every number of the attempts and the accepted case taken from the outcome with the runs of the instances on a run (`Lines.Outcome.accepted`), the other cases shown from runs: accepted at the number `0` at four records with no retry (Schnorr read as it comes; Schnorr with its challenge carried and its commitment recovered, where the recovery is checked at each of the eleven challenges; an authored scheme; blocks under an application, with two coins and so a hundred and twenty-one paths); accepted at the number `1` of the retried scheme and at the number `2` of the scheme whose abort reads the public coin; a coin's draws run out at the Schnorr scheme over a suite whose decoder gives nothing for most bytes (every hypothesis holds and the scheme is not accepted) and at the retried scheme over that suite at the number `1`, after an abort; every number aborts at the scheme whose abort reads the public coin against a source whose nonce gives the aborting challenge at each number; the end of each of the eleven paths at each number of the two retried schemes; and four controls by one walked path each (`Process.walk`): the scheme whose recovery gives the statement's point fails the hypothesis by the recovery's condition, at a witness that is not the statement's the protocol of a scheme with no retry stops, at the retried scheme and such a witness the protocol stops with a stop that is no abort of the prover's, and the protocol whose abort reads the public coin under a scheme that declares no retry stops with the prover's abort, which only a declared retry allows, `Lines.Derived.transcriptOf_injective` and `Lines.Derived.verifier_asks` at the Schnorr record (the unit layout's law there; two statements and two commitments with two transcripts; the view on one walked path of the verifier under its own lines), and line projection/blame/injectivity
  properties).

Finite-model concrete execution regressions for a scheme's lines live in the companion
computable library `ZkcCoreExecTests` (`Zkc/Tests/CoreExec/`, run natively by `zkc-core-tests`
under `lake test`): canonical wire formats, versioned scheme identity and domain separation
(`application`, `sessionTag`, full-site `through` path separation, law-keyed `SuiteSlot.decode`,
trailing-message absorption elision), `Declaration.resolve` behavior and
fail-closed refusal rows (including the compile-time exhaustiveness theorem
`every_check_has_a_row_or_a_reason`), rows of the two roles under their lines across streaming,
compact, carried, sampled, asking-world, looped, applied, branching, diamond-DAG, and retried
schemes, and role ownership admission controls.

In `lean/compiler`, `lake build` builds the core, vocabulary, subject library and audit;
`lake test` builds `ZkcCoreTests` and `ZkcVocabularyTests` (checking every mathematical witness
through the kernel) and executes `zkc-core-tests`; and `lake exe zkc-audit` audits the core,
vocabulary, subject library, and core and vocabulary tests: no
axiom beyond `propext`, `Quot.sound` and `Classical.choice` in any declaration, the replay of every declaration
through the kernel, and four rules on imports (a module of the core imports only the core,
`Init` and `Std`; no module of the core imports a module of the tests or of the tools; the root
imports every module of the core; and the rule of layers: no module for any dialect, as the
audit lists them (`coreGeneric`, `Tools/Audit.lean`), imports, directly or through other modules,
a module about one dialect or about the vocabulary (`coreConcrete`), and no module is in both
lists). The audit does not check the
order of the directories or the rule on modules of proofs.
