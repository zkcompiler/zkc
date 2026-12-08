module

public import ZkcFormal.Tree.Extracts

@[expose] public section

/-!
The commitment module of a hash tree, and its extraction bound from the library's bound for
sequential commitments.

- `ZkcFormal/Tree/Module.lean`: the module on the library's objects (`treeCommitment`). A token
  is a configuration and a root, an opening the library's batch opening, the check the
  library's batch verifier, a table the list of a tree's leaves.
- `ZkcFormal/Tree/Phases.lean`: the library's adversary of a computation with the hash and the
  naming of tokens (`adversary`), and the library's program at it (`game`).
- `ZkcFormal/Tree/Extracts.lean`: the bound's game over the hash alone is that program with the
  result read off (`hashGame_eq`), and the module's bound (`treeCommitment_extracts`).

The reduction of a module's bound to a game over the hash alone is generic in the module and is
in `ZkcFormal/Committed/HashOnly.lean`.
-/
