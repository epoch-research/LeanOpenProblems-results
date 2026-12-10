import Submission.TerminalCleanup.Tokens

/-!
# Mixed-role terminal cleanup

Public entry points are `TerminalCleanup.PathSystem.hasDecomposition`, its
exact-edge-set adapter, `TerminalCleanup.stored_hasDecomposition_of_paths`, and
`TerminalCleanup.supported_store_hasDecomposition`.
All conclusions use the existing exact cycle-and-single-edge decomposition
predicate. Internal labels may coincide with terminals or with labels of
other paths; no proper coloring or global separation of roles is required.
-/
