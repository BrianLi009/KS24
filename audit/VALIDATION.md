# Publication validation (2026-11-26)

The following checks were completed on the proof package before publication:

- Built `SkyLadder` and `skycheck` from the copied project sources using Lean 4.28.0 and the pinned dependency graph. The project build completed successfully (3,133 Lake jobs including dependencies); pre-existing unused-simp linter warnings remain. The dependencies' existing build cache was reused. See [lean-build.log](lean-build.log).
- Inspected axioms for all named theorem components in the blueprint. The listed dependencies are standard `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`. See [lean-axioms.log](lean-axioms.log).
- Reconciled exact structure identities for every order 1–24 against retained logs: **2,200,309** final structures, with no remaining coverage gap. Checked level-to-final projection, enumeration partitions, base-library certificate IDs and acceptance logs, the two extension entries, and every order-24 supplement and cube partition. See [coverage.json](coverage.json).
- Matched all 49 applicable previously recorded decoded-file hashes to the packaged inputs. The existing theorem modules and `Main.lean` are unchanged from the source development.
- Stream-verified every release certificate archive against both its compressed SHA-256 and its individual decoded member hashes and sizes: **98 inputs**, 11,003,483,120 decoded bytes. Tested actual extraction and hash validation of all 88 inputs in the orders 1–22 archive. See [archive-validation.log](archive-validation.log).
- Validated the blueprint's 21 nodes, its explicit runtime/aggregation boundary, and its mapping of all certificate inputs to repository evidence and release assets.
- Passed 10 negative/guard tests, including actual compiled-checker rejection of solver UNKNOWN, SAT, and UNSAT accompanied by an empty invalid LRAT file. These tests use mock solvers, not graph search. See [script-tests.log](script-tests.log).
- Smoke-checked the new recheck runner on enumeration and per-structure certificates for orders 1–6: 12 jobs accepted. This limited replay validates the wrapper workflow; it is not a fresh full replay of all orders. See [smoke-checks.log](smoke-checks.log).
- Checked that all 103 jobs in the complete replay plan are specified, including all order-24 primary and supplementary partitions. Inspected the rendered blueprint for readable labels and overlap.

**Not performed:** the original combinatorial graph search, a full replay of all expensive certificate checks, or recovery/replay of the deleted original LRAT traces. The release preserves historical acceptance evidence and supplies a repeatable fresh-check workflow; the trusted base and historical provenance limitations remain explicit in [TRUST.md](../docs/TRUST.md).
