# Claim and trusted base

The supported result is the computer-assisted exclusion of Kochen–Specker sets of at most 24 vectors in real three-dimensional space, hence a lower bound of 25. `Spec.lean` defines admissibility, orthogonality, 010-colouring, `IsKS`, and `NoKSUpTo`. This specification should be reviewed against the mathematical claim.

The final implication is `SkyLadder.noKS_of_certified_extended` in `LibExtend.lean`, specialized conceptually to `M = 23`, `N = 24`. Its hypotheses are accepted obstruction certificates for the extended library, certified orders 1–23 over the base library, and a certified order 24 over its extension. `orderCertified_append` preserves prior accepted certificates when library entries are appended. `combOrder_zero` handles order zero without computation.

The library's Lean proofs are checked by the kernel. Their axioms are inspected with `AxiomAudit.lean`; the recorded output is in `audit/lean-axioms.log`. The project does not contain an unconditional, closed kernel term instantiating the entire numerical result. Certificate evaluations and the assembly of their results take place outside that kernel proof.

The operational trusted base includes:

1. The Lean kernel and its standard foundational axioms, together with accurate specification of the intended theorem.
2. Faithful compiled evaluation of the Lean checker, its compiler/runtime, the operating system, and hardware.
3. Correct parsing and reading of the exact files, including the streaming implementations in `Main.lean`. Pure-function equivalence theorems do not verify the entire I/O program.
4. Correct partition selection, successful coverage of every required structure/cube/library entry, and accurate log aggregation. `scripts/audit_coverage.py` checks this accounting and is itself ordinary reviewed Python, not kernel-verified code.
5. For the retained historical evidence, accurate and authentic reports of checker execution. Historical logs do not contain a complete per-run hash manifest of every input, executable and environment. Publication hashes bind current artifacts; they cannot establish that missing historical provenance retroactively.

CaDiCaL is not trusted to establish unsatisfiability merely by its answer. `runOne` and `solveCheck` require exit status **20**, load the LRAT proof, and accept only after Lean's checker accepts it. Exit 0 (`UNKNOWN`) and exit 10 (`SAT`) are rejected. A cube certificate additionally requires a proof that its cubes cover all possibilities and a checked refutation for each cube.

The historical executable removed each CNF/LRAT pair after checking. The original LRAT traces therefore are not archived here. The stored clause witnesses, symmetry data and cube lists reconstruct the checking problem; a fresh certificate recheck generates new LRAT traces and validates them. A no-search coverage audit does not replace that mathematical verification.

Lean and Mathlib remain pinned external build dependencies. `third_party/lean4-lrat` is a review copy of the relevant upstream checker/proof sources, not a replacement toolchain or a claim to vendor all foundational dependencies. The base and extended obstruction libraries are supplied exactly as used for the accepted checks; older search libraries are not part of this evidence package.
