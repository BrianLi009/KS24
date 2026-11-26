# KS24: a certified lower bound of 25 for Kochen–Specker sets in ℝ³

This repository contains the Lean soundness proofs, certificate inputs, retained verification logs, and coverage accounting for **orders 1–24**. Together they support the computer-assisted statement that every Kochen–Specker set in real three-dimensional space has **at least 25 vectors**, under the trusted base described below.

The mathematical specification is [`NoKSUpTo 24`](lean/SkyLadder/Spec.lean). The Lean development proves that accepted certificates imply this statement. The numerical instance is assembled from executions of the compiled checkers and their logs; it is **not a single closed, fully instantiated kernel proof of `NoKSUpTo 24`**.

## Proof blueprint

[![Proof blueprint: from geometry, enumeration, obstruction certificates and checked LRAT proofs to NoKSUpTo 24](docs/blueprint.png)](docs/blueprint.pdf)

Every node has an entry in the **[blueprint evidence index](docs/BLUEPRINT.md)**, linking its Lean proof, input files, logs, or explicit trust assumption. The [diagram source](docs/blueprint-figure.tex) and [machine-checked component map](manifests/blueprint.json) are included. Arrows into the final numerical statement cross the explicitly marked compiled-checker and log-assembly boundary.

## Contents and release

- [`lean/`](lean): complete project proof sources and executable checker; Lean **4.28.0** and a pinned Mathlib dependency lock.
- [`data/`](data): the 1,105-entry base library, its two-entry extension, and all 67 order-24 hard-case certificate blocks.
- [`logs/`](logs): retained enumeration, per-structure, obstruction, and supplementary verification records for orders 1–24.
- [`audit/coverage.json`](audit/coverage.json): exact-identity accounting for **2,200,309 final structures**, including all order-24 repairs and cube partitions.
- [`scripts/`](scripts): checksum download/extraction, coverage audit, and a 103-job certificate recheck plan.
- [`third_party/lean4-lrat/`](third_party/lean4-lrat): pinned review copies of Lean's LRAT checker and soundness proofs, with their license.
- **[Release v1.0.0](https://github.com/BrianLi009/KS24/releases/tag/v1.0.0)**: large certificate inputs (about **1.27 GB compressed**, **11.00 GB decoded**) and the pinned CaDiCaL source archive. Large files are release assets of this same repository.

The [artifact manifest](manifests/artifacts.json) records every input's decoded SHA-256, size, and containing release asset. [Asset checksums](manifests/SHA256SUMS.assets) and [repository checksums](manifests/SHA256SUMS.repository) bind this publication. They are current publication hashes, not retroactive execution attestations.

## Get and inspect the evidence

Requires Python 3.10+ and the `zstd` command. Allow at least **13 GB free disk space** for downloading and extracting; Lean/Mathlib and verification scratch space are additional.

```sh
git clone https://github.com/BrianLi009/KS24.git
cd KS24
python3 scripts/artifacts.py --extract
python3 scripts/audit_coverage.py
python3 scripts/check_blueprint.py
```

The audit reads inputs and saved logs; it **does not rerun the graph search, invoke SAT, or replay LRAT proofs**. It checks exact structure identities, enumeration-to-final-list consistency, partition counts, supplementary coverage, obstruction-library coverage, and hashes. Its conclusions remain conditional on the authenticity and accuracy of historical log reports.

## Build and recheck certificates

Install the Lean toolchain through `elan`, then:

```sh
cd lean
lake exe cache get
lake build SkyLadder skycheck
lake env lean AxiomAudit.lean
cd ..
python3 scripts/verify.py
```

The last command prints the full verification plan. To execute it with the pinned CaDiCaL build, use the [verification instructions](docs/VERIFY.md). Certificate rechecking reconstructs CNFs and **regenerates and checks LRAT proofs**, which can be expensive. It does not regenerate the basis structures or rerun the original graph search.

**The original individual LRAT traces were deleted after checking.** This release contains the inputs needed to regenerate them, the verified checker sources, and the retained acceptance logs. It does not claim to archive those deleted traces.

## Coverage and trusted base

Orders 1–22 account for 104,387 final structures; order 23 accounts for 347,189; order 24 accounts for 1,748,733. Order 24's primary records cover 1,748,729 identities. The four remaining identities are closed by `q1.cert`, two blocks in `l34.cert`, and `s8.cert` with all 12 cube partitions and its coverage proof. Several supplementary wrapper logs correctly end with `ok=false`: each checks a specified subset of a larger partition. The coverage audit requires the exact complementary identities and counts; a failed or missing case cannot be replaced by a blanket success assertion.

The trusted base comprises the specification's correspondence with the intended KS problem; Lean's kernel and foundational axioms; faithful execution of the compiled Lean checker, parsers and runtime; file integrity; and correct assembly of separate runs and logs. SAT solvers, certificate producers and graph generators supply witnesses whose mathematical content is checked. See [TRUST.md](docs/TRUST.md), [coverage details](docs/COVERAGE.md), and [publication validation](audit/VALIDATION.md).
