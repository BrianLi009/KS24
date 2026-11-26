# Verification instructions

Run commands from the repository root unless a block explicitly changes directory. Python 3.10+, `zstd`, Git, and a C/C++ build toolchain are required. Lean is pinned to `leanprover/lean4:v4.28.0`; Mathlib is locked to commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`. Preserve `lean/lake-manifest.json`; do not run `lake update` for reproduction.

## 1. Download and validate inputs

```sh
python3 scripts/artifacts.py --extract
python3 scripts/artifacts.py --verify-inputs
```

Downloads go to `artifacts/downloads/`; decoded inputs go under `artifacts/orders/` and `artifacts/obstructions/`. SHA-256 and size checks apply both to release assets and each decoded member. Extraction accepts only the enumerated regular files. To download without extracting, omit `--extract`. To check a populated download cache without network access, use `--check-only`. Add `--check-contents` to stream-check every decoded hash without storing the 11 GB of extracted files.

Allow at least 13 GB free for artifacts, plus space for the Lean/Mathlib toolchain and verification scratch files. Rechecks can require substantial CPU time and RAM. The supplied runner executes jobs sequentially to limit concurrency; this is not a wall-time estimate for a full replay.

## 2. Audit retained logs without searching or solving

```sh
python3 scripts/audit_coverage.py
python3 scripts/check_blueprint.py
```

The coverage report is written to `verification/coverage.json`. Compare it with `audit/coverage.json`. It verifies every decoded input hash and exact final-structure coverage, including the order-24 supplements. It does not establish fresh SAT, LRAT, polynomial, or enumeration-witness acceptance. See [COVERAGE.md](COVERAGE.md).

## 3. Build the formal development and checker

With `elan` installed:

```sh
cd lean
lake exe cache get
lake build SkyLadder skycheck
lake env lean AxiomAudit.lean
cd ..
```

`lake build SkyLadder` checks the project's theorem development; `skycheck` builds its executable checker. The shipped axiom inspection uses only standard `propext`, `Classical.choice`, and `Quot.sound` where required, with no `sorryAx`. The exact output is in `audit/lean-axioms.log`.

## 4. Build the pinned LRAT producer

The same repository release includes the upstream CaDiCaL source at commit `c60730422e758ef1cebe7aeddf2dda31c996bf04` (version 3.0.1). Download it from the release page or with:

```sh
mkdir -p verification/tools
curl -fL https://github.com/BrianLi009/KS24/releases/download/v1.0.0/cadical-c607304.tar.gz -o verification/tools/cadical-c607304.tar.gz
python3 scripts/check_supporting_asset.py verification/tools/cadical-c607304.tar.gz
tar -xzf verification/tools/cadical-c607304.tar.gz -C verification/tools
cd verification/tools/cadical-c607304
./configure
make -j2
cd ../../..
```

The archive contains upstream source and licensing. `manifests/supporting-assets.json` pins its size, SHA-256 and source revision. The solver is an untrusted proof producer: the Lean wrapper requires exit 20 and accepted LRAT; UNKNOWN, SAT, missing proofs and invalid proofs are failures.

## 5. Plan or perform certificate rechecking

Print the complete plan (no solver execution):

```sh
python3 scripts/verify.py
```

Execute all 103 jobs:

```sh
python3 scripts/verify.py --execute --cadical verification/tools/cadical-c607304/build/cadical
```

The plan has three library checks, 25 streaming enumeration-check jobs, and 75 per-structure/repair/cube-partition jobs. Library checks verify integer polynomial certificates. Enumeration checks use stored levels and permutation witnesses; they do not call `genbg`. Per-structure checks rebuild CNFs from retained certificate witnesses and generate fresh LRAT proofs with CaDiCaL; they do not run the original graph-search program.

Useful restricted runs:

```sh
python3 scripts/verify.py --phase enum --orders 1-24
python3 scripts/verify.py --phase orders --orders 24
python3 scripts/verify.py --only order24-s8-00
```

Add `--execute` and `--cadical ...` to perform the selected checks. Each restricted invocation is explicitly reported as a **partial recheck**. A complete result requires every job in the full plan, including all 12 `s8` cube partitions. To repeat a job, choose a new `--out` directory: prior results are never silently reused or overwritten.

For each executed job, the runner records command arguments, executable hashes, relevant environment values, input/repository manifest hashes, actual exit code, stdout/stderr and an acceptance decision in `verification/recheck/<job-id>/`. It clears inherited `SKY_KPART` and `SKY_KPARTS` and sets them only for an explicitly selected cube job. This prevents unintended cube filtering. Do not modify inputs or executable files during a run.

The runner uses exact expected summaries. For the primary order-24 partitions with known gaps and the supplementary single-identity checks, the expected wrapper exit is 1, with **zero failed checks and the exact expected missing count**. Those cases are accepted only as contributions to the complete plan. All ordinary jobs must exit 0. Any unexpected status, count, missing part or failed subcheck stops verification.

The original `Main.lean` checker deletes each generated CNF and LRAT file after checking. A fresh run likewise retains verification records rather than all intermediate proof traces. Archiving all generated traces would require a deliberate checker/proof-storage change and is outside this release.

## Certificate formats

- `eN.levels`: `L k` followed by `k` triples; `eN.wits`: `W` rows with extension and permutation witnesses. `enumS` checks partitions using the row index separately within each level.
- `finalN.txt`: ordered structures with base count and triples. Its order determines the global per-structure partition index.
- `c*.cert`: `S` starts a structure block. `T`, `O`, `Q`, `R` provide clause witnesses; `A` gives a symmetry generator; `K` gives a cube. `E` closes a proposed certificate; `U` is unresolved. Acceptance requires checked mathematical content, not just `E`.
- `libstar.cert`: `H` starts an obstruction entry; `P` specifies a geometric construction, `C` a digit case, and `D/M/F/S/X` its derivation; `Z` ends the entry. The extension singleton certificates use index 0 against a one-graph library.

The authoritative readers are in [`lean/Main.lean`](../lean/Main.lean); soundness and streaming-composition theorems are mapped in [BLUEPRINT.md](BLUEPRINT.md).
