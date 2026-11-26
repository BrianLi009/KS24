# Artifact provenance and scope

This proof-only publication was assembled on 2026-11-26 from the retained SkyLadder Lean development and certificate-verification records. The source baseline is SkyLadder commit `4da6ad4d0d61e1067e44f1cb6b49f748c5907550`. Project proof modules and `Main.lean` are copied without changing their mathematical or checking logic. Packaging adds documentation, manifests, an axiom-inspection entry point, a coverage auditor, verification scripts and tests.

The accepted variants are explicitly selected: `c20s.cert`, `c22s.cert`, and the part-specific `c23k.cert` / `c23s.cert`; order 24 uses the original `c24all.cert` plus supplementary inputs. The publication does not substitute unfinished alternatives. The original enumeration and checker outputs are retained as evidence. Some are summaries rather than per-case proof transcripts.

Large artifacts are compressed losslessly for release publication. `manifests/artifacts.json` records 98 decoded inputs and their SHA-256 hashes; `manifests/SHA256SUMS.assets` covers the distributed archives. The per-order final lists are redundant projections included to make identity accounting independently inspectable. These publication hashes establish the integrity of this release, not the identity of every file at the time each historical process ran.

The mathematical and checker source namespace remains `SkyLadder` to preserve the development unchanged. The repository contains proof artifacts and verification utilities. It does not contain prompts, conversation histories, agent orchestration, original graph-search binaries, or the research paper's agentic workflow.

The `third_party/lean4-lrat` review snapshot is copied from the Lean 4.28.0 toolchain sources. Its upstream license and file hashes are included. The build uses the pinned toolchain, and the Mathlib lock pins the full dependency graph. The CaDiCaL release archive is generated from upstream Git commit `c60730422e758ef1cebe7aeddf2dda31c996bf04`, with upstream licensing inside. No new license is imposed on third-party material.

The full original combinatorial search and the full expensive certificate verification were not repeated for this publication. The completed publication checks are enumerated in [`audit/VALIDATION.md`](../audit/VALIDATION.md).
