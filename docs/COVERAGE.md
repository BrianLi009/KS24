# Exact coverage accounting

The machine-readable report is [`audit/coverage.json`](../audit/coverage.json). Reproduce it with `python3 scripts/audit_coverage.py` after extracting the release inputs. The script hashes every decoded input before reconciling the retained records. It never starts the graph search, SAT, or LRAT checking.

For each order, the audit reads the final list as distinct full structure keys, reconstructs the same ordered list from the enumeration levels by the all-vertices-covered predicate, and matches the recorded enumeration result. It then follows the certificate reader's `S`/`E` identity selection and checks that the corresponding logs report zero failed checks and exactly the required accepted identities. An `E` token alone is never treated as a mathematical proof: the associated checker acceptance log is required.

| Orders | Final structures | Accepted certificate variants |
|---|---:|---|
| 1–19 | 3,152 | `c1.cert` through `c19.cert` |
| 20 | 5,423 | `c20s.cert` |
| 21 | 19,620 | `c21.cert` |
| 22 | 76,192 | `c22s.cert` |
| 23 | 347,189 | `c23k.cert` for part 0/3; `c23s.cert` for parts 1/3 and 2/3 |
| 24 | 1,748,733 | `c24all.cert` plus the supplements below |
| Total | 2,200,309 | All orders 1–24 |

Order 24 has 2,200,310 enumeration rows across 19 levels. Enumeration partitions use the row index **within each level** modulo 2: 1,100,160 and 1,100,150 checks. Per-structure partitions use the **global final-list index** modulo 35. Confusing these two indexing conventions invalidates accounting.

The 35 primary order-24 logs account for 1,748,729 identities. Their exact complement is:

| Final-list index (zero based) | Primary part | Supplement | Required recorded checks |
|---:|---:|---|---|
| 0 | 0/35 | `s8.cert` | all cube parts 0–11/12; coverage proof in cube part 0 |
| 1 | 1/35 | `q1.cert` | `ordS1_q1.out` |
| 818,341 | 6/35 | first block of `l34.cert` | `ordS6_fix.out` |
| 1,724,404 | 24/35 | second block of `l34.cert` | `ordS24_fix.out` |

The primary certificate is retained byte-for-byte, including its malformed/glued header and unresolved records. The supplements supply the missing identities. No cleanup or silently repaired primary file is substituted for the file associated with the old logs.

`s8.cert` contains 38,380 cubes: parts 0–3 check 3,199 each; parts 4–11 check 3,198 each. All 12 accepted subchecks, including the coverage proof in part 0, are necessary. The retained hard-case directory has 67 blocks: 63 `q` blocks, one `s10a`, one `s8`, and two `l34` blocks. There are 65 split structures with 45,870 cubes total. The 63 non-supplementary blocks exactly match their embedded primary-certificate bytes.

Supplementary checks cover one required identity in a larger primary partition. Accordingly, their wrapper summaries have `checked=1`, `failed=0`, `missing=structures−1`, `ok=false`, generally exit 1. The audit requires their exact intended identities, an exact complementary union, and no failed checks. The `q1` historical log has no saved exit line. Fresh rechecking requires the expected actual exit code as well as the complete summary; it does not ignore failures in general.

The base library has 1,105 distinct indices with complete certificate blocks and 1,105 accepted entry logs. The extended library is byte-for-byte that prefix plus two graphs, with singleton certificates and logs identifying the graphs. In the singleton files the graph is renumbered to library entry 0. The published `libstar.cert` retains the original base-library indices.

This audit establishes consistency and completeness of the retained accounting. It does not independently recover deleted LRAT proofs or prove the historical logs' execution provenance.
