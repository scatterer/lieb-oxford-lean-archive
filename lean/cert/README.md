# Certification record of release v1.1 (77 modules)

**Date:** 7 December 2026 (release v1.1; workspace `final_submission_v4`). Release v1.0 was certified on 30 November 2026 (workspace `final_submission_v3`); its timings are kept in the table below for comparison.
**Host:** a Linux build host (nice 19)
**Toolchain:** Lean `v4.36.0` (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`, Release) + stock Mathlib `v4.36.0`
**Tree size:** **77 modules**, **37,132 lines** (`Challenge_C0.lean`, `Challenge_T2O.lean`, 73 proof modules, `VerificationAudit_C0.lean`, `VerificationAudit_T2O.lean`)

*Edited 7 Dec 2026 for publication: in this record, the logs and the two original scripts, the host name and the home-directory path of the build are replaced by "the build host" and `$ROOT` (the directory that contains `mathlib/`). No other change was made.*

## Frozen Challenge Integrity

`Challenge_C0.lean` and `Challenge_T2O.lean` are byte-identical to the frozen public specifications over stock Mathlib:
- `Challenge_C0.lean`: `a76df950cb5a5a03c27e4524c94569859322cffc9f8b5efce318ea2e4d4d1e62` (v1.1; header comment edited. v1.0: `45ba4df07a72783424dd5753ec97829f3bd5adec6cf0283c59d9d3f1dec208b1`)
- `Challenge_T2O.lean`: `ddf428c5fff6fa2a93a6377df1b78237c57a2940a6a5141086a7f939929a3f60`

Every module hash is recorded in `../SHA256SUMS` (verified via `(cd src && sha256sum -c ../SHA256SUMS)`).

## Release v1.1 (7 December 2026)

Comment-only revision of v1.0 (18 files). With comments removed, every source is identical to v1.0. All stages were rerun on the build host at nice 19:

| Stage | Result | Wall time (v1.1) |
|---|---|---|
| Fresh serial replay, 77 modules, `leanchecker -v` on 75 | PASS (`rc=0`) | 17 min 15 s |
| `leanchecker --fresh`, `VerificationAudit_T2O` / `_C0` | PASS / PASS | 646.82 s / 645.53 s |
| `nanoda` 0.4.32 | PASS / PASS | 12.95 s / 12.67 s |
| `lean4lean` (`arena-v4.36.0`) | PASS / PASS | 139.84 s / 136.55 s |
| `con-leche --verified` (commit `cfa7cd1`) | PASS / PASS | 6.41 s / 6.40 s |
| `con-leche --verified --compare` | 5/5 and 9/9 justified | 8.76 s / 8.66 s |
| `lake comparator --paranoid` | PASS / PASS | 542 s / 529 s |

The SHA-256 hashes of all six NDJSON exports listed below are identical in v1.0 and v1.1. The logs in this folder are those of the v1.1 run.

## Certification summary of release v1.0 (30 November 2026)

| Stage | Target | Result | Wall Time | Peak RSS / Notes |
|---|---|---|---|---|
| Fresh serial replay (`replay_436.sh`) | All 77 modules | **PASS (`rc=0`)** | 29m 44s | Stock Mathlib only on `LEAN_PATH`; 0 non-`sorry` warnings; `leanchecker -v` passed on all 75 proof modules |
| `lean4export` (`certify_436.sh`) | `VerificationAudit_T2O` (5 thms) | **PASS (`rc=0`)** | 55.88 s | 3.64 GiB; 54,458 decls; 3 axioms (`propext`, `Quot.sound`, `Classical.choice`) |
| `leanchecker --fresh` | `VerificationAudit_T2O` | **PASS (`rc=0`)** | 1060.09 s | 3.94 GiB |
| `nanoda` 0.4.32 | `VerificationAudit_T2O` | **PASS (`rc=0`)** | 20.24 s | 0.84 GiB; 56,536 decls, 0 typechecker errors |
| `lean4lean` (`arena-v4.36.0`) | `VerificationAudit_T2O` | **PASS (`rc=0`)** | 251.40 s | 0.81 GiB; 54,455 decls |
| `con-leche --verified` | `VerificationAudit_T2O` | **PASS (`rc=0`)** | 11.40 s | 0.77 GiB; 54,458 decls |
| `con-leche --verified --compare` | `Challenge_T2O` vs `VerificationAudit_T2O` | **PASS (`rc=0`)** | 14.25 s | 1.16 GiB; **5/5** statements justified |
| `lean4export` (`certify_436.sh`) | `VerificationAudit_C0` (9 thms) | **PASS (`rc=0`)** | 45.58 s | 3.62 GiB; 54,110 decls; 3 axioms (`propext`, `Quot.sound`, `Classical.choice`) |
| `leanchecker --fresh` | `VerificationAudit_C0` | **PASS (`rc=0`)** | 1101.06 s | 3.92 GiB |
| `nanoda` 0.4.32 | `VerificationAudit_C0` | **PASS (`rc=0`)** | 19.22 s | 0.81 GiB; 56,186 decls, 0 typechecker errors |
| `lean4lean` (`arena-v4.36.0`) | `VerificationAudit_C0` | **PASS (`rc=0`)** | 202.31 s | 0.80 GiB; 54,107 decls |
| `con-leche --verified` | `VerificationAudit_C0` | **PASS (`rc=0`)** | 10.00 s | 0.76 GiB; 54,110 decls |
| `con-leche --verified --compare` | `Challenge_C0` vs `VerificationAudit_C0` | **PASS (`rc=0`)** | 13.32 s | 1.17 GiB; **9/9** statements justified |
| `lake comparator --paranoid` | `Challenge_T2O` vs `VerificationAudit_T2O` | **PASS (`rc=0`)** | 795 s | `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default kernel` all accept (`Your solution is okay!`) |
| `lake comparator --paranoid` | `Challenge_C0` vs `VerificationAudit_C0` | **PASS (`rc=0`)** | 775 s | `lean4lean`, `nanoda`, `con-leche`, `con-ron`, `Lean default kernel` all accept (`Your solution is okay!`) |

## NDJSON Export SHA-256 Digests

- `cert_t2o/solution.ndjson` (`lean4export`): `631e3611edec8884c2478e233e901004944951487c9ebc91baa62fee5f68061d`
- `cert_c0/solution.ndjson` (`lean4export`): `5f95aa37cf8a1a88bcc8b778ce7bbb40172325a1f4d740270c0f8ed041728d57`
- `comparator_t2o/challenge.ndjson`: `32f53de754e68b61b827a6aee15a0112165505b81df756740d2c7560b02e967c`
- `comparator_t2o/solution.ndjson`: `2ff076b7d6ce2ee8fb97d20d3bae26091286231a828f1613b91fadbbbe7b82aa`
- `comparator_c0/challenge.ndjson`: `57d70a4bf159af9127134629a5608c5e2ff7669895f06dfda1b3614017a14a3d`
- `comparator_c0/solution.ndjson`: `89814a7dae6b799226e34691e413f580b4489823e1a4b80b17e2414c3ff3fe71`

## Axiom Check

All 9 Theorem 1 exports (`VerificationAudit_C0.log`) and all 5 Theorem 2 exports (`VerificationAudit_T2O.log`) depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `axiom`, or `native_decide` in any proof module.
