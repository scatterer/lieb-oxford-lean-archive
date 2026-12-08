# Lean 4 verification archive: The Lieb–Oxford Constant Lies Below the Ion-Sphere Value

This repository is the verification archive for the Letter *The Lieb–Oxford Constant Lies Below the Ion-Sphere Value* by Gunnar K. Pálsson (Uppsala University) and its Supplemental Material. It contains the 77-module Lean 4 development that proves both theorems of the Letter, the statements of the theorems written over unmodified Mathlib, the certification records, and the exact-arithmetic check of the numerical constants.

## The theorems

In atomic units let $I[\rho]=\int\rho^{4/3}\,\mathrm d^3r$, let $D[\rho]$ be the Hartree energy and let $V_{ee}$ be the expected Coulomb pair energy. For every $N\ge1$ and every state of $N$ electrons with density $\rho$,

$$D[\rho]\le V_{ee}+C\,I[\rho].$$

| Result | Constant $C$ | Lean statement file |
| --- | --- | --- |
| Theorem 1 | $C_0=\frac{9}{10}(4\pi/3)^{1/3}\simeq1.4508$ | `lean/src/Challenge_C0.lean` |
| Theorem 2 | $C_0-\delta_{\rm F}$, $\delta_{\rm F}=4835975862049408\times10^{-38}$ | `lean/src/Challenge_T2O.lean` |

The Letter states Theorem 2 with $\delta=3\times10^{-23}(4\pi/3)^{1/3}$; the formal decrement $\delta_{\rm F}$ is a rational number slightly smaller than $\delta$. Each statement file gives the theorem in four forms: real-valued integrals with finiteness hypotheses, $\rho\in L^{4/3}$ with an extended pair energy, normalized spinor wave functions of $N\ge1$ electrons with energies in $[0,\infty]$, and probability laws of $N\ge0$ positions with an integrable marginal density. Each file also contains a nonvacuity witness (an antisymmetric two-electron spin-½ state) and a converse (one electron with a uniform density in a ball). `Challenge_C0.lean` also states the weaker constant $4513/(5000c)$, which follows from Theorem 1.

The statement files import only Mathlib and present the targets with `sorry`. The proofs are exported by `lean/src/VerificationAudit_C0.lean` (9 theorems) and `lean/src/VerificationAudit_T2O.lean` (5 theorems); the 73 proof modules never import the statement files.

## Contents

| Path | Content |
| --- | --- |
| `lean/src/` | The 77 Lean modules: 2 statement files, 73 proof modules, 2 audit modules |
| `lean/MODULE_ORDER` | Compilation order of the 77 modules |
| `lean/SHA256SUMS` | SHA-256 hashes of the 77 sources |
| `lean/lean-toolchain` | `leanprover/lean4:v4.36.0` |
| `lean/scripts/replay_portable.sh` | Clean replay on any machine with Lean v4.36.0 and Mathlib v4.36.0 |
| `lean/scripts/replay_436.sh`, `certify_436.sh` | The original certification scripts; set `LEAN436_ROOT` to the directory that contains `mathlib/` |
| `lean/cert/` | Certification record: replay log, per-export axiom logs, checker summaries, statement-comparison logs and configurations, export hashes |
| `scripts/verify_constants.py` | Exact rational checks of the numerical constants used in Sections S1 and S2 of the Supplemental Material |

## Quick checks

```bash
(cd lean/src && shasum -a 256 -c ../SHA256SUMS)   # or sha256sum -c on Linux
python3 scripts/verify_constants.py
```

## Replay

Use Lean v4.36.0 (commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and Mathlib v4.36.0 (commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`). With Bash, Git and an Elan-installed Lean on `PATH`:

```bash
work=$(mktemp -d)
git clone --depth 1 --branch v4.36.0 https://github.com/leanprover-community/mathlib4.git "$work/mathlib4"
(cd "$work/mathlib4" && lake exe cache get)
bash lean/scripts/replay_portable.sh lean "$work/mathlib4"
```

The script checks the toolchain and Mathlib commits, the 77 source hashes and the module order, compiles every module in order, checks that the only warnings are the 14 `sorry` placeholders of the statement files, and runs `leanchecker -v` on the 75 proof and audit modules. A serial replay takes 17–30 minutes once the Mathlib cache is in place (17 min 15 s in the v1.1 certification, 29 min 44 s in v1.0).

## Certification record

Release v1.1 was certified on 7 December 2026 (release v1.0 on 30 November 2026) with four proof checkers: Lean's kernel (`leanchecker --fresh`), `nanoda` 0.4.32, `lean4lean` and `con-leche --verified`. All 14 exported theorems depend only on the axioms `propext`, `Quot.sound` and `Classical.choice`. The exported theorems were matched to the statement files with two comparison tools, `con-leche --compare` (9/9 and 5/5) and `lake comparator --paranoid`. Details, timings and export hashes are in `lean/cert/README.md`. The NDJSON exports themselves are not included; their hashes are recorded.

The checkers test the implementation of type checking on one formal development; they are not independent mathematical derivations. The correspondence between the written proofs and the Lean declarations, and the differences between written and formal statements, are given in Section S3 and Table S2 of the Supplemental Material.

## Releases

- **v1.1** (7 December 2026): comment-only revision of v1.0. Internal working labels were removed from comments, comments that referred to earlier lemma numbers now give the numbers of the Supplemental Material, and one attribution in a comment was corrected. No declaration, statement or proof changed: with comments removed, every source file is identical to v1.0, and the NDJSON exports of both audit modules and of both statement files have the same SHA-256 hashes as in v1.0. The full replay and certification were repeated (`lean/cert/`).
- **v1.0** (7 December 2026): first release; certification of 30 November 2026.

## Licence

The Lean sources and scripts are released under the Apache License 2.0 (`LICENSE`), the licence of Mathlib.

## Citation

G. K. Pálsson, *The Lieb–Oxford Constant Lies Below the Ion-Sphere Value* (2026), submitted to Physical Review Letters. [arXiv identifier and DOI to be added.]
