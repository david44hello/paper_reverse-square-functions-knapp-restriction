<!-- LIVE-LINKS-START -->
**Checked by three separate proof checkers: Lean 4, nanoda and con-ron. Statements compared with Comparator. Registered on Palomar: [PALOMAR-2026-12-24-000028](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000028&version=1).**

All main theorems of the paper are proved, given cited theorems from the literature (listed below; zero custom Lean axioms).

| Check | What it tells the reader | Result |
|---|---|---|
| Lean 4 | every step of the proofs is correct | passed |
| nanoda and con-ron | two other proof checkers, written independently, agree with Lean | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |
| Palomar | a public registry of Lean proofs, which ran these checks again | registered December 24, 2026 |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_reverse-square-functions-knapp-restriction/
<!-- LIVE-LINKS-END -->

# Stein's (1979) Restriction Conjecture Proven in Its Last Open Case for Positively Curved Hypersurfaces: Lean 4 proofs

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction).

This folder proves Theorems 1.1, 1.2, 2.1 and 3.1 and Lemma 2.2 of the paper in Lean 4, in part from three assumed results of other authors, for the objects of the paper itself: smooth homogeneous phases, smooth cones and hypersurfaces with definite curvature, Schwartz functions with Fourier support in caps and sectors, area measure, extension operators and Lorentz norms.

Three results of other authors, one from a journal and two from preprints, are not proved here. They are written as explicit hypotheses of the theorems that use them:

- `PeriodicDirichlet`, the periodic Dirichlet problem for the quaternionic Moore determinant (OpenAI, *Local smoothing for the Euclidean wave equation*, Theorem A.1, preprint), in Theorems 1.2 and 3.1;
- `ChenOpenRange`, the open range of Fourier extension (X. Chen, *Critical local smoothing for convex homogeneous phases*, Theorem 1.6, preprint), in Lemma 2.2 (only for `d ≥ 2`, that is `n ≥ 3`) and in the bounds of Theorems 1.1 and 2.1 (only for `n ≥ 3`);
- `TaoVargasVegaBilinear`, the bilinear extension estimate (T. Tao, A. Vargas and L. Vega, *A bilinear approach to the restriction and Kakeya conjectures*, Theorem 2.3), in the bounds of Theorems 1.1 and 2.1, only for `n ≥ 3`.

Everything else that these theorems need is proved in Lean, and no step of the paper is assumed. Where a proof takes another route than the paper, WHAT_TO_READ.md describes it. No outside result is used in the bounds without loss at `r = 2`, in the necessity statements of Theorems 1.1 and 2.1 for patches with nonempty relative interior, and for `n = 2` in Lemma 2.2 and the whole of Theorems 1.1 and 2.1.

[WHAT_TO_READ.md](WHAT_TO_READ.md) explains the statements, the three hypotheses and the places where a proof takes another route than the paper.

`RegistryChallenge.lean` is the one file with open proofs. It states the 19 compared theorems, with all definitions, for an independent check with `lake comparator`.

## How to verify

Install `elan`. It reads the Lean version from `lean-toolchain`. Then run in this folder:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 30 distinct declarations across 26 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Every statement uses only Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. To print them for the 19 statements, run `lake env lean PrintAxioms.lean`.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
