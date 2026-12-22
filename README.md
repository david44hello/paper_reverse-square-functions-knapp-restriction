# Critical Reverse Square Functions and Knapp-Boundary Fourier Restriction Proven for Positively Curved Hypersurfaces and Cones

Lean 4 proofs of the main theorems of the paper with this title by Dave Goel (version 3, [doi:10.5281/zenodo.25523307](https://doi.org/10.5281/zenodo.25523307)), in part from three assumed results of other authors.

The paper has two parts. The first bounds a sum of waves with frequencies in separate narrow caps by the square function of the waves, with an arbitrarily small power loss, up to the critical exponent $`2n/(n-1)`$. The second bounds the Fourier extension operator of a compact patch of a positively curved hypersurface, and of the entire cone over it, on the scaling line that a single small cap forces. All statements are about the actual objects: smooth phases, hypersurfaces and cones, Schwartz functions, area measure and Lorentz norms.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and seventeen theorems. It imports Mathlib only. The library in `lean/ReverseSquareKnapp/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

1. **Reverse square functions** (Theorem 1.1) for $`2 \le r \le 2n/(n-1)`$ with loss $`h^{-\gamma}`$, for every $`\gamma > 0`$ and for caps with separated centers: `thm_main_free` (free waves, controlled by the initial data), `thm_main_sector` (space-time sectors), `thm_main_cone` (general truncated cones), `thm_main_surface` (hypersurfaces). They take `PeriodicDirichlet` as a hypothesis. At the endpoint $`r = 2`$ the same four bounds hold without loss and without a hypothesis from the literature (printed in the last sentence of Theorem 1.1 for free waves, sectors and hypersurfaces, and in Corollary 7.2 for general cones): `thm_main_free_two`, `thm_main_sector_two`, `thm_main_cone_two`, `thm_main_surface_two`.
2. **The periodic estimate** (Theorem 2.1): `thm_periodic_estimate`, on cubic tori in every orientation. It takes `PeriodicDirichlet` as a hypothesis.
3. **Fourier extension on the finite scaling line** (Theorem 8.1) for compact patches with definite curvature and the entire cones over them: `thm_knapp_patch_strong`, `thm_knapp_cone_strong` ($`L^a \to L^q`$), `thm_knapp_patch_lorentz`, `thm_knapp_cone_lorentz` ($`L^{a,u} \to L^{q,w}`$ for $`1 \le u \le w \le \infty`$). For $`n \ge 3`$ they take `ChenOpenRange` and `TaoVargasVegaBilinear` as hypotheses. For $`n = 2`$ they need neither.
4. **For patches with nonempty relative interior the condition $`u \le w`$ is necessary** (Theorem 8.1), for $`u, w \ge 1`$ on the same scaling line, on the patch and on the entire cone: `thm_knapp_patch_necessary`, `thm_knapp_cone_necessary`. No hypothesis from the literature.
5. **Supporting statements:** `lem_uniform_diagonal` (Lemma 8.2, a uniform bound for rescaled graphs in dimension $`d = n - 1`$, with `ChenOpenRange` for $`d \ge 2`$) and `patch_area_lt_top` (a compact patch has finite area).

## The three results of other authors that are assumed

| Hypothesis | Source |
| --- | --- |
| `PeriodicDirichlet` | *Local smoothing for the Euclidean wave equation* (October 25, 2026), Theorem A.1: existence for the periodic Dirichlet problem of the quaternionic Moore determinant, with smooth parameters, on domains that are bounded modulo the real period lattice |
| `ChenOpenRange` | X. Chen, *Critical local smoothing for convex homogeneous phases* (November 4, 2026), Theorem 1.6: the open range of Fourier extension for compact patches with definite curvature |
| `TaoVargasVegaBilinear` | T. Tao, A. Vargas and L. Vega, J. Amer. Math. Soc. 11 (1998), Theorem 2.3: the bilinear extension estimate |

The first two sources are preprints, the third is published in a journal. The proof that the hypotheses of these results hold for the objects of the paper is part of the library.

The guide in the [`lean` folder](lean/README.md) explains the definitions, the structure of the proofs and where they take another route than the paper.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
