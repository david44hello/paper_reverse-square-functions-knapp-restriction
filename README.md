# Stein's (1979) Restriction Conjecture Proven in Its Last Open Case for Positively Curved Hypersurfaces

Lean 4 proofs of the main theorems of the paper with this title by Dave Goel (version 4, [doi:10.5281/zenodo.25444070](https://doi.org/10.5281/zenodo.25444070)), in part from three assumed results of other authors.

The paper has two parts. The first proves the bounds of the Fourier extension operator of a compact patch of a positively curved hypersurface in the full range of exponents, and shows that no other pair is possible if the patch has nonempty relative interior. On the scaling line it gives Lorentz bounds, also for the entire cone over the patch. The second bounds a sum of waves with frequencies in separate narrow caps by the square function of the waves, with an arbitrarily small power loss, up to the critical exponent $`2n/(n-1)`$. All statements are about the actual objects: smooth phases, hypersurfaces and cones, Schwartz functions, area measure and Lorentz norms.

## What is compared

`lean/RegistryChallenge.lean` has the definitions and nineteen theorems. It imports Mathlib only. The library in `lean/ReverseSquareKnapp/` proves the theorems, and `lean/RegistrySolution.lean` collects them.

1. **The full range of Fourier extension** (Theorem 1.1) for compact patches with definite curvature in $`\mathbb R^n`$, $`n \ge 2`$, and $`1 \le a, q \le \infty`$. `thm_full_range_bounded`: the operator is bounded from $`L^a`$ to $`L^q`$ if $`q > 2n/(n-1)`$ and $`q \ge \frac{n+1}{n-1} a'`$. For $`n \ge 3`$ it takes `ChenOpenRange` and `TaoVargasVegaBilinear` as hypotheses, for $`n = 2`$ neither. `thm_full_range_necessary`: for patches with nonempty relative interior no other pair is bounded. No hypothesis from the literature.
2. **Reverse square functions** (Theorem 1.2) for $`2 \le r \le 2n/(n-1)`$ with loss $`h^{-\gamma}`$, for every $`\gamma > 0`$ and for caps with separated centers: `thm_main_free` (free waves, controlled by the initial data), `thm_main_sector` (space-time sectors), `thm_main_cone` (general truncated cones), `thm_main_surface` (hypersurfaces). The directions lie in one compact patch $`K`$, and the constant depends on $`K`$. The four theorems take `PeriodicDirichlet` as a hypothesis. At the endpoint $`r = 2`$ the same four bounds hold without loss and without a hypothesis from the literature (printed in the last sentence of Theorem 1.2 for free waves, sectors and hypersurfaces, and in Corollary 8.2 for general cones): `thm_main_free_two`, `thm_main_sector_two`, `thm_main_cone_two`, `thm_main_surface_two`.
3. **The periodic estimate** (Theorem 3.1): `thm_periodic_estimate`, on cubic tori in every orientation. The directions lie in one compact patch $`K`$, and the constant depends on $`K`$. It takes `PeriodicDirichlet` as a hypothesis.
4. **Fourier extension on the finite scaling line** (Theorem 2.1) for compact patches with definite curvature and the entire cones over them: `thm_knapp_patch_strong`, `thm_knapp_cone_strong` ($`L^a \to L^q`$), `thm_knapp_patch_lorentz`, `thm_knapp_cone_lorentz` ($`L^{a,u} \to L^{q,w}`$ for $`1 \le u \le w \le \infty`$). For $`n \ge 3`$ they take `ChenOpenRange` and `TaoVargasVegaBilinear` as hypotheses. For $`n = 2`$ they need neither.
5. **For patches with nonempty relative interior the condition $`u \le w`$ is necessary** (Theorem 2.1), for $`u, w \ge 1`$ on the same scaling line, on the patch and on the entire cone: `thm_knapp_patch_necessary`, `thm_knapp_cone_necessary`. No hypothesis from the literature.
6. **Supporting statements:** `lem_uniform_diagonal` (Lemma 2.2, a uniform bound on $`L^s`$ for rescaled graphs in dimension $`d = n - 1`$, for every finite $`s > 2n/(n-1)`$, with `ChenOpenRange` for $`d \ge 2`$) and `patch_area_lt_top` (a compact patch has finite area).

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
