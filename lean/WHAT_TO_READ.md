# What to read

## The short way

1. `ReverseSquareKnapp/Paper/Statements.lean` holds the 19 statements.
2. The file `ReverseSquareKnapp/Defs/All.lean` holds every definition that the statements use, and the three results of other authors that appear as hypotheses.
3. `CLAIM_MAP.tsv` gives for each result of the paper the Lean name, the class (`PROVED`, `PROVED GIVEN` a named hypothesis, or `PROVED IN ANOTHER FORM`) and a note on its form.

The other folders hold proofs: `Knapp/` for Lemma 2.2, Theorem 2.1 and Theorem 1.1 (`Knapp/FullRange.lean`), `Energy/` for Theorem 3.1, and `Square/` for Theorem 1.2 from Theorem 3.1. `Proofs/` only collects imports.

## What is proved

| Paper | Lean | Outside results used |
| --- | --- | --- |
| Theorem 1.1, the bounds | `thm_full_range_bounded` | `ChenOpenRange` and `TaoVargasVegaBilinear` for `n ≥ 3`, none for `n = 2` |
| Theorem 1.1, no other pair, for patches with nonempty relative interior | `thm_full_range_necessary` | none |
| Theorem 3.1 | `thm_periodic_estimate` | `PeriodicDirichlet` |
| Theorem 1.2, free waves | `thm_main_free` | `PeriodicDirichlet` |
| Theorem 1.2, space-time sectors | `thm_main_sector` | `PeriodicDirichlet` |
| Theorem 1.2, general truncated cones | `thm_main_cone` | `PeriodicDirichlet` |
| Theorem 1.2, hypersurfaces | `thm_main_surface` | `PeriodicDirichlet` |
| Theorem 1.2, endpoint `r = 2` without loss, all four forms | `thm_main_free_two`, `thm_main_sector_two`, `thm_main_cone_two`, `thm_main_surface_two` | none |
| Lemma 2.2 | `lem_uniform_diagonal` | `ChenOpenRange` for `d ≥ 2`, none for `d = 1` |
| Theorem 2.1, strong bounds on the patch and the entire cone | `thm_knapp_patch_strong`, `thm_knapp_cone_strong` | `ChenOpenRange` and `TaoVargasVegaBilinear` for `n ≥ 3`, none for `n = 2` |
| Theorem 2.1, Lorentz bounds on the patch and the entire cone | `thm_knapp_patch_lorentz`, `thm_knapp_cone_lorentz` | the same |
| Theorem 2.1, necessity of `u ≤ w` for `u, w ≥ 1` and patches with nonempty relative interior | `thm_knapp_patch_necessary`, `thm_knapp_cone_necessary` | none |
| Finite area of a patch | `patch_area_lt_top` | none |

Proposition 8.1 is the case `r = 2n/(n-1)` of the first two forms of Theorem 1.2. Corollary 8.2 is contained in the statements of Theorem 1.2, which cover all `2 ≤ r ≤ 2n/(n-1)`.

## How the proofs fit together

- **Theorem 3.1 (`Energy/`).** A wave gives a positive matrix field, the current, and an energy, which is defined through the solution of a Dirichlet problem (`Energy/PotentialExists.lean`, `Energy/Potential.lean`). There are two energies: the coherent one belongs to the whole sum of waves, the diagonal one to the separate caps. Both satisfy a weak drift inequality (`Energy/EnergyDrift.lean`), and Lemma 5.1 then moves bounds between small heights and a band at a height of about one (`Energy/Drift.lean`). The proof is one chain (`Energy/Chain.lean`). The wave is bounded by the coherent energy at small heights (`Energy/Final.lean`). In the band the coherent energy is bounded by the diagonal one (`Energy/Middle.lean`). Near the initial time the diagonal energy is bounded by the square function of the initial data (`Energy/Initial.lean`).
- **Theorem 1.2 (`Square/`).** Theorem 3.1 gives the critical estimate for free waves in `ℝⁿ` (`Square/FreeFromPeriodic.lean`). Interpolation with the exponent two gives the exponents in between, with the maximal estimate for plates (`Square/Intermediate.lean`, `Square/Plates.lean`). A reproducing kernel leads from free waves to space-time sectors (`Square/SectorFromFree.lean`), charts lead from there to general cones (`Square/ConeFromSector.lean`), and a hypersurface is treated as a section of a cone (`Square/SurfaceFromSector.lean`). The bounds without loss at `r = 2` have their own proof (`Square/ExponentTwo.lean`).
- **Lemma 2.2 and Theorem 2.1 (`Knapp/`).** The gluing argument makes Chen's bound uniform for rescaled graphs (`Knapp/Gluing.lean`). Together with the bilinear estimate of Tao, Vargas and Vega this gives a gain for separated cubes (`Knapp/Bilinear.lean`), which can be summed over all scales (`Knapp/Whitney.lean`). The bounds then pass from graphs to the patch (`Knapp/Localize.lean`, `Knapp/PatchUpper.lean`) and to the entire cone (`Knapp/ConeUpper.lean`, `Knapp/ConeLimit.lean`). Caps of many sizes show that `u ≤ w` is necessary (`Knapp/Necessary.lean`, `Knapp/NecessaryCone.lean`). For plane curves the bound is proved directly (`Knapp/Curve.lean`).
- **Theorem 1.1 (`Knapp/FullRange.lean`).** The bounds follow from Theorem 2.1 by Hölder's inequality, because a patch has finite area, and for `q = ∞` from the trivial bound. One small cap and one fixed bump show that no other pair is bounded.

## The three hypotheses

They are definitions of type `Prop`, not axioms. One of the three results is published in a journal, two are in preprints. A reader who accepts the cited theorems that a statement takes can supply them, and Lean then gives the result of the paper.

| Hypothesis | Content | Place in the paper | Source | Does the paper argue it? |
| --- | --- | --- | --- | --- |
| `PeriodicDirichlet` (`Defs/All.lean`) | Take a smooth family of domains, with parameters in an open set, that are invariant under real translations and bounded in the auxiliary coordinates, so bounded modulo the period lattice, and that are smoothly identified with one fixed connected domain. Let the data be smooth and periodic in the real variables, and let the defining function be smooth and invariant under real translations, with positive definite quaternionic Hessian and with nonzero gradient on the boundary. Then, for quaternionic matrices of size at least 1, the equation `det H(B₀ + u) = g` with `g > det H(B₀)` and `H(B₀) ≥ 0` has a solution `u ≤ 0` that is periodic in the real variables and vanishes on the boundary, has `H(B₀ + u) > 0`, and is smooth in all variables and in the parameters up to the boundary | Section 6.3 | OpenAI, *Local smoothing for the Euclidean wave equation*, Theorem A.1, manuscript of October 25, 2026 (a preprint) | No. The paper cites it. That its hypotheses hold for the paper's domains and data is proved here (`Energy/PotentialExists.lean`) |
| `ChenOpenRange n`, used for `n ≥ 3` (`Defs/All.lean`) | For compact patches of smooth hypersurfaces in `ℝⁿ` with definite second fundamental form, the extension operator is bounded from `L^a` to `L^b` if `a` and `b` are finite, `a > 1`, `b > 2n/(n-1)` and `b > (n+1)/(n-1) a'` | Section 2.1, proof of Lemma 2.2 | X. Chen, *Critical local smoothing for convex homogeneous phases, with applications to Fourier restriction and Bochner–Riesz means*, Theorem 1.6, November 4, 2026, Zenodo 23965051 (a preprint) | No. The paper cites Theorem 1.6 for one surface at a time, and so does Lean. That the bound is uniform for the rescaled graphs is the paper's own step (Lemma 2.2), and it is proved here |
| `TaoVargasVegaBilinear (n-1)`, used for `n ≥ 3` (`Defs/All.lean`) | The bilinear estimate `L^p × L^p → L²`, `p = 4n/(3n-2)`, for bounded measurable functions on separated cubes in `[-1,1]^(n-1)`, uniformly over a class of elliptic phases | Section 2.2 | T. Tao, A. Vargas and L. Vega, *A bilinear approach to the restriction and Kakeya conjectures*, Theorem 2.3, J. Amer. Math. Soc. 11 (1998), arXiv:math/9807163 | No. The paper cites it. That the rescaled phases belong to the class, with uniform constants, is proved here |

One point about `PeriodicDirichlet`: the source says that the solution is smooth up to the boundary. The Lean statement says that it is smooth on an open neighborhood of the closed domains. The two agree by the standard extension theorems of Whitney and Seeley for functions on domains with smooth boundary.

The following results are cited in the paper and are proved here, so they are not hypotheses: Proposition 2.2, (3.3) and (3.4), Lemmas 3.1 to 3.3, Lemma 4.3 and Proposition 4.2 of the paper on wave local smoothing, in the forms that are needed; the comparison principle for the Moore determinant; the balance law of Chen's Proposition 2.4, as an inequality; and the maximal estimate (G.1) for plates in finitely many directions, which the paper derives from Theorem C of F. Di Plinio and I. Parissis, *Maximal subspace averages* (`plate_maximal` in `Square/Plates.lean`). Nicola's step with mixed Lorentz norms on the cone is replaced by the inequality of Hausdorff and Young on dyadic shells and real interpolation.

## How the statements express the paper

- **Fourier transform.** The paper uses the kernel `e^{-i x·ξ}`. Mathlib's transform has `e^{-2πi x·ξ}`. `FourierSupportedIn`, `freeWave` and `torusFrequencies` contain the factor `2π`.
- **Caps.** `spatialCap K h c₁ C₁ ϱ θ` is the set of `ξ` with `c₁ ≤ h|ξ| ≤ C₁` whose direction lies in the compact patch `K` and within `ϱ` of `θ`. The centers are `c√h`-separated points of `K`. The constants are arbitrary, with `c > 0` and `c₁ > 0`, and the prefactor `A` is chosen before `h`, the family and the functions.
- **Families.** A family is indexed by `Fin m` for an arbitrary `m`. A separated family on a compact patch is always finite.
- **Hypersurfaces.** A smooth hypersurface is locally the zero set of a smooth function with nonzero derivative. The second fundamental form is definite if the second derivative of a suitable defining function is positive on nonzero tangent vectors. A patch is any compact subset of the hypersurface on which it is definite.
- **Area.** `areaMeasure S` is the `(n-1)`-dimensional Hausdorff measure restricted to `S`, normalized to agree with Lebesgue measure on flat pieces.
- **The entire cone.** The measure is `r^{n-2} dr dσ` on `(0, ∞) × S`. A function in `L^a` or `L^{a,u}` need not be integrable for this measure. So its extension `G` is defined as the limit in measure of the extension integrals of the truncations to `1/(R+1) < r < R+1`. The theorems contain the existence of this limit. For integrable functions it is the extension integral almost everywhere.
- **Lorentz norms.** `eLorentzNorm f p u μ` is the usual quasi-norm by the distribution function, for `0 < p < ∞` and `0 < u ≤ ∞`.
- **Values that Lean fills in.** The integral `∫` of a function that is not integrable is `0` in Lean. In Theorem 1.1 and in the strong bounds on the patch the data lie in `L^a` with `a ≥ 1` for a finite measure (`patch_area_lt_top`), so the integrals converge. In the Lorentz bound on the patch the integrability is part of the conclusion. On the cone the integrability on each radial shell is part of `IsConeExtension`, and so of the conclusion. The extension operators of Lemma 2.2 act on `L^s` functions on a ball, which are integrable. In this version of Mathlib the `L^p` norm of a function that is not almost everywhere strongly measurable is `∞`, so each `L^p` bound includes this measurability of the output.
- **Theorem 1.1.** The exponents `a` and `q` are elements of `[0, ∞]`, with `1 ≤ a` and `1 ≤ q`, so `∞` is included. `IsRestrictionPair n a q` states the two conditions, with `a' = (1 - 1/a)⁻¹`, which is `∞` for `a = 1`. Bounded means that one constant works for all functions in `L^a(S)`. In the second part the bound is assumed for bounded measurable functions only. This makes the statement stronger.
- **Theorem 3.1.** The families are trigonometric polynomials with finitely many frequencies of the torus. The statement is stronger than the printed one in one respect: the prefactor does not depend on the orientation of the period lattice.
- **Necessity in Theorem 2.1.** The patch has nonempty relative interior, as in the paper. The Lorentz bound is assumed only for bounded measurable functions, and for the cone only for those supported in `1 < r < 2`. This makes the statements stronger.

## Where a proof takes another route

In these places other steps replace those of the paper, and the replaced steps are not formalized. The theorems are the same.

- **Proposition 4.1.** The paper freezes a frame at the point of evaluation. The Lean proof uses one exact formula for the divergence and the double divergence of the tangent current (`Energy/Defect.lean`, `Energy/DefectTwo.lean`). Its coefficients vanish to third order at `v = v'`, `W = ∇f(v)`, and they vanish identically for a quadratic phase.
- **The energy identity (6.4).** The Lean proof keeps the inequality that is used afterwards. The functions are truncated near the wall, the integrations by parts are done without boundary terms, and then the truncation is removed. The flux through the wall is bounded by the volumes of thin layers at the wall, so no surface measure is needed (`Energy/Parts.lean`, `Energy/Balance.lean`). The energy is shown to be a smooth function of the time variables in fixed coordinates of the fibers (`Energy/SmoothEnergy.lean`).
- **The comparison (7.1).** The diagonal current is multiplied by the constant `C h^{-dη}` from the start. The comparison principle then gives (7.1) with the constant 3 (`Energy/Middle.lean`).
- **Theorem 1.1, the condition `q > 2n/(n-1)`.** The paper finds the decay of the extension of a smooth bump by stationary phase. The Lean proof looks at one height `t` at a time, where the extension is a Fourier transform in the other variables. The theorem of Plancherel gives its `L²` norm, and applied to one derivative it shows that at least half of the square of this norm comes from the ball of radius `K t`. Hölder's inequality then bounds the integral of the power `2n/(n-1)` at height `t` from below by a multiple of `1/t`, and the integral of `1/t` diverges (`Knapp/FullRange/Slices.lean`). The curvature is not used here.
- **Lemma 2.2 for plane curves.** The gluing argument is the one of the paper (`Knapp/Gluing.lean`). For plane curves (`d = 1`) the paper cites Chen's theorem also here. In Lean `ChenOpenRange 2` is proved (`Knapp/Curve.lean`, `Knapp/Assembly.lean`).
- **The entire cone.** The paper uses Lorentz norms in mixed variables. The Lean proof cuts the cone into dyadic shells and applies the inequality of Hausdorff and Young on each of them (`Knapp/ConeUpper.lean`).

## Checks

- `scripts/check.sh` compares the hashes of the statement files, scans the sources for open proofs, added axioms and unsafe constructs, builds everything, and compares Lean's axiom report for the 30 declarations of `CLAIM_MAP.tsv` with `AUDIT.md`.
- `lake comparator` takes the 19 statements from a file with open proofs and checks with Lean's kernel and with independent checkers that the library proves exactly these statements from the three standard axioms.
- `lake env lean PrintAxioms.lean` prints the 19 statements and their axioms.

None of these checks can tell whether a statement says what the paper says. For that, compare `Paper/Statements.lean` and `Defs/All.lean` with the paper.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
