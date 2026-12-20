# Critical Reverse Square Functions and Knapp-Boundary Fourier Restriction Proven for Positively Curved Hypersurfaces and Cones

**Author:** Dave Goel (ORCID: [0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (First version: December 20, 2026 UTC; mathematics unchanged since `v1`; Lean 4 formalization added)  
**Preprint:** [Zenodo (`v2`): 10.5281/zenodo.25448753](https://doi.org/10.5281/zenodo.25448753) · [Zenodo (`v1`): 10.5281/zenodo.25444071](https://doi.org/10.5281/zenodo.25444071) · [Latest version (Zenodo): 10.5281/zenodo.25444070](https://doi.org/10.5281/zenodo.25444070)  
**GitHub release tags:** [`v2`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v2) · [`v1`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v1) · **Lean 4 formalization:** [lean/](lean/) ([guide](lean/WHAT_TO_READ.md)) · **Cryptographic timestamp proofs:** [timestamps/](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps)

[Read the v2 paper](paper/reverse_square_functions_knapp_restriction_v2.pdf) · [v2 LaTeX source](paper/reverse_square_functions_knapp_restriction_v2.tex)

## Summary

We prove the critical reverse square function estimate, with arbitrarily small power loss, for every smooth truncated cone with definite transverse curvature and every compact smooth hypersurface with definite second fundamental form. The controlling norm for free waves can be taken on the angular square function of the initial data. In spatial dimension $`n \ge 2`$ the critical exponent is $`2n/(n-1)`$, and the estimates also hold between two and this exponent. We compare coherent and diagonal quaternionic determinant energies using an average over angular modulations to control the divergence errors for smooth phases. Separately, we prove the finite Knapp boundary of Fourier extension for positively curved patches and their entire homogeneous cones. For $`q > 2n/(n-1)`$ finite and $`q = (n+1)a'/(n-1)`$ we obtain the sharp Lorentz range from $`L^{a,u}`$ to $`L^{q,w}`$, namely $`u \le w`$. To the extent permitted by Mathlib, these results are verified in Lean.

## Contents

- `paper/reverse_square_functions_knapp_restriction_v2.pdf` — Version v2 preprint (18 pages, US Letter)
- `paper/reverse_square_functions_knapp_restriction_v2.tex` — Standalone LaTeX source for version v2
- `lean/` — Lean 4.35.0 formalization, claim map, audit scripts, and [verification guide](lean/WHAT_TO_READ.md)
- `comparator/` — Independent `lake comparator` challenge file and configuration
- `timestamps/` — Cryptographic timestamp proofs (RFC 3161 and OpenTimestamps)
- `LICENSE` — Apache License 2.0 (applies to `lean/` and `comparator/`)
- `NOTICE` — Rights notice

## Rights

- `paper/reverse_square_functions_knapp_restriction_v2.pdf` and `paper/reverse_square_functions_knapp_restriction_v2.tex`: All rights reserved.
- `lean/` and `comparator/`: Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see [LICENSE](LICENSE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 08:42:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980908** (`2026-12-20 10:03:51 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](timestamps/v2/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:59:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
