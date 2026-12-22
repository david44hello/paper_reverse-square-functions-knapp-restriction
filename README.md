# Critical Reverse Square Functions and Knapp-Boundary Fourier Restriction Proven for Positively Curved Hypersurfaces and Cones

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

- **Master record & proofs (MathPreprints):** https://mathpreprints.org/RDAQF.PZSTG
- **Current public version:** v3 (December 22, 2026; original v1: December 20, 2026)
- **Zenodo Concept DOI (all versions):** https://doi.org/10.5281/zenodo.25444070
- **Zenodo v3 DOI:** https://doi.org/10.5281/zenodo.25523307
- **Cryptographic timestamp proofs:** https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps

[Read the `v3` paper](paper/reverse_square_functions_knapp_restriction_v3.pdf) · [`v3` LaTeX source](paper/reverse_square_functions_knapp_restriction_v3.tex)

## Abstract

We prove the critical reverse square function estimate, with arbitrarily small power loss, for every smooth truncated cone with definite transverse curvature and every compact smooth hypersurface with definite second fundamental form. The controlling norm for free waves can be taken on the angular square function of the initial data. In spatial dimension $`n \ge 2`$ the critical exponent is $`2n/(n-1)`$, and the estimates also hold between two and this exponent. We compare coherent and diagonal quaternionic determinant energies using an average over angular modulations to control the divergence errors for smooth phases. Separately, we prove the finite Knapp boundary of Fourier extension for positively curved patches and their entire homogeneous cones. For $`q > 2n/(n-1)`$ finite and $`q = (n+1)a'/(n-1)`$ we obtain the sharp Lorentz range from $`L^{a,u}`$ to $`L^{q,w}`$, namely $`u \le w`$.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v3/lean (checked with `lake comparator` using `nanoda` 0.4.32). 7 of 17 checked statements (the four bounds at r = 2, the two statements that u ≤ w is necessary for patches with nonempty relative interior, and the finite area of a patch) are proved unconditionally, and 10 (covering Theorems 1.1, 2.1, and 8.1 and Lemma 8.2) are proved from three cited results of other authors passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): OpenAI, "Local smoothing for the Euclidean wave equation" (Theorem A.1, preprint) in Theorem 2.1 and in Theorem 1.1 for r > 2; X. Chen (Theorem 1.6, preprint) in Lemma 8.2 for n ≥ 3 (where Lean uses Chen's theorem directly rather than this paper's local-to-global argument) and in the bounds of Theorem 8.1 for n ≥ 3; and Tao, Vargas, and Vega (Theorem 2.3, J. Amer. Math. Soc. 11, 1998) in the bounds of Theorem 8.1 for n ≥ 3; for n = 2, Theorem 8.1 and Lemma 8.2 use no outside result. Propositions 3.1 and 3.2 and Lemma 6.1 are proved in another form, and the cone slicing step is replaced; see the guide in the Lean folder.

## Contents

- `paper/reverse_square_functions_knapp_restriction_v3.pdf` — Preprint PDF (`v3`, 18 pages; MD5 `9556b642c51ae8b248ac30654173548c`)
- `paper/reverse_square_functions_knapp_restriction_v3.tex` — Complete standalone LaTeX source (`v3`; TeX MD5 `384fef3c19bf42f6c6ff9a3ebf3128af`)
- `lean/` — Lean 4 formalization (`17` checked statements: `7` unconditional, `10` from three cited results passed as theorem inputs, `0` custom Lean axioms)
- `comparator/` — Sandboxed `lake comparator` challenge (`Challenge.lean`), configuration (`comparator.json`), and guide
- `CITATION.cff` — Citation metadata
- `SHA256SUMS` — SHA-256 checksums for the `v3` release files (excluding `timestamps/`)

## License

- Manuscript (`paper/`): All rights reserved.
- Lean 4 formalization companion, comparator configuration, and repository documentation (`lean/`, `comparator/`, and root documentation): Apache License, Version 2.0; see [`LICENSE`](LICENSE) and [`NOTICE`](NOTICE).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 08:42:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980908** (`2026-12-20 10:03:51 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v2/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:59:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v3/SHA256SUMS.txt) (249 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 11:10:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981167** (`2026-12-22 11:27:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
