# Stein's (1979) Restriction Conjecture Proven in Its Last Open Case for Positively Curved Hypersurfaces

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-24)  
**Permanent record:** https://mathpreprints.org/RDAQF.PZSTG  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25586143  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25444070  
**Hexagon Math:** https://hexagonmath.org/2612.05947

## Abstract

Stein's restriction conjecture predicts how strongly waves spread out when their frequencies lie on a curved surface. For compact hypersurfaces in R^n whose principal curvatures are all nonzero and of one sign, Chen proved every case except the borderline one, the scaling line, where caps of all sizes matter equally. There the bound was known for plane curves, spheres, ellipsoids and paraboloids, and otherwise only away from the critical exponent 2n/(n-1). We prove it on the whole line in every dimension and so complete the conjecture for these hypersurfaces. The same bound holds on the entire cone over the hypersurface. We also prove the critical reverse square function estimate, which bounds a sum of waves by a quantity that ignores all interference. Up to an arbitrarily small power loss, we prove it for the same hypersurfaces and for all smooth cones with this curvature condition transverse to the rays; this was known in low dimensions and for quadrics.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/v4/lean (checked with lake comparator using nanoda 0.4.32; Palomar entry: https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000028&version=1). 8 of 19 checked statements (the bounds of Theorem 1.2 at r = 2 in four forms, the statements that u ≤ w is necessary for patches with nonempty relative interior, the finite area of a patch, and the necessity half of Theorem 1.1) are proved unconditionally, and 11 (covering Theorems 1.1, 1.2, 2.1 and 3.1 and Lemma 2.2) are proved from three cited results of other authors passed as theorem inputs (not formalized in Lean, and not custom Lean axioms): OpenAI, "Local smoothing for the Euclidean wave equation" (Theorem A.1, preprint) in Theorem 3.1 and in Theorem 1.2 for r > 2; X. Chen (Theorem 1.6, preprint) in Lemma 2.2 and in the bounds of Theorems 1.1 and 2.1 for n ≥ 3; and Tao, Vargas, and Vega (Theorem 2.3, J. Amer. Math. Soc. 11, 1998) in the bounds of Theorems 1.1 and 2.1 for n ≥ 3; for n = 2, Theorems 1.1 and 2.1 and Lemma 2.2 use no outside result. Propositions 4.1 and 4.2 and Lemma 7.1 are proved in another form (for n ≥ 3, the input bound in Proposition 4.2(1) is weaker by a factor h^(-2ρ)), and the cone slicing step is replaced. The maximal estimate (G.1), which the paper derives from a cited theorem, is proved in Lean directly. See the guide in the Lean folder.

## Contents

- `paper/reverse_square_functions_knapp_restriction_v4.pdf`: the paper (v4, 29 pages).
- `paper/reverse_square_functions_knapp_restriction_v4.tex`: its LaTeX source.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v1/TIMESTAMP_PROOF.md) | RFC 3161 (DigiCert): `2026-12-20 08:42:39 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980908** (`2026-12-20 10:03:51 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v2/SHA256SUMS.txt) (29 files: PDF, source archive, lean/, comparator/) | RFC 3161 (DigiCert): `2026-12-20 11:59:46 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #980924** (`2026-12-20 12:34:03 UTC`)
- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v3/SHA256SUMS.txt) (249 files: PDF, TeX source, source archive, supplemental files) | RFC 3161 (DigiCert): `2026-12-22 11:10:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981167** (`2026-12-22 11:27:08 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction/tree/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-24 02:28:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981385** (`2026-12-24 03:40:08 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
