# Lean 4 Formalization: Reverse Square Functions and Sharp Fourier Restriction

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_reverse-square-functions-knapp-restriction).

This Lean 4 formalization covers the main results, parts, and corollaries of the paper through 22 conditional deductions — Theorem 1.1(a)–(d), Theorem 2.1, Propositions 3.1 and 3.2, Lemmas 4.1, 6.1 (with parts (a) and (c) formalized in integrated form and part (b) as the initial supremum), and 8.2, Proposition 7.1, Section 7.1, Corollary 7.2, and Theorem 8.1(a)–(d) (including both directions of the sharp Lorentz index condition on the patch and on the entire weighted cone) — together with 8 unconditional Mathlib proofs of core algebraic, quaternionic, differential, energy-scaling, dyadic-summation, and asymptotic steps, and 1 abstract interface-consistency witness. Analytic PDE, quaternionic Dirichlet, and Fourier-analytic realizations from the paper and cited works enter explicitly as named interface hypotheses rather than being constructed in Lean; zero custom axioms are used.

For detailed proof scope, explicit inputs, and verification records, see [WHAT_TO_READ.md](WHAT_TO_READ.md).

## How to verify

Install `elan` and Lean 4.35.0, then from `lean/` run:

```bash
./scripts/check.sh
```

Expected final lines:

```text
Audited 31 distinct declarations across 31 mapped rows (0 unmapped).
PASS AUDIT.md matches the permitted axiom reports.
PASS Build, source scan and mapped declaration audit.
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
