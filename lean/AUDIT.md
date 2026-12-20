# Kernel axiom audit

Lean reported dependencies for 31 distinct declarations in 31 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ReverseSquareKnapp.cor_lower` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.interfaces_nonvacuous` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_comparison_final` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_comparison_initial` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_comparison_middle` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_drift_inward` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_drift_outward` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_uniform_diagonal` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.prop_averaging_bilinear` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.prop_averaging_input` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.prop_current` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.prop_transfer_free` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.prop_transfer_sector` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.sec_sections_hypersurface` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section3_averaging_exponents_and_schur` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section3_quaternionic_lift_and_sign_check` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section4_drift_laplacian_cores` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section5_energy_scaling_and_final_exponent` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section7_legendre_and_plate_maximal_cores` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section8_dyadic_geometric_summation` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section8_knapp_and_tvv_algebra` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.section8_lorentz_index_necessity_core` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_cone_strong` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_lorentz_necessary` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_lorentz_sufficient` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_patch_strong` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_L2_lossless` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_cone_sector` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_free_wave` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_hypersurface` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_periodic` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
