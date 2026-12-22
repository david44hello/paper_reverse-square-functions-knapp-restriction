# Kernel axiom audit

Lean reported dependencies for 27 distinct declarations in 23 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ReverseSquareKnapp.Setup.exists_final` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.Setup.exists_initial` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.Setup.exists_middle` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.Setup.exists_relative_error` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.annulus_drift` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.colDiv_waveMat` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.divDiv_waveMat` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.exists_angular_input` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.exists_averaging` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_uniform_diagonal` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.patch_area_lt_top` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_cone_lorentz` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_cone_necessary` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_cone_strong` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_patch_lorentz` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_patch_necessary` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_patch_strong` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_cone` | 4, 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_cone_two` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_free` | 2, 23, 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_free_two` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_sector` | 3, 23, 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_sector_two` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_surface` | 5, 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_surface_two` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_periodic_estimate` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.waveMat_mulVec_passiveDiff` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
