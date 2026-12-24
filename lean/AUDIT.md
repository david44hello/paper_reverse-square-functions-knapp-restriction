# Kernel axiom audit

Lean reported dependencies for 30 distinct declarations in 26 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `ReverseSquareKnapp.Setup.exists_final` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.Setup.exists_initial` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.Setup.exists_middle` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.Setup.exists_relative_error` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.annulus_drift` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.colDiv_waveMat` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.divDiv_waveMat` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.exists_angular_input` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.exists_averaging` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.lem_uniform_diagonal` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.patch_area_lt_top` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.plate_maximal` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_full_range_bounded` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_full_range_necessary` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_cone_lorentz` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_cone_necessary` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_cone_strong` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_patch_lorentz` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_patch_necessary` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_knapp_patch_strong` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_cone` | 6, 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_cone_two` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_free` | 4, 25, 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_free_two` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_sector` | 5, 25, 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_sector_two` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_surface` | 7, 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_main_surface_two` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.thm_periodic_estimate` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `ReverseSquareKnapp.waveMat_mulVec_passiveDiff` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
