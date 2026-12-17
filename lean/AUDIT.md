# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 13 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 19.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SpinGlassUniv.cor_2_8_finite_mixtures` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.eq_1` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.lemma_2_4` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.lemma_2_5` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.lemma_2_6_finite_mixtures` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.prop_2_11_finite_mixtures` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.prop_2_11_i` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.prop_2_7_finite_mixtures` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.prop_2_7_limit_finite_mixtures` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.thm_7_1_one_coordinate_change` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.thm_7_1_restore_increases` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.thm_7_1_row_reversal` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SpinGlassUniv.thm_7_1_single_term_even` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
