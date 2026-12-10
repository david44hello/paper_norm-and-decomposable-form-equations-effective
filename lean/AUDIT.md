# Kernel axiom audit

Lean reported dependencies for 13 distinct declarations in 6 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 8.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `NormForms.arithmetic_norm_families` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.integral_norm_families` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.integral_norm_infinite_iff_signature` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.localization_hasFiniteQuotients` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.localization_residue_surjective` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.norm_fiber_infinite_iff` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.rank_defect_infinite` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.terminal_etale_structure` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.terminal_multiplication_table` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.terminal_norm_form` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.vanishing_unit_ratios` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormForms.weighted_norm_families` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `NormFormsCompanion.height_of_avoids_bounded_relations` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
