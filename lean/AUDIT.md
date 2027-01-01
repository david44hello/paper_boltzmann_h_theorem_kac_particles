# Kernel axiom audit

Lean reported dependencies for 54 distinct declarations in 47 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Kinetic.Kac.Fixed.fixed_printed` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.angles_printed` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.entropy_lemma` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.equation_proposition` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.equilibrium_support` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.facts_support` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.fixed_width` | 48 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.good_lemma` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.large_values` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.lem_level` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.lem_one` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.levels_exist` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.lower_proposition` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.moments_printed` | 47 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.one_rotation` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.prop_scales` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.prop_tight` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.rate_support` | 44 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.small_production` | 45 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.superposition_support` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Printed.time_support` | 46 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Short.prop_short` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Tail.Settled.scales` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Transport.dominates_free` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Transport.metric_theorem_free` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Transport.realizes_free` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.all_times_result` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.axis_motion` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.axis_preservation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.boltzmann_chain_rule` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.boltzmann_sharp` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.cases_corollary` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.chaos_theorem` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.conservation_laws` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.entropy_balance` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.equilibrium_result` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.fixed_entropy_curve` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.grazing_result` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.growing_result` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.hard_theorem` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.landau_action_smoothing` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.landau_complete` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.landau_theorem` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.limit_theorem` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.nocut_theorem` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.radial_conservation` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.rate_theorem` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.relaxation_theorem` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.rotation_action` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.rotation_dissipation` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.rotation_motion` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.stability_result` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.steady_solutions` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.unique_result` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
