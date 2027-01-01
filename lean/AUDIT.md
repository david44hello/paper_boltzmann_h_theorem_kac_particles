# Kernel axiom audit

Lean reported dependencies for 26 distinct declarations in 19 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 28.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `Kinetic.AngularMixture.law` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.AngularMixture.moment` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Tail.Settled.scales` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Transport.dominates` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Transport.metric_theorem` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.Transport.realizes` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.all_times_result` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.axis_motion` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.axis_preservation` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.boltzmann_chain_rule` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.boltzmann_sharp` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.conservation_laws` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.entropy_balance` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.equilibrium_result` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.fixed_entropy_curve` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.grazing_result` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.landau_action_smoothing` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.landau_complete` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.radial_conservation` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.rotation_action` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.rotation_dissipation` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.rotation_motion` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.scale_control` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.stability_result` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.steady_solutions` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `Kinetic.unique_result` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
