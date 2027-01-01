# Where to find what

All definitions that the thirteen statements use are in one file, [Statement.lean](Kinetic/Statement.lean). It imports only Mathlib. [RegistryChallenge.lean](RegistryChallenge.lean) has the same definitions, word for word, and the thirteen statements with open proofs.

The comments above the compared theorems name all hypotheses. All other comments of the library are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

| Paper | Theorem in Lean | Statement | File |
| --- | --- | --- | --- |
| 1.2 | `Kinetic.entropy_balance` | `thmMain` | [LandauComplete.lean](Kinetic/LandauComplete.lean) |
| 3.2 | `Kinetic.boltzmann_chain_rule` | `thmChain` | [BoltzmannChain.lean](Kinetic/BoltzmannChain.lean) |
| 3.5 | `Kinetic.boltzmann_sharp` | `thmSlope` | [BoltzmannChain.lean](Kinetic/BoltzmannChain.lean) |
| 3.7 | `Kinetic.Transport.metric_theorem` | `thmMetric` | [MetricRecovery.lean](Kinetic/MetricRecovery.lean) |
| 4.1 | `Kinetic.landau_complete` | `thmLandauU` | [LandauComplete.lean](Kinetic/LandauComplete.lean) |
| 5.1 | `Kinetic.conservation_laws` | `corCons` | [BoltzmannMoments.lean](Kinetic/BoltzmannMoments.lean) |
| 5.2 | `Kinetic.stability_result` | `corStability` | [StabilityResult.lean](Kinetic/StabilityResult.lean) |
| 5.3 | `Kinetic.grazing_result` | `corGrazing` | [GrazingResult.lean](Kinetic/GrazingResult.lean) |
| 5.4 | `Kinetic.steady_solutions` | `corSteady` | [SteadyResult.lean](Kinetic/SteadyResult.lean) |
| 5.5 | `Kinetic.radial_conservation` | `corRadial` | [RadialConclusion.lean](Kinetic/RadialConclusion.lean) |
| 6.1 | `Kinetic.equilibrium_result` | `thmEqui` | [EquilibriumResult.lean](Kinetic/EquilibriumResult.lean) |
| 6.6 | `Kinetic.all_times_result` | `corAllTimes` | [AllTimesResult.lean](Kinetic/AllTimesResult.lean) |
| 7.1 | `Kinetic.unique_result` | `thmUnique` | [UniqueClosing.lean](Kinetic/UniqueClosing.lean) |

## How the proofs go

- **Sections 3 and 4.** The three estimates for one rotation are in `RotationDissipation`, `RotationMotion` and `RotationAction`, and the chain rules are in `BoltzmannChain` and `LandauChain`.
- **Section 5.** The files `Weak*` prove one abstract theorem on limits of weak equations with bounded production. `StabilityResult` applies it to one kernel and `GrazingResult` to the grazing limit (`Graze*`). `Steady*` treats steady states by small rotations.
- **Section 6.** `Tail*` controls the energy at large velocities, `ScaleBound` the entropy at small scales, and `EquilibriumResult` combines them. `AllTimes` and `AllTimesResult` give the uniform statement for all times.
- **Section 7.** `UniqueTime` has the weak equation for test functions that depend on the time. `UniqueBoltz` and `UniqueLevel` have the estimates at one time for the two equations, `UniqueBracket` bounds the rest by the relative entropy, and `UniqueClosing` integrates in time.

## Scope

The rows of [CLAIM_MAP.tsv](CLAIM_MAP.tsv) without a Lean name are not proved here. Nothing in this folder claims them.
