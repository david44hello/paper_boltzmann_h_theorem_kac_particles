# Where to find what

All definitions that the twenty-two statements use are in one file, [Statement.lean](Kinetic/Statement.lean). It imports only Mathlib. [RegistryChallenge.lean](RegistryChallenge.lean) has the same definitions, word for word, and the twenty-two statements with open proofs.

The comments above the compared theorems name all hypotheses. All other comments of the library are short descriptions and do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

| Paper | Theorem in Lean | Statement | File |
| --- | --- | --- | --- |
| 1.2 | `Kinetic.entropy_balance` | `thmMain` | [LandauComplete.lean](Kinetic/LandauComplete.lean) |
| 1.3 | `Kinetic.relaxation_theorem` | `thmRelax` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 1.4 | `Kinetic.limit_theorem` | `thmLimit` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 1.5 | `Kinetic.chaos_theorem` | `thmChaos` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 1.6 | `Kinetic.landau_theorem` | `thmLandau` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 1.7 | `Kinetic.hard_theorem` | `thmHard` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 1.8 | `Kinetic.rate_theorem` | `thmRate` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 1.9 | `Kinetic.nocut_theorem` | `thmNoCut` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 1.10 | `Kinetic.cases_corollary` | `corCases` | [FinalParticles.lean](Kinetic/FinalParticles.lean) |
| 3.2 | `Kinetic.boltzmann_chain_rule` | `thmChain` | [BoltzmannChain.lean](Kinetic/BoltzmannChain.lean) |
| 3.5 | `Kinetic.boltzmann_sharp` | `thmSlope` | [BoltzmannChain.lean](Kinetic/BoltzmannChain.lean) |
| 3.7 | `Kinetic.Transport.metric_theorem_free` | `thmMetric` | [MetricFree.lean](Kinetic/MetricFree.lean) |
| 4.1 | `Kinetic.landau_complete` | `thmLandauU` | [LandauComplete.lean](Kinetic/LandauComplete.lean) |
| 5.1 | `Kinetic.conservation_laws` | `corCons` | [BoltzmannMoments.lean](Kinetic/BoltzmannMoments.lean) |
| 5.2 | `Kinetic.stability_result` | `corStability` | [StabilityResult.lean](Kinetic/StabilityResult.lean) |
| 5.3 | `Kinetic.grazing_result` | `corGrazing` | [GrazingResult.lean](Kinetic/GrazingResult.lean) |
| 5.4 | `Kinetic.steady_solutions` | `corSteady` | [SteadyResult.lean](Kinetic/SteadyResult.lean) |
| 5.5 | `Kinetic.radial_conservation` | `corRadial` | [RadialConclusion.lean](Kinetic/RadialConclusion.lean) |
| 6.1 | `Kinetic.equilibrium_result` | `thmEqui` | [EquilibriumResult.lean](Kinetic/EquilibriumResult.lean) |
| 6.6 | `Kinetic.all_times_result` | `corAllTimes` | [AllTimesResult.lean](Kinetic/AllTimesResult.lean) |
| 7.1 | `Kinetic.unique_result` | `thmUnique` | [UniqueClosing.lean](Kinetic/UniqueClosing.lean) |
| 7.2 | `Kinetic.growing_result` | `thmUniqueB` | [GrowClosing.lean](Kinetic/GrowClosing.lean) |

## How the proofs go

- **Sections 3 and 4.** The three estimates for one rotation are in `RotationDissipation`, `RotationMotion` and `RotationAction`, and the chain rules are in `BoltzmannChain` and `LandauChain`.
- **Section 5.** The files `Weak*` prove one abstract theorem on limits of weak equations with bounded production. `StabilityResult` applies it to one kernel and `GrazingResult` to the grazing limit (`Graze*`). `Steady*` treats steady states by small rotations.
- **Section 6.** `Tail*` controls the energy at large velocities, `ScaleBound` the entropy at small scales, and `EquilibriumResult` combines them. `AllTimes` and `AllTimesResult` give the uniform statement for all times. `TailPrinted*` has Proposition 6.2 and Lemmas 6.3 and 6.4 with the printed test function.
- **Section 7.** `UniqueTime` has the weak equation for test functions that depend on the time. `UniqueBoltz` and `UniqueLevel` have the estimates at one time for the two equations, `UniqueBracket` bounds the rest by the relative entropy, and `UniqueClosing` integrates in time. `Grow*` has the case of growing derivatives.
- **Particles, Sections 8 to 12.** `KacFlow` has the equation of the particles and their entropy, `KacLower` and `KacLowerB` the lower semicontinuity, `KacWeak*` and `KacLaw*` the equation for the laws of the empirical measures, `KacTimes` and `KacSuper*` the random solutions, `KacSequence` the limit theorem for one sequence of systems, and `KacTheorems` Theorems 1.3 to 1.5. `KacGraze*` has the Landau equation.
- **Hard potentials, Section 13.** `KacHard*` and `KacFree*` have the particles with unbounded rates and the solution with constant energy in the limit. `Kept*` has the uniqueness and the moments of this solution, `Floor*` the Gaussian lower bound. `Statement` states the six theorems of other works that remain as hypotheses.
- **No cut-off, Section 14.** `NoCut*` has Theorem 1.9: the particles, the moments, the laws in the limit and the use of the uniqueness theorem.
- **Corollary 1.10.** `KacShort*` has the smooth solution for a short time, Proposition 7.3, and `KacCases*` and `ChaosCases` the three parts. `KacCasesRoot` has the chain rule for √F that leads to the theorem of Tabary.
- **Lemma 12.1.** `KacFixed*` has a fixed number of particles without a cut-off.
- **The superposition principle.** `Super*` proves it on sequences, and `KacSuper*` applies it to the laws of the particles.
- **The final theorems.** `FinalParticles` has Theorems 1.3 to 1.9 and Corollary 1.10 with the hypotheses that remain, and `FinalSupport` and the files with `Printed` in the name have the lemmas and propositions in the printed form.

## Scope

Each of the 47 numbered results has a Lean name in [CLAIM_MAP.tsv](CLAIM_MAP.tsv). Remarks in the text of the paper between them are not covered, unless the claim map says so.
