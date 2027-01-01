<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator compared the formal statements.**

The proofs cover all twenty-two main theorems and corollaries. Eighteen results (Theorems 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 3.2, 3.5, 3.7, 4.1, 6.1, 7.1 and 7.2 and Corollaries 5.1, 5.2, 5.3, 5.4 and 6.6) have no mathematical hypothesis beyond the printed ones. Four results (Theorems 1.8 and 1.9 and Corollaries 1.10 and 5.5) take six named theorems of other works as explicit hypotheses, listed below. Those are not proved in this repository. No step of this paper is assumed as a hypothesis. There are no custom Lean axioms.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | The kernel accepted the proofs. | Passed |
| nanoda | An independent kernel checked the solution. | Passed |
| Comparator | The proved statements match the listed formal statements. | Passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boltzmann_h_theorem_kac_particles/
<!-- LIVE-LINKS-END -->

Theorem numbers as in version 1 of the paper.

# Lean files for "Boltzmann's H-Theorem Holds with Equality for Villani's (1998) H-Solutions"

By Dave Goel

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles).

The paper has 22 main theorems and corollaries. All of them are proved here in Lean 4.37.1 with Mathlib: Theorems 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 1.8, 1.9, 3.2, 3.5, 3.7, 4.1, 6.1, 7.1 and 7.2 and Corollaries 1.10, 5.1, 5.2, 5.3, 5.4, 5.5 and 6.6. The 25 numbered lemmas and propositions are proved too, 13.5 from the same theorem of Lu and Mouhot as Theorem 1.8. The [claim map](CLAIM_MAP.tsv) has one row for each of the 47 numbered results.

## What the results assume

Eighteen results have no hypotheses beyond those of the paper. Four take theorems of other works as explicit hypotheses. These are not proved in this repository:

- `Kac.RateKept`, used in Theorem 1.8: exponential convergence of the solution with constant energy, for hard potentials with a cut-off, in the norm of L¹ with the weight 1+|v|², Theorem 1.5 with Remark 1.6(3) of X. Lu and C. Mouhot, *part II: rate of convergence to equilibrium* (J. Differential Equations 258, 2015).
- `NoCut.HeydeckerUniqueness`, used in Theorem 1.9: uniqueness of the weak solution for hard potentials without a cut-off, Theorem 2 of D. Heydecker, *Kac's process with hard potentials and a moderate angular singularity* (Arch. Ration. Mech. Anal. 244, 2022).
- `Outside.XuUniqueness`, used in Corollary 1.10: uniqueness of the weak solution for moderately soft potentials without a cut-off, Theorem 1.3 of L. Xu, *Uniqueness and propagation of chaos for the Boltzmann equation with moderately soft potentials* (Ann. Appl. Probab. 28, 2018).
- `Outside.FournierHaurayUniqueness`, used in Corollary 1.10: uniqueness of the weak solution of the Landau equation for moderately soft potentials, Theorem 1.4(i) of N. Fournier and M. Hauray, *Propagation of chaos for the Landau equation with moderately soft potentials* (Ann. Probab. 44, 2016).
- `Outside.TabaryUniqueness`, used in Corollary 1.10: uniqueness of the H-solution of the Landau equation for very soft potentials beside a smooth one, Theorem 1.2 of C. Tabary, *Weak-strong uniqueness for the Landau equation by a relative entropy method* (SIAM J. Math. Anal. 58, 2026).
- `Matter.MassConservation`, used in Corollary 5.5: conservation of mass for radial homogeneous solutions with finite entropy production, Theorem 1.3 of D. Goel, *Renormalized Solutions of the Boltzmann Equation Can Create Matter, but Never with Finitely Many Collisions*, [version 2](https://doi.org/10.5281/zenodo.25820903).

Particle systems as in the theorems exist: for each density f₀ with a finite energy and entropy, `Printed.levels_exist` and `Printed.systems_exist` give systems whose particles are independent with the density f₀ at the time zero. One case is left out. The paper says that Theorem 1.9 holds also if the particles have no cut-off. The Lean statement covers each such system, but that one exists is not proved.

No custom Lean axiom is declared; all proofs use only Lean's three standard axioms.

## Where the Lean proofs differ from the paper

- **Section 6.** The Lean proof of Theorem 6.1 does not use 6.2, 6.3 and 6.4. It uses another test function, x⁴/(1+x)³ in place of the printed one, and shows first that the energy at large velocities is small uniformly for all times. Proposition 6.2 with the printed rate then follows from Theorem 6.1. Lemmas 6.3 and 6.4 are proved for the printed test function. Their versions for the Landau equation, which the paper describes in the text after 6.4, are not stated.
- **Theorem 7.1.** As in the paper, the derivatives of ρ are weak derivatives with bounds almost everywhere. In Lean the angular integral in the equation of g is the limit of the integrals without a small cap around angle 0, where the printed functions b may be singular. If b satisfies the printed condition only after b(θ) and b(π − θ) are added (Section 2), read the theorem for this sum on (0, π/2], because the cap around angle π is not left out.
- **Lemma 3.4.** The Lean statement says that a suitable lift of the current to the rotations exists, not that it is the one of the paper.
- **Lemma 12.1.** As in the paper, a particle system without a cut-off is the limit in L¹ of the systems with a cut-off. Theorems 1.3 to 1.5 and 1.9 use this meaning. The semigroup consists of contractions on the complex space L¹. Its strong continuity at the time zero is not stated.
- **The forces r^(-s) in Corollary 1.10(a).** The Lean statement is about all kernels with the exponents of these forces. That the forces have such kernels is taken from the paper.
- **Definitions.** In Lean a solution of the master equation is by definition a symmetric probability density at each time, and a solution of an equation is by definition one for which the integrals in it converge. The paper derives both.
- **Lower semicontinuity.** Proposition 10.1 is proved with test functions and duality in place of martingales. The entropy inequality for the particles, Lemma 8.1, is proved with equality.
- **Proposition 11.3.** The measure on the curves is given as the law of a random continuous curve.
- **Maxwell molecules (γ = 0), Sections 13 and 14.** That no energy escapes to large velocities is proved with the Fourier transform of the solution, where the paper uses the proof of Proposition 6.2.
- **Theorem 1.7.** The Lean statement also says that a conservative solution exists. That its energy is constant and that it is the only one is Lemma 13.1.

## Published theorems that are proved here too

The paper cites these theorems. In Lean they are proved in the cases that the paper needs, so nothing is assumed from them. The proofs need not follow the published ones.

- The superposition principle for continuity equations on sequences (Ambrosio and Trevisan), in `SuperTheorem.lean`. The proof follows Markov chains in discrete time.
- Uniqueness of the solution with constant energy for hard potentials with a cut-off, and the moments that it gains (Lu and Mouhot, part I), in `KeptUnique.lean` and `KeptGainAll.lean`.
- The Gaussian lower bound for this solution at positive times (Mouhot), in `FloorHard.lean`.
- The entropy identity for this solution (Lu), in `HardPrintedIdentity.lean`. Here it follows from the theorem for the particles, the uniqueness and the moments.
- For Theorem 3.7, the metric derivative of a curve, in `MetricFreeSpeed.lean`, and the lower semicontinuity theorem of Reshetnyak for the integrand of the action, in `MetricFreeLower.lean`.

## What to read

Start with [RegistryChallenge.lean](RegistryChallenge.lean). It has all definitions and the twenty-two statements in one file, and it imports only Mathlib. Its proofs are open on purpose. The library in `Kinetic/` proves them. The [guide](WHAT_TO_READ.md) says where each proof is.

## How to verify

Use Lean 4.37.1 (`elan` reads `lean-toolchain`) and the Mathlib revision in `lake-manifest.json`. From this folder:

```sh
./scripts/check.sh
export PATH="$(lean --print-prefix)/bin:$PATH"
lake --no-cache comparator --config=comparator.json
```

The first command ends with `PASS Build, source scan and mapped declaration audit.` The comparator ends with `Your solution is okay!`

## Rights

Copyright (C) Dave Goel 2026–now. All rights reserved. See [LICENSE](../LICENSE).
