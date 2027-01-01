<!-- LIVE-LINKS-START -->
**Lean 4 and nanoda checked the proofs independently. Comparator compared the formal statements.**

The proofs cover thirteen of the twenty-two main theorems and corollaries. Eleven results (Theorems 1.2, 3.2, 3.5, 4.1, 6.1 and 7.1 and Corollaries 5.1, 5.2, 5.3, 5.4 and 6.6) have no mathematical hypothesis beyond the printed ones. Two results (Theorem 3.7 and Corollary 5.5) are proved from three named theorems of other works, listed below. Those three are not proved in this repository. No step of this paper is assumed as a hypothesis. There are no custom Lean axioms. The formalization is partial.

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

**Partial formalization.** The paper has 22 main theorems and corollaries. Thirteen of them are proved here in Lean 4.37.1 with Mathlib: Theorems 1.2, 3.2, 3.5, 3.7, 4.1, 6.1 and 7.1 and Corollaries 5.1, 5.2, 5.3, 5.4, 5.5 and 6.6. The other nine are not proved here: Theorems 1.3 to 1.9 and 7.2 and Corollary 1.10. In particular no result of Part II (Kac's particle system) is proved in Lean here. The library has only definitions and a few auxiliary lemmas for it. The [claim map](CLAIM_MAP.tsv) has one row for each of the 47 numbered results.

## What the thirteen results assume

Eleven results have no hypotheses beyond those of the paper. Two take theorems of other works as explicit hypotheses. These are not proved in this repository:

- **Theorem 3.7** takes two published theorems. `Transport.MetricDerivative` is Theorem 1.1.2 of Ambrosio, Gigli and Savaré (*Gradient Flows*), and `Transport.Reshetnyak` is the lower semicontinuity theorem of Reshetnyak, Theorem 2.38 of Ambrosio, Fusco and Pallara.
- **Corollary 5.5** takes `Matter.MassConservation`, the conservation of mass for radial homogeneous solutions with finite entropy production. This is Theorem 1.3 of D. Goel, *Renormalized Solutions of the Boltzmann Equation Can Create Matter, but Never with Finitely Many Collisions*, [version 2](https://doi.org/10.5281/zenodo.25820903), which Corollary 5.5 cites.

No custom Lean axiom is declared; all proofs use only Lean's three standard axioms.

## Where the Lean proofs differ from the paper

- **Section 6.** Proposition 6.2 and Lemmas 6.3 and 6.4 are *not* proved as printed. The Lean proof of Theorem 6.1 uses another test function, x⁴/(1+x)³ in place of the printed one, and shows that the energy at large velocities is small uniformly for all times. It does not give the printed rate.
- **Lemma 2.1.** Both formulas are proved with a measure on the angle and an orthogonal frame, not with a measure on the group of rotations.
- **Theorem 7.1.** As in the paper, the derivatives of ρ are weak derivatives with bounds almost everywhere. In Lean the angular integral in the equation of g is the limit of the integrals without a small cap around angle 0, where the printed functions b may be singular. If b satisfies the printed condition only after b(θ) and b(π − θ) are added (Section 2), read the theorem for this sum on (0, π/2], because the cap around angle π is not left out.

## What to read

Start with [RegistryChallenge.lean](RegistryChallenge.lean). It has all definitions and the thirteen statements in one file, and it imports only Mathlib. Its proofs are open on purpose. The library in `Kinetic/` proves them. The [guide](WHAT_TO_READ.md) says where each proof is.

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
