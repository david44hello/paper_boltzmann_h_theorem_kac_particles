# Boltzmann's H-Theorem Holds with Equality for Villani's (1998) H-Solutions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/FZGQF.PQNNQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25821128  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25821127

## Abstract

For the spatially homogeneous Boltzmann equation with soft potentials |v−w|^γ, −4 ≤ γ < 0, and the Landau equation (Coulomb γ=−3 included), global solutions for general initial data of finite mass, energy and entropy are Villani's (1998) H-solutions, for which in general only an entropy inequality was known. In Part I we prove that every H-solution satisfies Boltzmann's H-theorem with equality, is a curve of maximal slope of the entropy, and if global tends to the Maxwellian in L¹((1+|v|²) dv) with finite energy only (no rate), for a large class of angular kernels with or without Grad's cut-off. No entropy is lost in weak or grazing limits (uniformly in time if energies converge), and no H-solution leaves a smooth solution M e^ρ with bounded ρ,∇ρ,∇²ρ (extending Tabary's Landau uniqueness to Boltzmann and Landau down to γ=−4, without higher moments). This extends equality from non-singular kernels (Lu and Erbar; Duong and He) and L^p-bounded Landau solutions with γ>−3 (Carrillo, Delgadino, Desvillettes and Wu) to −4 ≤ γ < 0 as expected by Carrillo, Delgadino and Wu. In Part II we apply this to Kac's (1956) N-particle system for −4 ≤ γ ≤ 1 (including all forces r^(−s), s > 2, without cut-off, and Landau) from entropically chaotic initial states with converging energies and finite energy and entropy only. Extending the entropy method of Mischler, Mouhot and Erbar, we prove relaxation uniformly in N without uniqueness, no entropy loss along subsequences in law at each time, and uniform-in-time entropic chaos whenever the limit is unique. For hard spheres (where Basile, Benedetto and Orrieri proved fixed-time chaos for the same f₀ at fixed momentum and energy), chaos holds uniformly in time and relative entropy per particle decays as C e^(−ct)+δ_N (δ_N → 0, no rate in N).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/tree/main/lean (checked with Lean 4, `lake comparator`, and `nanoda`).

The formalization proves all 22 main theorems and corollaries of version 1 of the paper in `lean/RegistryChallenge.lean` (plus all 25 numbered lemmas and propositions, covering all 47 numbered results), with no custom Lean axioms and no step of this paper's own proof assumed as a hypothesis. Eighteen main results are unconditional (Theorems 1.2, 1.3, 1.4, 1.5, 1.6, 1.7, 3.2, 3.5, 3.7, 4.1, 6.1, 7.1, and 7.2 and Corollaries 5.1, 5.2, 5.3, 5.4, and 6.6). Four main results take six named theorems from other works as explicit hypotheses (not proved in this repository): Theorem 1.8 takes `Kac.RateKept` (Lu and Mouhot, part II, Theorem 1.5 with Remark 1.6(3), also used in Proposition 13.5); Theorem 1.9 takes `NoCut.HeydeckerUniqueness` (Heydecker, Theorem 2, used only in part (c) for γ > 0); Corollary 1.10 takes `Outside.XuUniqueness` (Xu, Theorem 1.3), `Outside.FournierHaurayUniqueness` (Fournier and Hauray, Theorem 1.4(i)), and `Outside.TabaryUniqueness` (Tabary, Theorem 1.2); and Corollary 5.5 takes `Matter.MassConservation` (companion preprint version 2, Theorem 1.3). Non-vacuous particle-system existence is proved in `Printed.levels_exist` and `Printed.systems_exist`, while existence of particle systems without any cut-off in Theorem 1.9 and the Landau analogues of Lemmas 6.3 and 6.4 are not stated in Lean. See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, hypotheses, proof differences, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boltzmann_h_theorem_kac_particles/

## Contents

- `paper/boltzmann_h_theorem_kac_particles_v1.pdf`: the paper (v1, 70 pages).
- `paper/boltzmann_h_theorem_kac_particles_v1.tex`: its LaTeX source.
- `lean/`: Lean 4 formalization of version 1 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:59:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982406** (`2026-12-31 06:22:43 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (527 files: earlier partial `lean/` at commit `83ed5ff1`) | RFC 3161 (DigiCert): `2027-01-01 00:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982542** (`2027-01-01 00:20:11 UTC`)
- **`lean_v1_full`** — [`timestamps/lean_v1_full/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/lean_v1_full/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1_full/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/lean_v1_full/SHA256SUMS.txt) (824 files: lean/) | RFC 3161 (DigiCert): `2027-01-01 05:24:33 UTC` (verified) | Bitcoin (OpenTimestamps): Pending Bitcoin confirmation (submitted `2027-01-01 05:24 UTC`, upgrades automatically when confirmed)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
