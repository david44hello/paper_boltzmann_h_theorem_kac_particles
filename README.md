# Boltzmann's H-Theorem Holds with Equality for Villani's (1998) H-Solutions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/FZGQF.PQNNQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25821128  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25821127

## Abstract

For the spatially homogeneous Boltzmann equation with soft potentials |v−w|^γ, −4 ≤ γ < 0, and the Landau equation (Coulomb γ=−3 included), global solutions for general initial data of finite mass, energy and entropy are Villani's (1998) H-solutions, for which in general only an entropy inequality was known. In Part I we prove that every H-solution satisfies Boltzmann's H-theorem with equality, is a curve of maximal slope of the entropy, and if global tends to the Maxwellian in L¹((1+|v|²) dv) with finite energy only (no rate), for a large class of angular kernels with or without Grad's cut-off. No entropy is lost in weak or grazing limits (uniformly in time if energies converge), and no H-solution leaves a smooth solution M e^ρ with bounded ρ,∇ρ,∇²ρ (extending Tabary's Landau uniqueness to Boltzmann and Landau down to γ=−4, without higher moments). This extends equality from non-singular kernels (Lu and Erbar; Duong and He) and L^p-bounded Landau solutions with γ>−3 (Carrillo, Delgadino, Desvillettes and Wu) to −4 ≤ γ < 0 as expected by Carrillo, Delgadino and Wu. In Part II we apply this to Kac's (1956) N-particle system for −4 ≤ γ ≤ 1 (including all forces r^(−s), s > 2, without cut-off, and Landau) from entropically chaotic initial states with converging energies and finite energy and entropy only. Extending the entropy method of Mischler, Mouhot and Erbar, we prove relaxation uniformly in N without uniqueness, no entropy loss along subsequences in law at each time, and uniform-in-time entropic chaos whenever the limit is unique. For hard spheres (where Basile, Benedetto and Orrieri proved fixed-time chaos for the same f₀ at fixed momentum and energy), chaos holds uniformly in time and relative entropy per particle decays as C e^(−ct)+δ_N (δ_N → 0, no rate in N).

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/tree/main/lean (checked with Lean 4, lake comparator, and nanoda).

This is a partial Lean 4 formalization of version 1 of the paper: it proves `13` of the `22` main theorems and corollaries in `RegistryChallenge.lean` (`11` unconditional — Theorems 1.2, 3.2, 3.5, 4.1, 6.1, and 7.1 and Corollaries 5.1, 5.2, 5.3, 5.4, and 6.6 — and `2` conditional on three named theorems from other works: Theorem 3.7 from `Transport.MetricDerivative` [Ambrosio, Gigli, and Savaré, Theorem 1.1.2] and `Transport.Reshetnyak` [Ambrosio, Fusco, and Pallara, Theorem 2.38], and Corollary 5.5 from `Matter.MassConservation` [companion preprint version 2, Theorem 1.3], with no custom Lean axioms and no unproved step of this paper's own proof assumed). Not formalized in Lean: Theorems 1.3 to 1.9, Theorem 7.2, and Corollary 1.10 (no result of Part II on Kac's particle system is proved in Lean here), as well as Proposition 6.2 and Lemmas 6.3 and 6.4 (the Lean proof of Theorem 6.1 uses an alternate test function without a rate). See [`lean/README.md`](lean/README.md), [`lean/WHAT_TO_READ.md`](lean/WHAT_TO_READ.md), and [`lean/CLAIM_MAP.tsv`](lean/CLAIM_MAP.tsv) for the exact statements, hypotheses, and verification instructions.

Theorem numbers as in version 1 of the paper.

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_boltzmann_h_theorem_kac_particles/

## Contents

- `paper/boltzmann_h_theorem_kac_particles_v1.pdf`: the paper (v1, 70 pages).
- `paper/boltzmann_h_theorem_kac_particles_v1.tex`: its LaTeX source.
- `lean/`: partial Lean 4 formalization of version 1 (see [`lean/README.md`](lean/README.md)).
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- `lean/`: Copyright (C) Dave Goel 2026–now. All rights reserved. See [`LICENSE`](LICENSE).
- Third-party dependencies listed in `lean/lake-manifest.json` retain their respective licenses.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:59:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982406** (`2026-12-31 06:22:43 UTC`)
- **`lean_v1`** — [`timestamps/lean_v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/lean_v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/lean_v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_boltzmann_h_theorem_kac_particles/blob/main/timestamps/lean_v1/SHA256SUMS.txt) (527 files: lean/) | RFC 3161 (DigiCert): `2027-01-01 00:15:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982542** (`2027-01-01 00:20:11 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
