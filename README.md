# Boltzmann's H-Theorem Holds with Equality for Villani's (1998) H-Solutions

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v1` (2026-12-31)  
**Permanent record:** https://mathpreprints.org/FZGQF.PQNNQ  
**Preprint (Zenodo, v1):** https://doi.org/10.5281/zenodo.25821128  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25821127

## Abstract

For the spatially homogeneous Boltzmann equation with soft potentials |v−w|^γ, −4 ≤ γ < 0, and the Landau equation (Coulomb γ=−3 included), global solutions for general initial data of finite mass, energy and entropy are Villani's (1998) H-solutions, for which in general only an entropy inequality was known. In Part I we prove that every H-solution satisfies Boltzmann's H-theorem with equality, is a curve of maximal slope of the entropy, and if global tends to the Maxwellian in L¹((1+|v|²) dv) with finite energy only (no rate), for a large class of angular kernels with or without Grad's cut-off. No entropy is lost in weak or grazing limits (uniformly in time if energies converge), and no H-solution leaves a smooth solution M e^ρ with bounded ρ,∇ρ,∇²ρ (extending Tabary's Landau uniqueness to Boltzmann and Landau down to γ=−4, without higher moments). This extends equality from non-singular kernels (Lu and Erbar; Duong and He) and L^p-bounded Landau solutions with γ>−3 (Carrillo, Delgadino, Desvillettes and Wu) to −4 ≤ γ < 0 as expected by Carrillo, Delgadino and Wu. In Part II we apply this to Kac's (1956) N-particle system for −4 ≤ γ ≤ 1 (including all forces r^(−s), s > 2, without cut-off, and Landau) from entropically chaotic initial states with converging energies and finite energy and entropy only. Extending the entropy method of Mischler, Mouhot and Erbar, we prove relaxation uniformly in N without uniqueness, no entropy loss along subsequences in law at each time, and uniform-in-time entropic chaos whenever the limit is unique. For hard spheres (where Basile, Benedetto and Orrieri proved fixed-time chaos for the same f₀ at fixed momentum and energy), chaos holds uniformly in time and relative entropy per particle decays as C e^(−ct)+δ_N (δ_N → 0, no rate in N).

## Contents

- `paper/boltzmann_h_theorem_kac_particles_v1.pdf`: the paper (v1, 70 pages).
- `paper/boltzmann_h_theorem_kac_particles_v1.tex`: its LaTeX source.
- `SHA256SUMS`: checksums of the files.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-31 04:59:14 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #982406** (`2026-12-31 06:22:43 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
