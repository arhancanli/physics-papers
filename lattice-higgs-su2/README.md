# Exponential decay and the tree-level vector mass in the SU(2) lattice Higgs model at weak coupling

| file | content |
|---|---|
| `lattice-higgs-su2.pdf`, `lattice-higgs-su2.tex` | the paper (version 2) and its source |
| `programs/` | five small programs with their logs and a README; they illustrate, they do not prove |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/lattice-higgs-su2. The proofs, programs and text were made by AI systems under the direction of the author. No human specialist has checked them.

## The question

Without matter a gauge field has waves of every wave length and no mass. Coupled to a Higgs field it has a mass, at least when one expands to
second order around the state of lowest energy ("tree level"). Does the mass survive in the interacting theory, and is it close to the
tree-level value? The paper answers this for one model on a lattice with fixed spacing: SU(2) lattice gauge theory with a Higgs doublet, at weak
gauge coupling. A mass is the rate of exponential decay of correlations.

## What the paper proves

Lattice Z^d, d >= 2, in particular d = 4. Inverse gauge coupling beta, Higgs coupling kappa = m^2 beta, m > 0 fixed.

1. Higgs field of fixed length: there is beta_0(m, d) such that for beta >= beta_0 all Gibbs states agree on gauge-invariant observables, the
   global SU(2) symmetry is unbroken, and all correlations of bounded local gauge-invariant observables decay exponentially, uniformly in the
   volume for free, vacuum and periodic boundary conditions.
2. The decay rate M_W of the zero-momentum two-point function of the gauge-invariant vector field exists, and
   M_0 (1 - C beta^(-1/(d+4)) log beta) <= M_W <= M_0 + C beta^(-1/2) (log beta)^C, where 4 sinh^2(M_0/2) = m^2.
3. Higgs field of variable length with a quartic potential: the lighter of the vector and the scalar mass tends to its tree-level value.
4. With an additional non-compact U(1) field, d >= 3: there is no mass gap; the correlations of its field strength are not summable.

## Limits

- Lattice model at fixed spacing. No continuum limit. The coupling is weak, beta_0 is not computed, and in the proof it grows when m falls.
- No fermions, a fixed length or a simple quartic potential, a non-compact U(1) field: this is not the Standard Model.
- In 4 only the absence of a gap is proved: no power law, no massless one-particle state, and nothing on the mass of the neutral massive field.
- Known before: exponential decay for kappa >= C beta, all compact groups (Osterwalder and Seiler 1978, Fradkin and Shenker 1979, Seiler 1982); for the group U(1) at every
  fixed m (Chatterjee and Yakir 2025); for SU(2) with a Higgs field of fixed length at every fixed m and large beta, the covariances of the gauge
  field in unitary gauge with free boundary conditions (G. T. Alcock, 30 November 2026, https://doi.org/10.5281/zenodo.24671258; before version 1
  of this paper, which missed it; not checked by us); abelian Higgs models (Balaban, Brydges, Imbrie and Jaffe 1984). For the absence of exponential decay in
  abelian models see Brydges and Seiler 1986, of which we could read only the abstract. Scaling limits to a massive
  Gaussian field, without decay on the lattice: Chatterjee 2024 for SU(2), Rajasekaran, Yakir and Zhou 2026 for all compact connected groups.
  A gap near its free value for pure SU(2) theory with a flux and without Higgs field: Misumi 2026. Our search for earlier work was limited.
- The proofs have to be read. No program verifies them.

## Changes

- Version 2, 25 December 2026: references added and corrected; no change of results. Version 1 said that we had found no earlier proof of exponential
  decay for SU(2) at fixed small m. There is one, by G. T. Alcock (30 November 2026). Added here to that statement: all bounded local gauge-invariant
  observables, vacuum and periodic boundary conditions, one Gibbs state on these observables, the rate with error bounds on both sides, smaller m, the
  quartic potential, the U(1) part, and a proof without cluster expansion.
- Version 1: 24 December 2026.

## Check of the files

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
