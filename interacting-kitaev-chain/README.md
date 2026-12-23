# Explicit stability bounds for the interacting Kitaev chain at equal hopping and pairing

Arhan Canli

| file | content |
|---|---|
| `interacting-kitaev-chain.pdf`, `interacting-kitaev-chain.tex` | the paper and its source |
| `programs/` | the programs, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

The model is the Kitaev chain of spinless fermions with hopping t_j equal to the pairing on every bond (t_j >= t), chemical potentials mu_j, and an interaction U_j (n_j - 1/2)(n_{j+1} - 1/2) between neighbours, of either sign. The values may change from site to site.

1. Open chains of every length. If |U_j| <= t and |mu_j| <= 0.97 t, each parity sector has a unique ground state and a gap of at least 0.05 t; for |mu_j| <= 0.48 t the gap is at least 0.86 t. The paper has a table for interactions up to |U| = 2.8 t. The two ground energies differ by at most an explicit bound that decays exponentially with the length. An operator on the first l sites maps one ground state to the other, up to an error that decays exponentially with l.
2. Rings of at least 20 sites, same region: for each parity the periodic and the antiperiodic ring together have a unique lowest state, with the same gap. For rings longer than an explicit length the ground state of the periodic ring has odd parity and that of the antiperiodic ring even parity.
3. Homogeneous rings with repulsion: the first statement of 2 holds for U <= 0.625 t and |mu| <= 1.08 t + 0.9 U, and in a thin strip around equal hopping and pairing.
4. The tool: the inequality of Ding, Song and Sun for Ising models, for couplings of any sign. It is not claimed as new: a signed extension and the comparison of gaps that follows from it are announced in a preprint of Cao and Xiao (13 December 2026, doi:10.5281/zenodo.25156188), found after the proofs here had been written.

## Limits

- This is a model at one special ratio of hopping and pairing, not a device.
- The bound for the energy difference is smaller than the gap only for long chains: from 68 to 165 sites on, depending on the row, at the edge of the region, and from 9 to 17 sites on well inside.
- The operator at the end is a statement about the two ground states only. In general it is not Hermitian and does not commute with the Hamiltonian. It is not a strong zero mode.
- The region is smaller than the whole phase.
- No human specialist has examined the paper yet. Section 11 of the paper says what has been checked and by whom.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
