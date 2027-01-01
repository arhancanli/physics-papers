# Stability and four sectors of the spin-1/2 resonating valence-bond state on the kagome lattice

Author: Arhan Canli. Version of 1 January 2027. Companion of the folder `kagome-spin-half-rvb` in the same collection.

**What is shown.** A Hamiltonian that is designed for the purpose has sums of singlet coverings of the kagome lattice as ground states, with one spin 1/2 on every site; each of its terms acts on 43 spins. The companion paper proves, with computer assistance, that its energy gap does not close when the system grows. This paper shows what follows: one ground state of the infinite system with exponentially decaying correlations, four ground states on tori that look alike locally, no magnetic order and no order of the bonds, a gap that survives all sufficiently weak perturbations of short range, and sectors with an unpaired spin 1/2 and with a vison. How weak the perturbations have to be is not computed. Nothing is shown for the Heisenberg magnet, for a material or for positive temperature.

| file | content |
|---|---|
| `kagome-stable-phase.tex`, `figures.tex`, `kagome-stable-phase.pdf` | the paper; its pictures |
| `programs/geom.py` | counts for the terms of the Hamiltonian, rank of the map of one tile (integers) |
| `programs/flags.py` | the tile with a flux, an unpaired spin, both: all 32 patterns; patterns and classes on tori (integers) |
| `programs/corner.py` | the small ranks in the lemma on rings (integers) |
| `programs/ltqo.py`, `programs/ring.py`, `programs/brute.py` | tests on cylinders (floating point) |
| `programs/second/` | second set of programs, written separately: one tile, cylinders, counts, a disc with 24 spins |
| `programs/check_paper.py` | compares the numbers of the paper with the logs, and the quoted statements with the companion paper if its folder lies next to this one |
| `programs/verify.sh`, `programs/build.sh`, `programs/requirements.txt` | run everything; build the paper; Python packages |
| `programs/logs/` | reference outputs |
| `LICENSE`, `SHA256SUMS` | CC BY 4.0; checksums of all other files |

Programs and data: https://github.com/arhancanli/physics-papers/tree/main/kagome-stable-phase

## In plain words

Two neighbouring spins 1/2 can form a singlet, a pair whose magnetic moments cancel. A resonating valence-bond state is the superposition of all ways to pair up the spins of a lattice. In 1973 Anderson proposed such states as a new kind of magnet that never orders. The kagome lattice, a net of triangles that share corners, is the standard place to look for them.

The companion paper proves that a Hamiltonian built for this state has an energy gap. This paper asks what follows from the gap. Is the state only a formula, or does it describe something that survives when the forces are changed a little? And what happens if one spin is left without a partner?

## What the paper shows

1. *A general lemma, for every frustration-free Hamiltonian of finite range.* If the gap is uniform on boxes and all ground states on large boxes look the same in a window up to a constant factor, they look the same up to an exponentially small error.
2. *The number of ground states on tori of a x b tiles, a, b >= 4:* four if ab is even, none if ab is odd, proved from one number, the rank 365 of the map of a hexagon. The smallest case with a ground state has 144 spins.

With the gap theorem of the companion paper also:

3. The infinite system has exactly one state in which every term of the Hamiltonian has its lowest value. All its correlations decay exponentially. The four ground states on a torus of L x L tiles cannot be told apart in a ball of radius L/8, up to an exponentially small error. So there is neither magnetic order nor an order of the bonds.
4. Every sufficiently weak perturbation of short range, with or without symmetry, leaves the gap open. Tori of L x L tiles, L even and large, keep exactly four low levels, whose distances vanish faster than any power of L.
5. One unpaired spin 1/2 is a sector of its own: no local operation creates it from the ground state. Two of them cost a bounded energy at every distance.
6. With the vison, a defect in the signs, there are four sectors, that is, four pairwise inequivalent irreducible representations of the local observables. A vison that is carried round an unpaired spin picks up an additional factor -1.
7. Points 5 and 6 survive weak perturbations. Statements on spin need perturbations that are invariant under rotations of the spins.

## Limits

- The Hamiltonian is specially chosen: forces of finite range, each term acts on 43 spins. It is not the Heisenberg magnet and not a model of a material. The Heisenberg magnet is not known to belong to the same phase, and no perturbation theorem reaches it.
- There is no number for the gap or for the allowed strength of the perturbation.
- Nothing is shown for positive temperature.
- The sectors are statements on states of bounded energy. It is not shown that they satisfy the condition of localisation in cones from which the theory of anyons starts. It is not proved that particles with sharp energy bands exist, that there are no further sectors, or that the phase is that of the toric code.
- For dimers on the triangular lattice, which are not spins, Y. Xu (arXiv:2612.02204, December 2026) proves more: the gap, its stability and a complete classification of the anyons.
- Gapped models of spins 1/2 with full rotation symmetry and one spin on each site are not new. The folders `spin-half-star-lattice` and `star-lattice-spinons` of the same collection (25 December 2026) treat the star lattice; D. Goel (26 December 2026, https://github.com/david44hello/paper_square-lattice-su2-gapped-spin-liquid) gives a designed model on the square lattice that can also be placed on the kagome sites.
- The general lemma was not found in the literature by a search of titles and abstracts. This is not a claim of priority.
- The proofs in this paper were made by AI systems; no human specialist has checked them. The same holds for the programs.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS                 # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    bash programs/verify.sh                     # exact computations, about a minute, 120 MB
    bash programs/verify.sh full                # also the tests in floating point, about 15 minutes, 300 MB
    bash programs/verify.sh disc                # the disc with 24 spins, about 1 GB

The last line must end with `0 failed`. The paper is built with `bash programs/build.sh` (needs tectonic).
