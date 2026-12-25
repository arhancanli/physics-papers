# The resonating valence-bond phase on the star lattice: stability and spin-1/2 excitations

Arhan Canli. Version 1, 25 December 2026.

| file | content |
|---|---|
| `star-lattice-spinons.pdf`, `star-lattice-spinons.tex` | the paper and its source |
| `programs/pair_energy_one.cpp`, `programs/pair_energy_two.py` | energy of the state with two unpaired spins on small tori, two separately written programs (floating point) |
| `programs/moments.cpp` | where the magnetic moment sits, sum rule, norm of the state |
| `programs/defect_triangle.py` | scalar products of the coverings of one triangle, with and without an unpaired spin |
| `programs/labels.py` | which sets of legs occur for a patch with two unpaired spins |
| `programs/check_paper.py`, `programs/verify.sh`, `programs/requirements.txt` | run all programs and compare the numbers with the paper, with controls |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/star-lattice-spinons, folder `star-lattice-spinons`. The paper continues `spin-half-star-lattice` in the same collection.

The proofs and programs were made by AI systems; no human specialist has checked them.

## In plain words

Two neighbouring spins 1/2 can form a singlet, a pair whose magnetic moments cancel. A resonating valence-bond state is the superposition of all ways to pair up the spins of a lattice. If two spins are left without a partner, they should be able to separate freely, and each of them would be an excitation with spin 1/2, a spinon. The paper proves this for one designed model on the star lattice, a net of triangles joined by single bonds, and it proves that the state and its excitations survive small changes of the Hamiltonian.

## What the paper proves

1. Stability: every sufficiently weak perturbation of short range, with or without symmetry, leaves the spectral gap open. On tori exactly four low levels remain, and their distances vanish faster than any power of the size.
2. Two unpaired spins cost a bounded energy (at most 6 in units of one term of the Hamiltonian) at every distance.
3. One unpaired spin is a superselection sector of its own: no local operation creates it from the ground state, a rotation by 2 pi multiplies it by -1, and its magnetic moment is exactly 1/2.
4. There are at least four inequivalent sectors: vacuum, spinon, vison, and spinon with vison.
5. Points 2 to 4 hold, with slightly changed energies, for every sufficiently weak perturbation of short range that is invariant under rotations of the spins. Without this symmetry the sectors and the bounded energy survive, but spin is no longer defined.
6. Quoted, not proved here: for the unperturbed model with additional inert two-level systems the four sectors have the fusion and exchange statistics of the toric code.

## Limits

- The Hamiltonian is designed. Each of its terms acts on 24 spins. It is not the Heisenberg model, not a model of a material, and not on the kagome lattice.
- The allowed size of the perturbation is not computed.
- It is not proved that a spinon has an isolated energy band, nor that there are no further sectors.
- Deconfined excitations of spin 1/2 are not new. On the same lattice they were found in soluble models by Yao and Lee (Phys. Rev. Lett. 107, 087205, 2011) and by Yao, Fu and Qi (arXiv:1012.4470, 2010). For models of the kind of Yao and Lee the gap, its stability and the half-odd-integer spin of the vortices are proved in the folder `su2-spin-liquid` of the same collection. Stability and anyons of the triangular quantum dimer model are treated by Xu (arXiv:2612.02204). New here, as far as our searches show, is the proof for a sum of singlet coverings, which overlap.
- The results rest on the companion paper `spin-half-star-lattice` and its computer-assisted part, also made by AI systems and not checked by a human specialist, and on published theorems of Nachtergaele, Sims and Young and of Cha, Naaijkens and Nachtergaele.
- The search for earlier work was limited.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS                          # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs                   # seconds: compares the reference logs with the paper
    sh programs/verify.sh python3                        # about two minutes, below 1 GB, needs a C++ compiler; last line: ALL CHECKS OK

The programs illustrate the theorems on small tori. No proof depends on them. The paper was compiled with tectonic (`tectonic star-lattice-spinons.tex`).
