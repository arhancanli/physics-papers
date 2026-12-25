# A uniform spectral gap for the nearest-neighbour resonating valence-bond state of spins 1/2 on the star lattice

Author: Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `spin-half-star-lattice.pdf`, `spin-half-star-lattice.tex` | the paper and its source |
| `programs/geometry_one.py`, `programs/geometry_two.py` | the detour around a lost patch (N = 43), the order of the six hexagons; two separately written programs |
| `programs/blocks_one.cpp` | program one for the matrix inequalities, one total spin at a time |
| `programs/walk_two.cpp` | program two for the same inequalities, separately written, all labels with S_z = 0 at once |
| `programs/run_star.sh`, `programs/run_small.sh` | run all cases with both programs |
| `programs/explicit_spins.py` | writes the coverings of one hexagon as states of its 24 spins and compares all scalar products with program two |
| `programs/norm_one.py`, `programs/norm_two.cpp` | the norm bound for the lattices with additional spins, two separately written programs |
| `programs/check_logs.py`, `programs/check_paper.py`, `programs/verify.sh` | reads the logs, compares them with the paper, with controls |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers/tree/main/spin-half-star-lattice

## In plain words

Two neighbouring magnetic atoms can form a singlet, a pair whose magnetic moments cancel. In 1973 Anderson proposed that in some magnets the atoms are in a superposition of very many ways to pair up. The paper takes the sum of all pairings of nearest neighbours on the star lattice, a net of triangles joined by single bonds, with one spin 1/2 on every site. It writes down a Hamiltonian that has these sums as its states of lowest energy, and proves that the energy gap above them does not close when the system becomes infinitely large.

## What the paper proves

1. The nearest-neighbour resonating valence-bond state of spins 1/2 on the star lattice (3.12.12), with singlets oriented anticlockwise in the triangles and from one type of triangle to the other between them, is the ground state of a Hamiltonian of finite range, invariant under SU(2) and under all symmetries of the lattice, with a gap that has a lower bound independent of the size.
2. On tori of a x b blocks (18 spins each, a, b >= 4) there are exactly four ground states.
3. All correlations decay exponentially, and all ground states have the same local expectation values, up to exponentially small errors.
4. With one additional two-level system on every bond between triangles, a path of Hamiltonians of the same kind with a uniform gap leads to a model that local unitaries map to the toric code.
5. The same holds for lattices with additional spins: 2k >= 2 additional spins on every bond of the triangles, or chains of 4, 6, 8, ... spins between the triangles. One example is the kagome lattice with two additional spins on every bond.

## Limits

- The Hamiltonian is designed: it is constructed from the state (a parent Hamiltonian). Each of its terms acts on 24 spins. It is not the Heisenberg model and not a model of a material.
- The value of the gap is not given.
- The star lattice has six spins 1/2 per cell, an even number. No general theorem forces topological order there: singlets on all bonds between the triangles form a gapped state without it.
- The kagome lattice with one spin 1/2 per site is not covered. It is open. Our criterion needs a number f below about 0.03, and there it is about 0.46.
- An exactly solvable SU(2)-invariant spin liquid of spins 1/2 on the same lattice, of another kind, was found by Yao and Lee (Phys. Rev. Lett. 107, 087205, 2011). For other spin liquids, too, a gap has been proved, among them the dimer model on the triangular lattice (Xu, arXiv:2612.02204), Kitaev's honeycomb model with one dominant coupling (Misaki, doi:10.5281/zenodo.25551294) and chiral liquids of Yao-Kivelson and Yao-Lee type. New here, as far as our searches show, is the gap for the resonating valence-bond state.
- The idea to make coverings nearly orthogonal by additional spins on the bonds is due to Raman, Moessner and Sondhi (Phys. Rev. B 72, 064413, 2005). For chains of odd length (three or more spins) in place of the sites of the kagome lattice the gap was proved in an earlier paper, quoted in Section 11.4. For five or more spins it follows, by our estimate, from a theorem of Schuch, Perez-Garcia and Cirac (2011).
- Nothing is proved about the spin of single excitations or about stability under perturbations.
- The proofs are on paper. They use finite computations: the geometry of the detour, and matrix inequalities for patches of 19 and 13 triangles, with rigorous bounds for the rounding errors. Every one of these computations has been run completely with two separately written programs.
- The search for earlier work was limited. The proofs and the checks were made by AI systems. No human specialist has checked them.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # seconds: reference logs, comparison with the paper, controls
    sh programs/verify.sh python3          # about five minutes, below 100 MB, C++ compiler and LAPACK: everything except the 19 triangles; last line: ALL CHECKS OK
    sh programs/verify.sh python3 star     # in addition the 19 triangles with both programs: about 25 minutes on one thread, 760 MB

The paper was compiled with tectonic (`tectonic spin-half-star-lattice.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
