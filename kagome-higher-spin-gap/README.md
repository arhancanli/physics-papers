# A uniform spectral gap for nearest-neighbour resonating valence-bond states of spins S >= 5/2 on the kagome lattice

Author: Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `kagome-higher-spin-gap.pdf`, `kagome-higher-spin-gap.tex` | the paper and its source |
| `programs/geometry_one.py`, `programs/geometry_two.py` | the detour around a lost patch (N = 31), two separately written programs |
| `programs/strands.cpp`, `programs/norm_one.py` | norm method for S = 9/2 and all S >= 11/2, program one (integer tables, rational arithmetic) |
| `programs/norm_two.py` | norm method, program two (exact arithmetic with square roots of d), also the condition without a closed neighbour |
| `programs/norm_table.cpp`, `programs/norm_three.py` | norm method, program three |
| `programs/blocks_one.cpp`, `programs/tile_blocks.py` | block method: the certificate for S = 5/2 to 5, and the hexagon |
| `programs/blocks_two.cpp` | block method, program two, separately written |
| `programs/run_blocks.sh`, `programs/type_list.py` | runs all types for one d |
| `programs/crude_bound.py` | a cruder estimate for S >= 15/2 |
| `programs/check_logs.py`, `programs/check_paper.py`, `programs/verify.sh` | reads the logs, compares them with the paper, with controls |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## In plain words

Two neighbouring magnetic atoms can form a singlet, a pair whose magnetic moments cancel. In 1973 Anderson proposed that in some magnets the atoms are in a superposition of very many ways to pair up. The paper takes the sum of all pairings of nearest neighbours on the kagome lattice, a net of triangles that share corners, with one spin S on every site. It writes down a Hamiltonian that has these sums as its states of lowest energy. For every S >= 5/2 it proves that the energy gap above them does not close when the system becomes infinitely large.

## What the paper proves

1. For every integer or half-integer S >= 5/2 the nearest-neighbour RVB state of spins S on the kagome lattice (all nearest-neighbour coverings, all lattice translations, no imposed pattern) is the ground state of a finite-range, SU(2)-invariant Hamiltonian with a gap that does not depend on the size.
2. On tori of a x b hexagonal blocks (nine sites each, a, b >= 4) there are exactly four ground states if ab is even, and no covering exists if ab is odd.
3. With one additional two-level system on every site, a path of Hamiltonians of the same kind with a uniform gap leads to the toric code, up to a product of local unitaries.
4. For every S >= 5/2 all correlations decay exponentially, and all ground states have the same local expectation values, up to exponentially small errors.

## Limits

- Spins 1/2 (the famous case), 1, 3/2 and 2 are not covered. They are open.
- The singlet of two spins S is invariant under Sp(2S+1) (half-integer S) or O(2S+1) (integer S). State and Hamiltonian have this larger symmetry: this is a statement about N = 2S+1 >= 6 components.
- The Hamiltonian is made for the state. Its terms act on up to 43 spins. It is not the Heisenberg model and not a model of a material.
- The value of the gap is not given. It may depend on S.
- For integer S a much simpler model with the same symmetry, with couplings between nearest neighbours only, was studied numerically by Block, D'Emidio and Kaul (arXiv:1906.06246, 2020): signs of a gapped Z2 spin liquid for S >= 5, another order for S <= 4. Nothing is proved about it here.
- For very large S (of the order of 60 by our estimate) a gap follows already from Schuch, Perez-Garcia and Cirac (arXiv:1010.3732, 2011). The point here is the explicit range S >= 5/2.
- The proofs are on paper. They use finite computations: the geometry of the detour, and one number for a patch of 13 triangles for each S, with rigorous error bounds.
- The norm method, the geometry and, for the number behind the gap, the block method (S = 5/2 to 5, all 420 cases) have each been run completely with two separately written programs, with the same result (the rounding errors are bounded rigorously in one of the two block programs and estimated in the other). The block computations for the hexagon and for the decay of correlations (S = 5/2 to 4) have been run with one of these programs only.
- The search for earlier work was limited. The proofs and the checks were made by AI systems. No human specialist has checked them.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # seconds: reference logs, comparison with the paper, control
    sh programs/verify.sh python3          # about ten minutes, below 200 MB, C++ compiler and LAPACK: everything except the large blocks; last line: ALL VERIFIED
    sh programs/verify.sh python3 blocks   # in addition all 210 types with both block programs: days on one thread, 3.2 GB

The paper was compiled with tectonic (`tectonic kagome-higher-spin-gap.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
