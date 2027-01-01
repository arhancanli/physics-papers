# The kagome resonating state has the four anyons of the toric code

Author: Arhan Canli. Version of 1 January 2027.

**The question.** In 1973 Anderson proposed a magnet whose spins pair up into singlets in very many ways at once, a resonating valence-bond state. Does a magnet that consists of spins 1/2 and nothing else have particles that carry spin 1/2 without charge? And can it have particles that are neither bosons nor fermions towards each other? The kagome lattice, a net of triangles that share corners, is the standard place to look for such a magnet.

**The answer.** For the sum of all pairings of nearest neighbours on the kagome lattice: yes. There are four kinds of states that no local operation can turn into each other.

| name | what it is | rotation by 2 pi | two equal ones exchanged |
|---|---|---|---|
| 0 | the ground state | +1 | +1 |
| s | one spin is left without a partner (spinon) | -1 | +1 (boson) |
| v | the pairings get signs along a line to infinity (vison) | +1 | +1 (boson) |
| sv | both together | -1 | -1 (fermion) |

If s is led once round v, the state is multiplied by -1. Two equal particles together are nothing, s and v together are sv. These are the rules of the four particles of the toric code.

## What the paper proves

1. On the observables outside any cone, however narrow, each of the three particles is invisible: its representation is unitarily equivalent to that of the ground state.
2. Approximate Haag duality: whatever commutes with all observables outside a cone lies in the algebra of every slightly wider cone.
3. Fusion and exchange signs as in the table.
4. With a theorem of Y. Ogata (2022): the four sectors and their direct sums form a braided tensor category that is equivalent to that of the toric code.
5. Every pure state that satisfies all terms of the Hamiltonian outside some ball belongs to exactly one of the four.

## What it needs

Two companion papers, folders `kagome-spin-half-rvb` and `kagome-stable-phase` at https://github.com/arhancanli/physics-papers/tree/main/anyons-of-the-kagome-rvb-state.

| part | inequality on far boundaries (computer-assisted) | energy gap | theorem of Ogata |
|---|---|---|---|
| 1, 2, 3, 5 | yes | no | no |
| 4 | yes | yes | yes |

The inequality follows from seven certified inequalities between finite matrices. The gap is a consequence of it.

## Limits

- The Hamiltonian is made for the state; its terms act on 43 sites. Nothing follows for the Heisenberg model or for a material.
- "Particle" means here a kind of state that no local operation makes from the ground state. That such an object moves with a definite energy and momentum is not shown.
- It is not shown that there are no further kinds of particles with property 1.
- Weakly perturbed Hamiltonians are not covered by part 4. For perturbations of finite range one condition of the quoted theorem was not checked; for perturbations with tails the theorem does not apply.
- No gapped path to the toric code is shown, and there are no numbers for the constants.
- Numerical evidence for the order of the toric code in this state is older: Schuch, Poilblanc, Cirac and Perez-Garcia (2012), Wildeboer, Seidel and Melko (2017) and others.
- The proofs in this paper were made by AI systems; no human specialist has checked them. The same holds for the programs.

## Files

| file | content |
|---|---|
| `anyons-of-the-kagome-rvb-state.tex`, `.pdf` | the paper |
| `programs/verify.sh` | runs all checks (a few minutes, below 280 MB) |
| `programs/hops_enumeration.py` | exchange signs by enumeration of coverings |
| `programs/triangle.py`, `programs/signs.py` | the same signs by linear algebra over two elements |
| `programs/two_sheets.py` | the glued surface of the proof of duality, for the toric code |
| `programs/surfaces.py` | the same surface built from the tiles of the kagome lattice |
| `programs/duality_toric.py` | duality itself in the toric code, with regions where it must fail |
| `SHA256SUMS` | checksums |
| `LICENSE` | CC BY 4.0 |

The script that runs everything lies in the folder `programs`. It can be started from any place and writes only into a temporary folder:

    bash programs/verify.sh        # PY=... or PYTHON=... chooses a python with numpy and scipy

The programs test combinatorial steps. They are no part of the proofs and do not test the inequality or the error estimates.
