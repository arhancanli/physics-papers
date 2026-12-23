# Positive superfluid stiffness in the ground state of a lattice model of electrons with repulsion only

| file or folder | content |
|---|---|
| `main.tex`, `main.pdf` | the paper and its source |
| `programs/` | seven test programs in floating point (Appendix A of the paper) |
| `verify_all.sh` | runs all of them; fails if Python, numpy or scipy is missing |
| `logs/` | reference output of the programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Link: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model is that of the earlier paper "Pair long-range order in a half-filled repulsive Hubbard model on a non-bipartite lattice":
electrons on blocks of five sites with a uniform on-site repulsion as the only interaction, weak hopping lambda between the blocks,
three dimensions, half filling, temperature zero. For all sufficiently small lambda:

1. An external gauge field A on the bonds between blocks, small on every bond, raises the ground state energy by at least
   c nu_1(A) L^3 - C/L^3, where nu_1(A) is the lowest eigenvalue of the lattice Laplacian of a particle of charge 2e in this field.
2. A flux through the hole of the torus that twists the pair phase by phi costs at least c' L dist(phi, 2 pi Z)^2 - C/L^3.
   So the superfluid stiffness is positive.
3. The static transverse response of the infinite system is bounded below by a positive constant, for fields on the bonds between blocks.

## Limits

- A designed model, with flux pi through the squares of blocks. Not a model of a material.
- The bound on lambda and all constants exist but are not computed; the method gives only extremely small lambda.
- No field inside a block, no uniform magnetic field, no critical current, no positive temperature.
- It is not proved that the energy is low at the odd multiples of the flux h/2e.
- One input, a statement about a single block, is the computer-assisted Proposition 3.2 of the earlier paper.
- No human specialist has checked the proof. The programs here are tests of signs and constants, not part of the proof.

## The programs

| program | tests |
|---|---|
| `test1a_domination.py` | Theorem 4.1 on two blocks, largest ratio by a search |
| `test1b_ring.py` | energies of attractive rings at a twist; Theorem 5.4 by a search |
| `test2a_reflection.py` | Theorem 4.1, the reflection step (4.13), Lemma 5.1 |
| `test2b_inequality.py` | Theorem 5.4, Lemma 5.3, the steps (6.4) and (6.6) |
| `test3a_checks.py` | Corollary 2.3, the comparison (8.3), J_0 and Delta of blocks, the bound (7.10) in a solvable chain |
| `test3b_signs.py` | the second-order energy (9.5) and the constant 1/2 in (7.10) |
| `test4_block.py` | J_0 and Delta of blocks by a second method |

The groups 1, 2, 3 and 4 were written separately and share no code. Every program also runs controls that must fail
(a difference without the phase, twice the constant, another charge, a block with Delta > 1) and ends with `RESULT ok` only if they do.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    python3 -m pip install numpy scipy
    sh verify_all.sh python3             # about 15 to 30 minutes; last line: ALL VERIFIED

The last digits of the results of searches may differ between machines.
Compile the paper with `pdflatex main.tex` (three times) or `tectonic main.tex`.
