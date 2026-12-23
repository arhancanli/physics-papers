# Superfluid stiffness and the flux period h/2e in a lattice model of electrons with repulsion only

Version 2, 23 December 2026. The changes against version 1 are listed in Appendix B of the paper.

| file or folder | content |
|---|---|
| `main.tex`, `main.pdf` | the paper and its source |
| `programs/certificate_c.py`, `programs/certificate_d.py` | two certificate programs for the levels of one block (Proposition 10.6); exact and ball arithmetic |
| `programs/test*.py` | eleven test programs in floating point (Appendix A of the paper) |
| `verify_all.sh` | runs all of them; fails if Python, numpy, scipy or python-flint is missing |
| `logs/` | reference output of the programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Link: https://github.com/arhancanli/physics-papers.

## What the paper proves

The model is that of the earlier paper "Pair long-range order in a half-filled repulsive Hubbard model on a non-bipartite lattice":
electrons on blocks of five sites with a uniform on-site repulsion as the only interaction (a single block already binds a pair), weak hopping lambda between the blocks,
three dimensions, half filling, temperature zero. For all sufficiently small lambda:

1. An external gauge field A on the bonds between blocks, small on every bond, raises the ground state energy by at least
   c nu_1(A) L^3 - C/L^3, where nu_1(A) is the lowest eigenvalue of the lattice Laplacian of a particle of charge 2e in this field.
2. A flux through the hole of the torus that twists the pair phase by phi costs at least c' L dist(phi, 2 pi Z)^2 - C/L^3.
   So the superfluid stiffness is positive.
3. The static transverse response of the infinite system is bounded below by a positive constant, for fields on the bonds between blocks.

New in version 2 (Theorem 2.6, for lambda < 0.0079/48; item 5 also needs the small lambda of items 1 to 3):

4. The ground state energy as a function of the flux has the period h/2e (phi -> phi + 2 pi) up to an error C L^5 zeta^L, zeta = 48 lambda/0.0079 < 1, at every flux.
5. So the energy at every multiple of h/2e is that without flux up to this error, there is a local minimum within C/L^2 of each multiple, every global minimum is that close to one of them,
   and half way between them the energy is higher by at least c' pi^2 L - C/L^3.
6. One unpaired electron costs an energy, and the binding energy of a pair at half filling is positive, uniformly in the volume and in every field on the bonds.

The method for items 4 and 6 is due to T. Grover (arXiv:2612.19847), who proved with it, for Hubbard models with one orbital per site and strong coupling,
a uniform gap and an exponentially small effect of a flux h/2e; here it is carried over to blocks, to every flux and to a fixed number of electrons.

## Limits

- A designed model, with flux pi through the squares of blocks. Not a model of a material.
- Two different bounds on lambda: items 4 and 6 hold for lambda < 0.0079/48 = 1.645...e-4; the bound for items 1, 2, 3 and 5, and all constants in them,
  exist but are not computed, and the method gives only extremely small values.
- No field inside a block, no uniform magnetic field, no Meissner effect, no critical current, no positive temperature.
- The flux is external and the statements concern the ground state energy, in the sense of Byers and Yang. Trapped flux, life times of currents
  and the energy of the magnetic field are not treated. Local minima between the multiples of h/2e are not excluded.
- Two inputs about a single block are computer-assisted: Proposition 3.2 of the earlier paper and Proposition 10.6 of this paper.
- No human specialist has checked the proof. The test programs are tests of signs and constants, not part of the proof; the two certificate programs are part of the proof of items 4 and 5 at exactly half filling and of the pair binding in item 6.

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
| `test5a_curves.py` | Lemmas 10.1 and 10.2, the identities (10.9) and (10.10), the weights (10.11) |
| `test5b_energies.py` | Propositions 10.4 and 10.5 on small rings of blocks |
| `test5c_block.py` | levels of the block in floating point; pair binding for two blocks |
| `test6_rings.py` | period h/2e and pair binding on rings of up to ten sites |

The groups 1 to 6 were written separately, and different groups share no code; the same is true of the two certificate programs. Every program also runs controls that must fail
(a difference without the phase, twice the constant, another charge, a block with Delta > 1) and ends with `RESULT ok` only if they do.

## How to verify

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    python3 -m pip install numpy scipy python-flint
    sh verify_all.sh python3             # about 20 to 40 minutes; last line: ALL VERIFIED

The last digits of the results of searches may differ between machines.
Compile the paper with `pdflatex main.tex` (three times) or `tectonic main.tex`.
