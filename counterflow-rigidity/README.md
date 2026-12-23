# Counterflow rigidity and a gap for net charge in one ground state: two coupled quantum rotor lattices

| file or folder | content |
|---|---|
| `counterflow-rigidity.pdf`, `counterflow-rigidity.tex` | the paper (version 1) and its source |
| `programs/` | two programs for the constants, four test programs, one comparison of the numbers in the paper with the output |
| `logs/` | reference output |
| `verify_all.sh`, `requirements.txt` | runs everything: `sh verify_all.sh python3` (5 to 10 minutes, below 300 MB) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## The question

In a pair of coupled layers it can happen that current flows only in opposite directions in the two layers, while the pair as a whole
is an insulator. Can both properties be proved for one and the same ground state, at fixed coupling constants?

## What the paper proves

The model: two quantum rotors on each site of a periodic lattice of side L in d = 2 or 3 dimensions, integer mean filling of each
component, temperature zero. A repulsion U_c acts on the net charge of a site, u on the difference of the charges. Each component hops
with amplitude t_1, t_2. A bound pair of opposite charges (an exciton) hops with amplitude J. This last term is put in by hand.

1. If u/J < 4.82 (d = 2) or 9.64 (d = 3), a relative twist of the two phases by phi costs an energy of at least a constant times
   phi^2 L^(d-2), and the excitons have a condensate. This holds for every U_c, t_1, t_2.
2. If U_c > 14.7 (t_1+t_2) (d = 2) or 18.7 (t_1+t_2) (d = 3) and L >= 8, a common twist costs an energy that is exponentially small
   in L, the coherence of a single component decays exponentially, and net charge has a gap. This holds for every u and J.
3. When both conditions hold, all this is true at the same parameters, for one Hamiltonian and its unique ground state.
4. For one rotor per site in an arbitrary gauge field: a unique ground state with a gap, for U/J > 14.7 and 18.7 (L >= 8).
   Before: 32 and 48, in the folder `rotor-twist`, which also has the first half of item 1 for one rotor per site.

## Limits

- The exciton hopping J is not derived. In a real two-component insulator it arises in second order in t_1, t_2.
- Integer filling of each component. The experiments with atoms (one particle per site in total) and the electron bilayers have half
  filling of each component. There the proof of item 2 fails as it stands. No existing experiment is covered.
- Ground state energies and equilibrium currents only. No positive temperature, no currents in time, no drag measurement.
- No electrons, no Coulomb tail, no disorder. The conditions are sufficient, not optimal.
- Our search for earlier work was limited. No human specialist has reviewed the proofs.
- The programs certify five constants and one table. The four tests look for wrong signs and factors on small systems and prove nothing.

## The programs

| program | what it does |
|---|---|
| `certificate_constants.py` | ball arithmetic: I_2, I_3, the thresholds, the table of energies; controls |
| `constants_walks.py` | the same constants by counting closed random walks with integers |
| `test_two_layers.py` | test A: two rotors per site in the charge basis, rings of 4 and 6 |
| `test_paths.py` | test B: the representation with a path of the relative phase; frozen random amplitudes |
| `test_matrix_ring.py` | test C, written separately for an internal check: twists, gaps, false versions as controls |
| `test_one_rotor.py` | test D, from the same internal check: one rotor per site on the 3x3 torus in gauge fields |
| `check_paper.py` | compares the numbers in the paper with the output |

No code is shared between the programs of the author side (A, B) and those of the internal check (C, D). `verify_all.sh` ends with
`ALL VERIFIED` and status 0, or with `NOT VERIFIED` and a non-zero status, also if Python or a package is missing.
