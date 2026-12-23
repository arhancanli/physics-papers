# Long-range order of on-site electron pairs at explicit couplings on a lattice of five-site blocks

| file | content |
|---|---|
| `main.pdf`, `main.tex` | the paper and its source |
| `programs/` | the programs, see below |
| `logs/` | reference output |
| `verify_all.sh` | runs all programs, with the refused cases |
| `lean/` | formal proof in Lean 4 of Gaussian domination for models A and B, for the plaquette model of the paper in the folder `explicit-dwave-order` and for the model of `pair-order-triangles`; its README says exactly what is covered |
| `SHA256SUMS` | checksums of all other files |

## What the paper proves

Lattice: blocks of five sites at the points of Z^3, every site joined to 34 others, t the hopping inside a block, lambda between blocks.

- Model A, the attractive Hubbard model at half filling, t = 7/4 lambda: off-diagonal long-range order of on-site pairs in the average over the ground states with one electron per site (there is only one, by a theorem of Lieb) for every 0 < lambda <= |U|/800, and in the Gibbs states for every 0 < lambda <= |U|/1250 and 0 < T <= 2 lambda^2/|U|, for all large volumes.
- Model B, repulsive interactions and one localised electron on each site that moves between two places with amplitude t_p, t = 2 lambda, U = 0, in the average over the ground states for V = 7/2 t_p and lambda <= t_p/1000; Gibbs states for V = 3 t_p, lambda <= t_p/2000 and T <= 0.289 lambda^2/t_p.

## Limits

- The lattices are designed, not natural: flux pi through the squares of blocks, a sign pattern inside the blocks, and several amplitudes that must be exactly equal. In model B the potential of the localised electron must be exactly -V.
- One electron per site. The hopping is small against the attraction. Pairs are on-site s-wave pairs; there is no statement on d waves.
- In model B the attraction is built in by the localised electron.
- The volume from which on the bounds hold is not computed. No stiffness, no Meissner effect.
- Nothing is proved for Z^3 with one site per point. There pair order and charge order are related by a symmetry at half filling; the lattice used here does not have this symmetry.
- The bounds for the size of the order at the largest couplings are tiny; they show that there is order, not how large it is.
- The proof quotes one theorem (Gaussian domination for finite products of matrices) from earlier papers. The consequence that is used, inequality (A.4) for the Hamiltonians (1.3) and (1.4) themselves, with all numbers and with exactly 5 L^3 mobile electrons, and E(N) >= E(5 L^3) are proved in Lean 4 (folder `lean/`), in model B with one localised electron on every site. The susceptibility bound (5.4), which is proved in Appendix A, and everything after it, in particular Theorems A and B, are not part of the formal proof.
- No human specialist has examined the proof.

## Changes

Version 2, 23 December 2026: the folder `lean/` is new, and the statements in the paper on what is checked formally are updated (last paragraph before Lemma 5.2, sentences after Theorem A.1). The theorems, the proofs, the constants and the programs are those of version 1 (23 December 2026).

## Programs

| program | content | kind |
|---|---|---|
| `chain_ball.py` | all numbers of both theorems and both tables | proof, ball arithmetic (python-flint) |
| `chain_interval.py` | the same, written separately; counts the graph constants itself | proof, interval arithmetic (mpmath) |
| `cases.json`, `cases_false.json` | the printed cases with their bounds, seven cases that must be refused; one false claim that must fail | data |
| `tests_exact.py` | the lemmas on clusters of three to five sites | test, floating point |
| `ring_test.py` | the susceptibility bound (5.4) against exact values on small rings | test, floating point |

Python 3.11 or newer with `programs/requirements.txt`. In this folder:

    shasum -a 256 -c SHA256SUMS
    sh verify_all.sh /path/to/python3

The last line must be `ALL VERIFIED`. The run takes about five minutes. The two proof programs need about 120 MB, the two tests about 0.5 GB.
