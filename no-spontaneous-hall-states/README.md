# Absence of spontaneous Hall states in half-filled bipartite and attractive Hubbard models at positive temperature

Arhan Canli

| file | content |
|---|---|
| `no-spontaneous-hall-states.pdf`, `no-spontaneous-hall-states.tex`, `figure1.pdf` | the paper (version 2, 31 December 2026; version 1: 25 December 2026), its source and its figure |
| `lean/` | proof of Theorem 1.1 (dimension one and two) in Lean 4, with a README of its own |
| `programs/` | tests of identities, signs and inequalities on small clusters, the figure |
| `logs/` | reference output of the programs |
| `verify.sh` | runs the programs |
| `LICENSE` | CC BY 4.0 for everything except `lean/`, which has the Apache License 2.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/no-spontaneous-hall-states

The proofs, the programs, the Lean files and the text were made by AI systems; no human specialist has checked them.

Version 2 adds a proof in Lean 4 of the theorem on one and two dimensions (folder `lean`, Section 8 of the paper). Theorems, proofs, programs and
numbers are those of version 1.

## The question

In 1988 Haldane described a crystal that shows the Hall effect without a net magnetic field, because its electrons circulate in the same
sense in every cell. Can electrons choose such a circulation by themselves, only because they interact?

## What the paper proves

All statements hold at every positive temperature, for every periodic equilibrium state of the infinite lattice.

1. Dimension one and two, with a short and complete proof (Section 2): no Haldane mass in the Hubbard model with repulsion at half filling on
   bipartite lattices, no charge current between any two sites in the Hubbard model with attraction at any filling on any lattice.
2. Every dimension, if the interaction matrix is strictly definite (honeycomb lattice with U on the sites and V between neighbours:
   |U| > 3V): no Haldane mass, no scalar spin chirality, no Hall part in the linear response of the bulk. The same for the Haldane mass of
   spinless electrons at half filling with repulsion between neighbours.
3. Honeycomb lattice at half filling, hopping between neighbours, all real U and all V >= 0: no current on any bond.
4. Heisenberg antiferromagnets on bipartite lattices: no scalar chirality. Hard-core bosons with hopping of one sign: no currents.

## What has been checked in Lean 4

- Theorem 1.1 completely: dimension one and two, every positive temperature, every periodic equilibrium state; also the honeycomb lattice with
  U >= 3V >= 0 (no Haldane mass) and with V = 0 (no currents).
- The bound for finite systems, without the rate.
- Every model of the theorem (in case (b): with periodic mu) has a periodic equilibrium state, in every dimension; so the theorem does not speak about nothing.

Not in Lean: Theorems 1.2 to 1.6 (points 2, 3 and 4 above, except what point 1 covers), and the variational principle, which connects condition (1.3) of the
paper with the usual definition of equilibrium states; it is cited from the literature.

## What is not shown

- Nothing about the Hubbard model with repulsion away from half filling, and nothing about loop currents in the cuprates.
- Real graphene is not covered: its electrons also hop between second neighbours, its filling can change, and the Coulomb force is long ranged.
- With repulsion, staggered currents and chiral pair correlations are not excluded on general lattices. A model with two layers and
  spontaneous staggered currents is known (Capponi, Wu, Zhang 2004). Absence of the sign problem does not imply absence of currents.
- With repulsion, hopping between second neighbours and lattices that are not bipartite are not covered.
- The Haldane mass for |U| < 3V, and for spinless electrons with repulsion between second neighbours, is not decided.
- Temperature zero is covered only for limits of states of positive temperature. Transport along edges and disorder are not treated.

## How to run the programs (this does not verify the proofs)

The proofs in the paper do not use a computer. The programs use floating point arithmetic. The Lean files do not depend on them; `lean/README.md` says how to
compile them.

| program | what it does |
|---|---|
| `parity_substitution.py`, `parity_matrices.py` | the table of the paper, by two programs written separately; the outputs must agree |
| `two_copies.py` | two-copy form of the Hamiltonians, inequality of Lemma 2.1 with a control that must fail, bound for insertions |
| `rotation_lemma.py` | the ingredients of Lemma 2.2: energy, reversal of the source, gain of entropy |
| `mirror.py` | Section 4 on a chain of strips: signs, adjoint, closed ring, insertions that interleave in time |
| `screened_potential.py` | smallest eigenvalue of an interaction matrix on the honeycomb lattice |
| `figure.py` | Figure 1 |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about ten seconds; PY=... selects the interpreter

The programs overwrite `logs/`; rounding errors in the last digits may differ from the reference logs. Used here: Python 3.12, numpy 2,
scipy 1, matplotlib 3.
