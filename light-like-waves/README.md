# Gapless transverse excitations in a three-dimensional quantum rotor model with dynamical charges

| file | content |
|---|---|
| `rotor-gapless.pdf`, `rotor-gapless.tex` | the paper (21 pages) and its source |
| `programs/` | the programs for the computer-assisted steps, tests, reference logs and a README of its own |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

The model has a quantum rotor on every link of the cubic lattice, an on-site energy U, an energy V for charges, a ring exchange K and a charge hopping J.

1. For U <= min(K/1280, V/80) and 0 <= J <= V/16, on every torus and at every sufficiently small momentum k other than zero, there are at least two orthonormal eigenstates with energies between c|k| and C|k| above the ground state, where c and C are explicit and do not depend on the volume.
2. So in this region of couplings the model with periodic boundary conditions is in no gapped phase, whatever the degeneracy of the ground state.
3. Without charge hopping (J = 0, K/1000000 <= U <= K/1280) there are two such states with energies between 1/6 and 7/2 times the spin-wave energy, on every torus with at least 6 sites in each direction and at every momentum up to a fixed size (0 < |kappa|^2 <= 3/2, where kappa_i = 2 sin(k_i/2)).
4. In the infinite volume there is spectrum between c|k| and C|k| at every small momentum k, and if a limit of ground states is decomposed into translation-invariant ground states, those without a spectral gap carry at least 48 per cent of the weight.

## Limits

- A rotor has infinitely many states per link. The result does not cover spins or any other model with finitely many states per site, and it is not a proof of anything about quantum spin ice.
- The model is a gauge theory in unitary gauge: it is the Hamiltonian form of the compact abelian Higgs model. The Gauss law has been solved; it does not emerge from a model without it. The ring exchange is put into the Hamiltonian by hand.
- The existence of a massless phase is not new. It was proved for the Euclidean lattice theory by Guth (1980) and by Fröhlich and Spencer (1982), and Kondo, Barata, and Borgs and Nill treated the model with matter. We know these papers only from abstracts, reviews and citing papers, and claim no priority over them.
- The exact velocity and the Coulomb law are not proved. States below c|k| are not excluded, and the states found need not be single particles.
- For J > 0 the constants are poor: in the example of Table 1 the ratio C/c is about 400000, and the smallest torus with an admissible momentum has L = 3565. There the theorem is a statement about very large systems.
- The proof has not been reviewed by a human specialist. The programs check finite inequalities only; that these imply the theorems is proved in the text, and this part has to be read.

## How to verify

Python 3.12 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3             # about three minutes; last line: ALL VERIFIED

Three programs that share no code prove the positivity statement of Lemma 4.1. Two further programs check the loop sum of Lemma 4.5, the numbers in the proofs and Table 1.
Controls with wrong data must be refused. `programs/README.md` says which program belongs to which step of the paper.
The paper compiles with `tectonic rotor-gapless.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, 22 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
