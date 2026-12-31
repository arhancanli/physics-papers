# Schwinger's alpha/(2 pi) from the lowest energy of an electron in a magnetic field: Hamiltonian electrodynamics with cut-offs, infinite volume first

Paper: `electron-moment-volume-first.pdf` (source `electron-moment-volume-first.tex`), 31 December 2026.

**The question.** The magnetic moment of the electron is larger than Dirac's value by the factor 1 + alpha/(2 pi) + ... (Schwinger 1948). What can be proved about it from the energies of a Hamiltonian, when the volume goes to infinity before the coupling goes to zero? The number of electron-positron pairs in the vacuum grows with the volume, so this is not a matter of perturbation theory alone.

**The result.** Coulomb gauge, electrons, positrons, instantaneous Coulomb force and transverse photons, magnetic field b, box of side L. Fixed smooth cut-offs: photons only for kappa <= |k| <= Lambda with kappa > 0.
- The lowest energy with charge one lies at 1 + alpha e_2 + O(alpha^2) above the vacuum energy. The constants do not depend on L, and the limit L to infinity exists.
- g/2 - 1 is defined as -2/b times the difference of this limit at the fields b and 0. L to infinity first, then alpha to 0, then the cut-offs and the field in any order: (g/2 - 1)/alpha -> 1/(2 pi).
- A trap (first order in alpha): with a momentum cut-off the rest energy and the inertial mass differ by an amount that does not disappear for large cut-offs. The spin splitting, measured with a magneton that is formed with the rest energy, gives for g/2 - 1 the value 5/3 times alpha/(2 pi) with a cut-off in the photon momentum and -1 times alpha/(2 pi) with a cut-off in the electron energy. The inertial mass repairs this. The lowest level is not affected.

**What it does not say.**
- Photons with |k| < kappa are left out until after alpha has gone to zero. The case kappa = 0 at fixed alpha is the open problem, and it is not solved.
- The limits of the cut-offs and of the field commute only after alpha has gone to zero.
- The coupling must be extremely small: about 1e-12 for kappa = 1/2, Lambda = 4, where the coefficient even has the wrong sign, and about 1e-18 for kappa = 0.01, Lambda = 10, where it is within five per cent. Below these values the expansion converges. The error bound is below the first-order term of the energy only for alpha below about 1e-21 and 7e-32, and below Schwinger's term in g/2 only for alpha below about 3e-24 and 7e-36. All these numbers are estimates. Nothing follows for alpha = 1/137.

**What is new and what is not.** The number is Schwinger's (1948), the definition by the lowest level goes back, by later accounts, to Luttinger (1948), the shift of this level at order alpha to Demeur (1953), Newton (1954), Jancovici (1969) and Constantinescu (1972), the calculation in the Coulomb gauge with a cut-off to Grotch and Kazes (1976), the difference of rest energy and inertial mass in a theory that is not Lorentz invariant to Bell (1962). Convergent electrodynamics with a massive photon and a fixed cut-off is due to Mastropietro (2007). New, as far as we found, is the statement on the lowest energies of the Hamiltonian in a magnetic field, uniformly in the volume, with Schwinger's number; and the values 5/3 and -1. What was read and where we searched is in Sections 1.4 and 7.3. HAL was not searched.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs, which are in the paper)

    bash programs/verify.sh python3 OUTFOLDER

Some minutes, one thread, below 280 MB; needed: numpy, scipy, mpmath. The last line must be `RESULT ALL PASSED`. With `SIX=1` in front, the ring with six sites is included.

| file in `programs` | content |
|---|---|
| `coefficient.py` | first-order coefficient e_2(b), program A; closed form of the slope in exact arithmetic (floating point otherwise) |
| `coefficient2.py` | the same, program B, written independently; order of the limits after alpha -> 0 |
| `masses.py` | rest energy, inertial mass and the two lowest levels for both kinds of cut-off; data of Figure 1 |
| `lemmas.py` | determinant bound, number of trees, first-order formula against exact diagonalisation |
| `ring.py` | toy ring with a filled sea: decay of the blocks, zero of 1 - K |
| `size.py` | estimates of the admissible coupling |
| `jets.py`, `common.py` | exact rational series; memory limit and test output |
| `verify.sh` | runs everything, with controls that must be refused |
| `logs` | outputs of the run of 31 December 2026 |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
