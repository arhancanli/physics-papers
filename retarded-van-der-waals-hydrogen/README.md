# Retarded van der Waals attraction of two hydrogen atoms in non-relativistic quantum electrodynamics at weak coupling

Arhan Canli

| file | content |
|---|---|
| `retarded-van-der-waals-hydrogen.pdf`, `retarded-van-der-waals-hydrogen.tex` | the paper (version 2, 31 December 2026) and its source |
| `programs/` | small programs that check single steps; reference logs in `programs/logs/` |
| `verify.sh` | runs all programs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/retarded-van-der-waals-hydrogen

The proofs were made by AI systems; no human specialist has checked them.

## The question

Two hydrogen atoms are electrically neutral, and still they attract each other at large distances R. With the instantaneous Coulomb force
the energy is proportional to -1/R^6 (London 1930). Casimir and Polder computed in 1948 that the finite speed of light weakens this to
-1/R^7 at very large distances. Their calculation is perturbation theory; the terms that are left out are not estimated. Can the statement
be proved from the Hamiltonian of non-relativistic quantum electrodynamics?

## What the paper proves

Units: lengths in Bohr radii, energies in 27.2 eV; alpha is the fine-structure constant.

1. Theorem 2.1. Two hydrogen atoms, fixed nuclei, spinless electrons, full Pauli-Fierz Hamiltonian with a fixed ultraviolet form factor, no
   dipole approximation. There are alpha_0, R_0 and C such that for all alpha <= alpha_0 and all R >= R_0 the interaction energy is
   -V_0(R) (1 + eps), |eps| <= C (alpha + R^-2), where V_0 is the Casimir-Polder integral.
   So the attraction is 6.499/R^6 for R well below 1/alpha, and 23 (9/2)^2/(4 pi alpha R^7) for R well above 1/alpha.
2. Theorem 2.3. At fixed alpha <= alpha_0 the limit of R^7 times the energy, in terms of two static response numbers of one dressed atom.

The function V_0 is not new. It is due to Casimir and Polder; Miyao and Spohn (arXiv 0901.3678 and 1205.1091) derived the R^-7 law and V_0
for the same Hamiltonian under the assumption that the higher cumulants do not matter. What is added is a proof at small alpha.

## Changes in version 2

One comparison was added after Theorem 2.3; no theorem, proof or program was changed. The coefficients of the small magnetic terms in
Theorem 2.3 are those of Feinberg and Sucher. Miyao and Spohn (arXiv 0901.3678, eq. 4.31) give other magnetic coefficients for the same
Hamiltonian and discuss the difference themselves. The paper now names the place where the two calculations part, with a check that can be
done on paper (one sign in their eq. B.19, arXiv version). The leading term and the R^-7 law are the same in both. No human specialist has
checked this comparison.

## What is not shown

- "Small alpha" is meant literally. With the constants as they are written the proof needs alpha below about 10^-17
  (a necessary condition; a sufficient value was not computed). There is no information at the value 1/137 of nature.
- The form factor is fixed at the scale of the Bohr radius. A cutoff at the Compton wave length is not covered.
- No spin, no moving nuclei, no positive temperature, no atoms other than hydrogen. With spin the magnetic interaction at large
  distances is different and stronger.
- The energy is bounded, not its derivative (the force).

## How to run the programs (this does not verify the proofs)

The proofs use no computer. The programs check single formulas and steps in floating point or computer algebra.

| program | what it does |
|---|---|
| `oscillators_exact.py` | two oscillators with an exactly known energy: both limits, and the size of the remainder |
| `mode_sum.py` | the same energies from the normal modes of the complete quadratic Hamiltonian, without the formulas of the paper; also the electric-magnetic term |
| `formulas.py` | the kernels, the integrals 23/4 and 7/4, two inequalities, the response of hydrogen |
| `crossover_curve.py` | the numbers of Figure 1 |
| `toy_cluster.py` | a finite toy model for the cluster expansion: exact activities against the tree bound |

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # PY=/path/to/python3 selects the interpreter; less than a minute, below 200 MB

Expected last line: `ALL CHECKS PASSED (checks of single steps, not a proof)`. Running the programs rewrites the logs; differences in the last
digits change the checksums of the logs. The paper compiles with `tectonic retarded-van-der-waals-hydrogen.tex` or any recent LaTeX.
