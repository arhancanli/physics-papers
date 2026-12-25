# The photoelectric effect for atoms with N electrons in non-relativistic quantum electrodynamics, in the limit of a small fine-structure constant

Paper: `photoelectric-n-electrons.pdf` (source `photoelectric-n-electrons.tex`), 25 December 2026.

**Result.** For an atom with any number of electrons (Coulomb repulsion included) coupled to the quantised radiation field (Pauli-Fierz Hamiltonian), in the limit of a small fine-structure constant alpha:
- One photon whose energy lies between the ionisation energy and the energy that removes two electrons sets an electron free for all times with probability alpha^3 P_1 + o(alpha^3), if the photon excites no bound state inside the continuum. P_1 is the golden-rule integral with the fully correlated electron states. Without this condition alpha^3 P_1 is still a lower bound. At every energy an upper bound of the order alpha^3 is proved; the lower bound counts only energies below the one that removes two electrons. For one electron no condition is needed.
- At times alpha^(-b), b < 3/2, the same formula holds for all photon energies and adds up over the photons; for photons that cannot remove two electrons, the free electron has the photon energy minus the energy that is left in the ion; for a coherent beam the probability is proportional to the photon number above the threshold and of second order below it.
- If the total energy is below the threshold, no electron ever escapes; this is exact and a corollary of a theorem of Griesemer (2004).

**Limits.**
- Probabilities per pulse, not rates.
- Atoms, not metals: there is no work function here, and this is not the experiment of Millikan (1916).
- The limit alpha to 0. The value alpha = 1/137 is NOT covered; the present proof for infinite times would need alpha below about 10^(-258).
- For infinite times only the probability of ionisation and only one photon. Lines, several photons and beams only up to times alpha^(-b), b < 3/2.
- Fixed cutoff at high photon energies, fixed nucleus, non-relativistic electrons, no magnetic moment of the spin.
- It is not shown in general that P_1 > 0 (for one and two electrons it is shown for suitable photons of arbitrarily high energy).

**Earlier work.** For one electron the probability at times alpha^(-b), several photons included, is Theorem 5.2 of M. Griesemer and H. Zenk (Comm. Math. Phys. 300, 615, 2010; arXiv:0910.1809). They also treat infinite times under the assumption that Rayleigh scattering is asymptotically complete. A preprint of T. Fuda and I. Sasaki of 18 December 2026 (Hexagon 2612.03892) announces a proof of completeness for every number of electrons, for energies below the threshold; if it stands, this assumption is fulfilled. It makes no statement about the probability of ionisation. Its authors do not claim to have checked every step, and we do not use it. Simpler models: V. Bach, F. Klopp, H. Zenk (2001), H. Zenk (2008). New, as far as we found: the probability of ionisation for two and more electrons; for infinite times a proof that the electron does not return, without the use of completeness; lines with an excited ion; growing photon numbers.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about twenty minutes, two threads, about 320 MB)

The last line must be `RESULT ALL PASSED`. Two controls must fail inside the script: inequality (5.1) without its correction term, and the comparison with a wrong constant in the golden rule. If one of them passes, the script reports an error. One criterion of `check.py` (the packet at E - I = -0.30) was corrected after the run; Section 9 of the paper says why. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`.

| file | content |
|---|---|
| `programs/a1_flux.py` | inequalities (5.1), (5.2) for one photon and a moving plane, with a control |
| `programs/a2_dynamics.py` | one-dimensional atom with two electrons and a quantised field, motion in time; data of the figure |
| `programs/a3_formula.py` | golden-rule coefficient of the same atom, computed separately without field operators |
| `programs/a4_calculus.py` | formulas (6.8), (6.9) for functions of the momentum observable, on random matrices |
| `programs/a5_boundary.py` | why the results of a2 and a3 differ for the two packets below the threshold |
| `programs/b1_kernels.py` | separate program for Section 5 with projection and soft cut, (5.2) to (5.4); exponents of Section 6 in exact fractions |
| `programs/b2_atom_ci.py` | separate program: another model atom, exact Fock space, several photons, below the threshold |
| `programs/b3_units.py` | units, times, the size of alpha that the proof needs, helium, cross-section of hydrogen |
| `programs/figure.py` | draws `figure.pdf` |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

The programs b1 to b3 were written separately from a1 to a5. All numbers are ordinary floating point numbers. They are tests; the proofs do not use them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
