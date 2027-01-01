# When is the Wiedemann-Franz value an upper limit? Electrons and phonons in the Boltzmann equation

Paper: `wiedemann-franz-ceiling.pdf` (source `wiedemann-franz-ceiling.tex`), 1 January 2027.

**The question.** The lattice part of the heat conductivity of a metal is often found by subtracting L0 sigma T (the Wiedemann-Franz value) from the measured conductivity. This is a safe lower limit only if the electrons carry at most L0 sigma T. When is that guaranteed?

**The answer.** In the linearised Boltzmann equation, for electrons scattered by impurities and phonons, kappa_e <= L0 sigma T holds
- if the scattering kernel at each phonon energy is positive semidefinite (isotropic metal: alpha^2F_tr <= alpha^2F at every energy), and
- if all phonon energies are at most 7.60 kT; at lower temperature, if one integral over the spectrum is not negative (formula 1.2 of the paper). It is never negative if alpha^2F_tr / w^6 does not increase with w.

**The exception.** A narrow phonon line that reverses the velocity of the electrons: kappa_e / (L0 sigma T) reaches 1.63, 1.31, 1.05 when the impurity rate is 0.01, 0.1, 1 times the phonon rate (numerical values).

**What it does not say.**
- Temperature far below the Fermi temperature, no magnetic field, phonons in equilibrium, bulk sample. Electrons that scatter on each other are not covered.
- Acoustic phonons satisfy the kernel condition in the Debye model without umklapp scattering. With umklapp scattering, or on a Fermi surface that is not a sphere, it has to be computed. It was not tested for a real metal; in published data for palladium lambda_tr is larger than lambda, which speaks against it there.
- Several older books and papers could not be read; an older proof of a part is possible.

**Checks.** `bash programs/verify.sh PYTHON OUTFOLDER` (numpy, scipy; about half a minute) runs 27 tests, 6 of them controls that must fail. Logs are in `programs/logs`.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0.
