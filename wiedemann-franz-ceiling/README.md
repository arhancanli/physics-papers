# When is the Wiedemann-Franz value an upper limit? Electrons and phonons in the Boltzmann equation

Paper: `wiedemann-franz-ceiling.pdf` (source `wiedemann-franz-ceiling.tex`), 1 January 2027, version 2.

**Version 2, 1 January 2027: a correction and a new section.** Version 1 said that published data for palladium (lambda_tr larger than lambda) speak against the first condition there. That compared the wrong numbers. The condition compares alpha^2F_tr with alpha^2F_out, the scattering rate weighted with the squared velocity, not with alpha^2F. From the published resistivity and heat conductivity curves we obtain lambda_out = 0.434 +- 0.014 against lambda_tr = 0.43: on the thermal average the condition holds narrowly in palladium; energy by energy it is unknown. The theorems are unchanged. New: Section 2, a test with published computed spectra.

**The question.** The lattice part of the heat conductivity of a metal is often found by subtracting L0 sigma T (the Wiedemann-Franz value) from the measured conductivity. This is a safe lower limit only if the electrons carry at most L0 sigma T. When is that guaranteed?

**The answer.** In the linearised Boltzmann equation, for electrons scattered by impurities and phonons, kappa_e <= L0 sigma T holds
- if the scattering kernel at each phonon energy is positive semidefinite (isotropic metal: alpha^2F_tr <= alpha^2F_out at every energy; if the velocity is the same on the whole Fermi surface, alpha^2F_out = alpha^2F), and
- if all phonon energies are at most 7.60 kT; at lower temperature, if one integral over the spectrum is not negative (formula 1.2 of the paper). It is never negative if alpha^2F_tr / w^6 does not increase with w.

**The exception.** A narrow phonon line that reverses the velocity of the electrons: kappa_e / (L0 sigma T) reaches 1.63, 1.31, 1.05 when the impurity rate is 0.01, 0.1, 1 times the phonon rate (numerical values).

**What it does not say.**
- Temperature far below the Fermi temperature, no magnetic field, phonons in equilibrium, bulk sample. Electrons that scatter on each other are not covered.
- Acoustic phonons satisfy the kernel condition in the Debye model without umklapp scattering. With umklapp scattering, or on a Fermi surface that is not a sphere, it has to be computed. Published calculations allow two partial tests (Section 2). (a) Al, Pb, V, Nb, Ta, Mo, Cu, Pd: only thermal averages; they agree with the condition within the error. This is not a guarantee. (b) Energy by energy, but with alpha^2F in place of the unpublished alpha^2F_out (isotropic reading): one calculation of lead without spin-orbit coupling satisfies it at every energy; three other spectra of lead satisfy only a weaker condition (from 17 to 42 K on); MgB2 does not satisfy it in this reading. This is not a statement about these metals themselves.
- In all cases solved here kappa_e stayed below L0 sigma T. A published first-principles calculation (Tong and others 2019) lists five values above it at 300 K, up to 1.10 L0 sigma T. The theorems assume that density of states, velocity and matrix elements are constant over the thermal window.
- No measurement was analysed.
- Several older books and papers could not be read; an older proof of a part is possible.

**Checks.** `bash programs/verify.sh PYTHON OUTFOLDER` (numpy, scipy; about one minute) runs 43 tests, 10 of them controls that must fail. Logs are in `programs/logs`. `programs/curves.csv` holds the curves that we read from the figures of the cited open papers.

The proofs in this paper were made by AI systems; no human specialist has checked them.

Licence: CC BY 4.0.
