# The cut-off law of high-harmonic generation in the low-frequency limit: proof for a zero-range atom and an upper bound for hydrogen

Author: Arhan Canli. Version 1, December 2026.

Scope: one electron and the limit of slow strong fields. For hydrogen only an upper bound is proved, no plateau, and in a range that excludes the usual fields of harmonic experiments. The proofs, the programs and their checks were made by AI systems. No human specialist has checked them.

| file | content |
|---|---|
| `cutoff-law.pdf`, `cutoff-law.tex`, `figures/` | the paper, its source and the data of Figure 1 |
| `programs/program_one.py`, `programs/solver_one.c` | interval certificate for the constant, spectra of the zero-range atom, amplitude of the returning wave, data of the figure |
| `programs/program_two.py`, `programs/solver_two.c` | separately written: classical part by brute force, spectra, main term of the plateau |
| `programs/grid.py` | third check: the partial differential equation itself on a grid |
| `programs/check_paper.py`, `programs/verify.sh` | comparison of the results with the paper, with a control |
| `programs/logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## In plain words

An atom in a strong laser field sends out light whose frequency is a high multiple of the laser frequency. The spectrum has a long plateau and ends at an edge. In the classical picture (Corkum 1993; Kulander, Schafer and Krause 1993; Lewenstein et al. 1994) the field pulls an electron out of the atom, drives it away and back, and the edge is the largest energy with which the electron can return: 3.17 U, where U is the mean energy of the quivering motion. The paper asks whether this law is a theorem for some atom in some limit.

## What the paper proves

Atomic units; w is the laser frequency, E the field strength, U = E^2/(4 w^2), I the binding energy. The spectrum is that of the dipole acceleration, seen through a window of a fixed number of cycles. The limit is w to 0 with U much larger than I.

1. One dimension, attractive delta potential, pulse alpha from a class of analytic pulses: above (c(alpha) + delta) U the spectrum is at most w^(-k) exp(-c min(delta, 1)^(3/2) E^2/w^3) for small w/E. Here c(alpha) is the largest classical return energy of that pulse in units of U. For a cosine field that is switched on slowly, or fast at its crest, it is close to 3.1731...
2. The same atom, cosine field switched on fast at its crest, weak ionisation: every interval of energies between 0 and 3.1731 U carries at least a power of w (the exponent depends on the interval). So the edge is sharp in this case.
3. Hydrogen in three dimensions with the Coulomb force, w^(1/8) <= E <= 1: above (3.1731 + delta) U the emission of a cosine field that is switched on fast is smaller than every power of w. This is an upper bound only.

## Limits

- These are theorems about a limit. For hydrogen the condition w^(1/8) <= E excludes the usual fields of harmonic experiments.
- That hydrogen has a plateau below the edge is not proved.
- 3.1731 is not the constant of every pulse. Two pulses in the paper have 3.98 and 4.68.
- Repeated scattering does not raise the energy at the nucleus. The known 10 U of photoelectrons is an energy at a distant detector.
- The known shift 1.32 I of the edge is inside the error. At a fixed ratio U/I no sharp edge is expected (heuristic).
- Slow switching (for the lower bound), more than one electron and the propagation of light in a gas are open.
- For the zero-range atom the asymptotic form of the spectrum is known in physics (Okajima, Tolstikhin, Morishita, Phys. Rev. A 85, 063406 (2012); only the abstract was available to us). The paper adds a proof with error bounds for the exact solution, not the law itself.
- The proofs are on paper. The programs work in floating point, apart from the certificate for the constant; they look for contradictions and prove nothing. No human specialist has reviewed the proofs. The search for earlier work was limited.

## How to verify

    shasum -a 256 -c SHA256SUMS            # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # a second: reference logs against the paper
    sh programs/verify.sh python3          # five to ten minutes, needs a C compiler: runs all programs again; last line: ALL VERIFIED

The paper was compiled with tectonic (`tectonic cutoff-law.tex`).

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
