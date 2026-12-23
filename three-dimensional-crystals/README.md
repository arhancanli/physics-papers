# Three-dimensional crystals below every layered and planar pattern in the Landau-Brazovskii model: computer-assisted proofs for a body-centred cubic crystal and a double gyroid

Arhan Canli

| file | content |
|---|---|
| `three-dimensional-crystals.pdf`, `three-dimensional-crystals.tex` | the paper and its source |
| `figures/` | Figure 1 |
| `programs/` | the programs, the certificates and the crystals, with a README of their own |
| `logs/` | reference logs of all runs used in the paper |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The programs are at https://github.com/arhancanli/physics-papers.

## What the paper proves

The energy per volume is e(v) = < (kappa/2)(Lap v + v)^2 + t v^2/2 - v^3/6 + v^4/24 > for states v with mean value zero. The original constants xi, tau, gamma enter through kappa = (xi/gamma)^2 and t = tau/gamma^2 (wavelength and quartic constant scaled to 1).

- Theorem A. For every kappa >= 3/5 and t in an explicit window (0.03 <= t <= 0.12 for 1 <= kappa <= 4; 0.065 <= t <= 0.115 for kappa >= 10) an explicit body-centred cubic crystal has strictly lower energy than every state that is constant along at least one direction: the uniform state, all layered states, all patterns of cylinders with any lattice, mixtures of such patterns, and planar states without any period.
- Theorem B. For 3 <= kappa <= 5 and t in a second window (-2.55 <= t <= -1.85 at kappa = 4) an explicit double gyroid has strictly lower energy than every such state.
- Theorem C. For 2 <= kappa <= 8 and t in a larger window an explicit double gyroid has strictly lower energy than every layered state.

## Limits

- Theorems A and B say that whatever has the lowest energy varies in all three directions. It is not proved which three-dimensional state is best, that it is periodic, or that a state of lowest energy exists.
- In floating-point computations, and in the published phase diagram arXiv:2510.17080, other three-dimensional crystals (face-centred cubic, A15, sigma) are lower than the bcc crystal in the part of the window of Theorem A with kappa below about 1.4.
- In floating-point computations a mixture of gyroid and layers is lower than the gyroid alone in about the lower half of the window of Theorem B, and a mixture of gyroid and cylinders at its upper edge.
- The windows are not phase boundaries; they only show where certificates were made. One corner of the window of Theorem B, kappa = 5, t = -2, touches the region of the published phase diagram arXiv:2510.17080; the rest lies below the range shown there.
- The mean value is fixed. For a free mean value (order parameter not conserved) nothing is proved.
- Mean-field energy: thermal fluctuations are not included.
- That these phases appear next to each other is old physics (Alexander, McTague 1978, and numerical phase diagrams). New, as far as we know, are the lower bounds over all planar states and the proofs of the comparison.
- Reviewers, all of them AI systems, checked parts of the work; Section 5.6 of the paper says what each of them did. The extension of Theorem B to states without period (Lemma 3.4) was proved by one of them for t < 0, extended to all t by the writer, and checked in this form by the last reviewer. No human specialist has reviewed this work.

## How to verify

Python 3.10 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper           # reference logs against the paper
    sh programs/verify_all.sh python3 cells second    # Theorem B: all certificates and crystals, less than one minute
    sh programs/verify_all.sh python3                 # everything; see programs/README.md for times and single parts

The programs prove the finite part: the pointwise inequalities at the 31 corners of the first kind, the 25 polynomial identities and matrices of the second kind, the energies and symmetries of the 36 crystals, and the comparison. The rest of the proof is in the text and has to be read.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
