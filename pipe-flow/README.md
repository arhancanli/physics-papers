# Linear stability of pipe flow for all modes in an explicit range of Reynolds numbers

Author: Arhan Canli

Version 4, 23 December 2026 (version 1: 22 December 2026). This folder contains a paper and the programs and data of the computer-assisted proofs in it.

**Results.** Hagen-Poiseuille flow in a circular pipe, linearised. Re is mean speed times diameter over kinematic viscosity (the same number as centreline speed times
radius over viscosity); alpha is the axial wavenumber, measured per pipe radius.

1. All eigenvalues have negative real part for Re up to 3000, for every azimuthal wavenumber and every real alpha (version 1).
2. Computer-assisted proof: no growing or neutral linear mode with |alpha| <= 1 and |alpha| Re <= 10^4, at any Reynolds number (new in version 2). Together with the
   theorem for Re <= 3000 this covers every mode with |alpha| Re <= 3000.

**What it does not say.** This is linear stability only. Nothing is shown about disturbances of finite size, transition or turbulence, which in
experiments is sustained from about Re = 2040. The second result is about waves of a certain length, not about a pipe: a periodic pipe of any fixed length also has
shorter waves, and at Re > 3000 some of them are not covered.

**A stronger claim by others.** J. Chandler (preprint, 20 December 2026, doi 10.5281/zenodo.25445398) states linear stability at every Reynolds number. We learned of it after version 2 and have not checked it.
If it is right, it contains the statements above; this paper is then a separate proof, by another method, for explicit ranges.

**Disturbances of every size.** D. Goel (preprint, 23 December 2026, doi 10.5281/zenodo.25547909) states that they decay up to a Reynolds number strictly above the
energy limit, which is about 81.5. We have read the abstract only.

**What our theorems do not cover:** Re > 3000 with min(1, 10^4/Re) < |alpha| < 2 pi/(c_0 Re - 1), where c_0 is the constant of Chen, Wei and Zhang
(arXiv:1910.14245), which is not explicit; there is no upper limit for |alpha| while c_0 Re <= 1. No human specialist has reviewed the proofs.

## Contents
- `pipe-flow-linear-stability.pdf`, `.tex`: the paper. The last sections list the changes in versions 2, 3 and 4.
- `programs/`: programs, certificates and reference logs; see `programs/README.md`.
- `SHA256SUMS`: checksums of all files.
- `LICENSE`: CC BY 4.0.

## Checking the proofs
Read Sections 4 to 7 of the paper for the first result and Section 9 for the second: they reduce the statements to finitely many finite matrices, and no program checks
this part. Then run

    cd programs
    python3 -m pip install -r requirements.txt
    ./verify_all.sh 8          # number of parallel jobs
    ./verify_all.sh 8 long     # only the second result, about twenty minutes on one core

The programs read the stored matrices and prove the matrix inequalities. About one hour and twenty minutes on one core, less with more jobs. The last lines should be
those of `programs/reference_logs/`: `assemble.log`, `cover2.log`, `long_assemble.log` and `long_cover2.log`.

## Programs and data
https://github.com/arhancanli/physics-papers

## Use of AI tools
The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
