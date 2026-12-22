# Linear stability of pipe flow for all modes in an explicit range of Reynolds numbers

Author: Arhan Canli

This folder contains a paper and the programs and data of the computer-assisted proof in it.

**Result.** All eigenvalues of linearised Hagen-Poiseuille pipe flow have negative real part for Re up to 3000, for every azimuthal
wavenumber and every real axial wavenumber. Re is mean speed times diameter over kinematic viscosity (the same number as centreline speed times
radius over viscosity).

**What it does not say.** This is linear stability only. Nothing is shown about disturbances of finite size, transition or turbulence, which in
experiments is sustained from about Re = 2040. Nothing new is shown for larger Re. No human specialist has reviewed the proof.

## Contents
- `pipe-flow-linear-stability.pdf`, `.tex`: the paper.
- `programs/`: programs, certificates and reference logs; see `programs/README.md`.
- `SHA256SUMS`: checksums of all files.
- `LICENSE`: CC BY 4.0.

## Checking the proof
Read Sections 4 to 7 of the paper: they reduce the statement to finitely many finite matrices, and no program checks this part. Then run

    cd programs
    python3 -m pip install -r requirements.txt
    ./verify_all.sh 8          # number of parallel jobs

The programs read the stored matrices and prove the matrix inequalities. About one hour on one core, less with more jobs. The last lines should be
those of `programs/reference_logs/assemble.log` and `cover2.log`.

## Programs and data
https://github.com/arhancanli/physics-papers

## Use of AI tools
The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
