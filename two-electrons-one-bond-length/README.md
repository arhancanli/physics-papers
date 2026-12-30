# Two electrons, two protons, one bond length

A computer-assisted proof that the ground-state energy curve of the hydrogen molecule with fixed protons has exactly one minimum

Arhan Canli, 30 December 2026

Two protons held fixed, two electrons with their full repulsion, no relativistic effects, ground state (spin singlet). Computer-assisted.

| file | content |
|---|---|
| `two-electrons-one-bond-length.pdf`, `two-electrons-one-bond-length.tex` | the paper and its source |
| `programs/` | the programs (A and B), the controls, the data |
| `logs/` | the logs of all runs |
| `verify.sh` | repeats the runs and checks that the intervals join |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/two-electrons-one-bond-length

The proofs and programs were made by AI systems; no human specialist has checked them.

## The question

The hydrogen molecule consists of two protons and two electrons. Hold the protons at a distance R and take the lowest energy E(R) of the
electrons, with their full mutual repulsion and with the repulsion 1/R of the protons. The bond length is the distance at which E has its
minimum. The curve has been computed since 1927. Computed points alone do not exclude a second minimum or a barrier between them or far outside.

## What the paper proves

Units: lengths in Bohr radii (0.529177 angstrom), energies in hartree (27.2114 eV). Two separate atoms have the energy -1.

There is exactly one distance R_e with E'(R_e) = 0. E falls strictly on (0, R_e) and rises strictly on (R_e, infinity).
In other units: R_e lies between 0.70 and 0.81 angstrom, and the binding energy for fixed protons is about 4.75 eV.
Moreover 1.328 < R_e < 1.516 and 0.174449 <= -1 - E(R_e) <= 0.174621 (these ends are those of program A; program B alone gives 1.3398 < R_e < 1.5176 and at most 0.1779).

| range of R | how | program A | program B |
|---|---|---|---|
| 0 to 2.71875 | two-sided bounds at 43 distances; from these to all distances by concavity | certified | certified |
| 2.7 to 14.05 | an inequality for the slope with a quadratic error, ten families of trial functions | certified | certified |
| 14 to infinity | the same inequality with an explicit function; all constants decrease with R | certified | certified |

"Certified" means: every rounding and truncation error is enclosed. A and B are written separately and share the mathematics of the paper, the trial functions and the arithmetic library.
So every region is certified by two programs.

## What is not shown

- The protons are held fixed: no vibration, no rotation. No relativistic effects. No other molecule.
- Only the ground state is treated, a spin singlet. "No barrier" is a statement about this state; two atoms with parallel spins have another curve.
- The numbers are not new; computations have many more digits. What is added is the proof of the shape. The interval for R_e is wide.
- That E'(R) > 0 for all sufficiently large R was proved by Anapolitanos, Lewin and Roth (arXiv 1902.06683); the distance 14 is added here.
- That E(R) tends to -1 like -C/R^6 is also contained, machine-checked, in the public Lean library https://github.com/hyllios/lean_dft (folder QM/Dispersion,
  12 December 2026), without an explicit distance and without a statement on the slope. Other earlier works are named in Section 1.6 of the paper.
- In a limited search up to 30 December 2026 we found no earlier proof of exactly one minimum; this does not show that none exists.
- The case of one electron is treated in a companion paper: https://github.com/arhancanli/physics-papers/tree/main/one-electron-one-bond-length

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # about fifteen minutes, one thread, below 300 MB; repeats a small part of the integrals
    sh verify.sh full                         # six to eight hours (estimate), below 700 MB: all integrals

`PY=/path/to/python3` selects the interpreter. Expected last line: `ALL PARTS OK`.
The short run repeats one distance and a part of one matrix; the other integrals are taken from `logs/` and `programs/data/`.
The 180 long runs of `engine_R.py` are not repeated by `verify.sh`, also not by `full` (44 hours of processor time in total); the last line of each is in `logs/b_nodes.log`.
Five of them end with the word WIDE instead of OK: for the outer five of the ten intervals the integrals for the second level (option `-ion`) have a radius above the mark
1e-13 (relative to the norm) that the program was given; the largest is 1.3e-10. This is a remark on accuracy, not a failed proof: the balls contain the exact values,
`mid_R.py` uses them with their full radii, and the number whose sign is needed is more than 1e11 times larger than its radius.
Running the programs rewrites the logs; times in them change the checksums.

| program | what it does | paper |
|---|---|---|
| `h2_engine_A.py`, `h2_one.py`; `h2_engine_B.py` | certified integrals: upper and lower bounds at 43 distances, second level at 6 | Sections 3, 4 |
| `h2_levels_A.py`, `h2p_grid_A.py`, `h2p_mid_A.py`; `h2_levels_B.py`, `h2p_B.py` | counts of levels of the one-electron ion | Section 3 |
| `h2_signs_A.py`; `h2_signs_B.py` | from the 43 distances to all distances up to 2.71875 | Section 5 |
| `gap_A.py`, `large_A.py`; `gap_B.py`, `large_B.py` | all distances from 14 on | Section 7 |
| `large_B_test.py` | compares the cell bounds of `large_B.py` with a direct quadrature (no proof value) | Section 7 |
| `engine_M.py`, `mid_A.py`, `matrix_check.py` | certified matrices of the ten families; the sign of the slope on [2.7, 14.05] | Section 8 |
| `levels_mid_B.py` | level counts on [2.7, 14.1] | Section 8 |
| `engine_N.py`, `engine_R.py`, `mid_R.py`, `compare_AB.py` | certified integrals at 170 distances, exact polynomials in R, sign of the slope, comparison with A | Section 8 |
| `controls.py` | false statements that must be rejected | Section 9 |
| `summary.py` | reads the logs, A and B separately | Section 9 |
