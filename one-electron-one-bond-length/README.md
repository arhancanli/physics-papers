# One electron, two protons, one bond length

A computer-assisted proof that the ground-state energy curve of the hydrogen molecular ion with fixed protons has exactly one minimum

Arhan Canli

| file | content |
|---|---|
| `one-electron-one-bond-length.pdf`, `one-electron-one-bond-length.tex` | the paper (version 3, 30 December 2026) and its source |
| `programs/` | the two programs (A and B), the controls, a small program for the figure and the tables |
| `logs/` | the logs of all runs |
| `verify.sh` | repeats all runs and checks that the intervals cover all distances |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Home of this folder: https://github.com/arhancanli/physics-papers/tree/main/one-electron-one-bond-length

The proofs and programs were made by AI systems; no human specialist has checked them.

## The question

Two protons and one electron form the simplest molecule, the hydrogen molecular ion H2+. Hold the protons at a distance R and add their
repulsion 1/R to the lowest energy of the electron. The result is a curve W(R). The bond length is the distance at which it has its minimum.
The curve has been computed since 1927, by now to more than a hundred digits. Computed points alone do not exclude a second minimum, or a
barrier, between them or far outside.

## What the paper proves

Units: lengths in Bohr radii (0.529177 angstrom), energies in hartree (27.2114 eV).

There is exactly one distance R_e with W'(R_e) = 0. W falls strictly on (0, R_e) and rises strictly on (R_e, infinity), and W''(R_e) > 0.
Moreover 1.997192 < R_e < 1.997194 and -0.602634619108 < W(R_e) < -0.602634619105. So the binding energy is 0.1026346191.

| range of R | how |
|---|---|
| below 1/2 | by hand |
| 0.43 to 1.926 and 2.1 to 39.05 | bounds at about 300 000 grid points (computed); from the points to all distances between them by a convexity property (by hand) |
| 1.92 to 2.11 | a bound for a second derivative (by hand), evaluated on boxes that cover the range (computed) |
| above 39.0126, up to infinity | an expansion with a bound for the remainder (by hand; its rational coefficients and constants computed exactly) |

## What is not shown

- One electron only. The neutral molecule H2 has two electrons that repel each other. That is a different problem; its curve is not treated here,
  but in our later paper of 30 December 2026 (folder `two-electrons-one-bond-length`).
- The protons are held fixed: no vibration, no rotation. No relativistic effects.
- Nothing is said about excited states.
- The numbers are not new. They were known to many digits. What is added is the proof that there is exactly one minimum.
- We found no earlier proof that there is exactly one minimum, also in a second search on 25 December 2026; a limited search does not show that
  none exists.

## Earlier public works that version 1 did not mention

- https://github.com/litlfred/qou (folder `computations/probes/h2plus`; commit 549e331 of 15 December 2026, pull request 14767, merged on
  20 December 2026) has enclosures of W(R) in exact rational arithmetic at 3563 distances between 0.4 and 31, later 6963, and bounds between
  them from the concavity of R^2 (W(R) - 1/R). This is the step from points to intervals that the paper also uses. From these bounds it derives
  certified vibrational and rotational levels, which are not treated here. We found no statement there on the sign of the slope or on the number of
  minima.
- https://github.com/hyllios/lean_dft (file `QM/Schrodinger/HVZ/HydrogenIonCurve.lean`, dated 12 December 2026) states in Lean that W has a smallest
  value below -1/2 and that every point where W takes it lies between 1 and 5. It does not say that there is only one such point.

We have read the statements and descriptions of both, but have not run or checked their programs and proofs. What the paper adds is the sign of
the slope at every distance, near the minimum and out to infinity, and so the proof that there is exactly one minimum. The concavity itself is
older than all of this (Section 1.5 of the paper).

## A later public work

- L. Eriksson, "The sharp charge for loss of the one-electron molecular well", 29 December 2026, https://airr.science/papers/ARR-2026-60K08M8XMF9S0A7J/,
  after versions 1 and 2 of this paper (25 December 2026): one electron and two equal charges; according to the abstract it counts all stationary points
  for every positive charge, by another method, and so it includes H2+. We have read the abstract and have not checked the proof.

## Changes in version 3 (30 December 2026)

- References added, no theorem changed: the work of L. Eriksson and our later paper on H2 are named (Sections 1.4 and 1.5). Programs, logs and numbers
  are unchanged.

## Changes in version 2 (25 December 2026)

- The two works above are described and cited in Section 1.5 and named in the abstract; Section 1.3 says that the step from points to intervals was
  used before.
- Two references for the concavity were added. One of them, a paper of 1975, was not available to us beyond its title and an excerpt.
- Section 1.4: the sentence on the neutral molecule H2 is more precise.
- Theorems, proofs, programs, logs and numbers are unchanged. Version 1 was public from 25 December 2026, 00:57 UTC.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS               # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh verify.sh                              # PY=/path/to/python3 selects the interpreter; a few minutes, one thread, about 100 MB

Expected last line: `ALL PARTS OK`. Every number that the proof uses is computed with controlled rounding errors (ball arithmetic, intervals
rounded outwards, or exact fractions); ordinary floating point numbers serve only as guesses that are then tested.

| program | what it does | paper |
|---|---|---|
| `a_grid.py`, `b_grid.py` | enclosures of q(R) at grid points, signs of the slope on whole intervals | Sections 4, 5 |
| `a_middle.py`, `b_grid.py mid` | the bound near the minimum | Section 6 |
| `a_large.py`, `b_large.py` | the constants for large distances | Section 7 |
| `controls.py` | false statements that must be rejected; comparison of A and B | Section 9 |
| `curve.py` | floating point values for Figure 1 and Table 4 (not part of the proof) | |
| `summary.py` | reads the logs and checks the covering of (0, infinity), for A and B separately | Section 8 |

A and B share no code, but they share the mathematics of the paper. The programs check numbers; whether these numbers imply the theorem is
the content of the written proof. Running the programs rewrites the logs; times and memory in them change the checksums.
The paper compiles with `tectonic one-electron-one-bond-length.tex` or any recent LaTeX.
