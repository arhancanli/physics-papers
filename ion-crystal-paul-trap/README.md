# Two classical ions in an ideal linear Paul trap: explicit stability times of the crystal

Paper: `ion-crystal-paul-trap.pdf` (source `ion-crystal-paul-trap.tex`), 30 December 2026.

Two equal ions rest on the axis of a linear Paul trap: the smallest ion crystal. The confining field oscillates, so the energy is not conserved. The paper proves, for the classical motion with the exact Coulomb force in the ideal field, how long the ions stay near the crystal at least, uniformly for all traps with 0.1 <= q <= 0.4, 0.0125 q^2 <= a_z <= 0.1 q^2 and a radial asymmetry of up to about nine per cent.

**Results.**
1. Long times (Theorem A). If the distance vector is displaced by at most one per cent of the ion distance, in any direction, at any phase of the field, and released at rest, it stays within twelve per cent of the ion distance from the crystal for at least 9.1e9 periods of the field for q <= 0.2 (5.0 minutes at 30 MHz), and for at least 6.6e4 periods for q <= 0.4 (2.2 milliseconds). Table 1 has smaller displacements and all starts below a given secular energy; Table 2 says what this energy means for displacements.
2. For ever (Theorem B): only for a set of starts of positive measure, by a KAM theorem that is cited. Proved here is its twist condition, for every trap of the region with a static radial asymmetry, q_z = 0 and a_z <= 0.09 q^2. Not all starts.

**Not contained.** Electric noise, collisions, laser light, stray fields, anharmonic electrodes, quantum mechanics (the secular energy of a stretch vibration with an amplitude of one per cent of the ion distance is only about nine quanta for ytterbium at 1 MHz), more than two ions, hot ions. In a real trap these change the motion far sooner than after the long times above. The result says that the ideal field alone does not drive a cold pair of ions out of the neighbourhood of the crystal within the stated times.

**What is old.** The method: almost conserved polynomials from normal forms with computed bounds, known as effective stability (Giorgilli and others 1989) and from accelerator physics (Warnock and Ruth 1991, Berz and Hoffstaetter 1994). New, as far as we found, are the explicit times and the twist condition for the ion crystal. Section 1.6 of the paper says which older papers we could not read.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # tables again from the stored cell lists, comparison with the paper (about a minute)
    sh programs/verify.sh python3          # everything again (about half an hour with four processes, less than 100 MB each, C++17 compiler)

The last line must be `RESULT ALL PASSED`. Three controls must fail inside the script: a missing box, two exchanged bands, and a time in the paper that is too long. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/floquet_iv.py`, `nfball.cpp` | program A: Floquet data in ball arithmetic (Arb); conserved polynomial, bounds of its change |
| `programs/b_floquet.py`, `b_normal.cpp` | program B: the same quantities, other enclosures, other transformation, other data structure |
| `programs/region.py`, `evaluate.py`, `summary.sh` | boxes that cover the region; exact check of the cover; times (Theorem A, Tables 1 and 2) |
| `programs/twist_region.py`, `check_twist.py` | twist condition by bisection with both programs (Theorem B) |
| `programs/tests.sh`, `floquet.py`, `nf.cpp`, `period_map.cpp`, `compare_j.py`, `test_orbit.py`, `test_rate.py`, `twist_check.py`, `check_starts.py` | tests in floating point, among them the conserved polynomial by another principle (logarithm of the period map) and true orbits |
| `programs/figure.py` | draws `figure.pdf` from the stored cell lists |
| `programs/run_all.sh`, `compare.py`, `verify.sh`, `guard.py` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs (cell lists compressed) |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
