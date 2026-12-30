# Stern-Gerlach splitting of a beam of hydrogen atoms by an explicit current loop, with proved error bounds

Paper: `stern-gerlach-current-loop.pdf` (source `stern-gerlach-current-loop.tex`), 30 December 2026.

A beam of atoms splits in an inhomogeneous magnetic field (Stern and Gerlach 1922, silver; Phipps and Taylor 1927, hydrogen). The usual explanation is about a point with a spin 1/2. The paper proves the splitting for an atom made of an electron and a proton with their Coulomb force, in the static field of an explicit magnet that satisfies div B = 0 everywhere and curl B = 0 outside its wires, entrance region included. No limit is taken: all constants are computed.

**Results.** The magnet is a closed rectangular current loop (2.8 mm x 45 mm); the unpolarised atoms come from field-free infinity in collimated Gaussian packets (an assumption on the beam: 0.5 to 0.6 micrometres for hydrogen, 0.18 for silver; the slits are not modelled).
1. Hydrogen, every single speed from 3000 to 8000 m/s: at the time at which the undisturbed centre reaches the plate, the atom is found with probability at least 0.71 in the ground state and near one of the classical end points; those for the two directions of the electron spin lie on the two sides of the strip that contains all undisturbed centres.
2. Whole thermal beams, all other speeds counted as lost: at least 0.642 (hydrogen, 663 K) and 0.771 (silver 107 as a point body, 1323 K) of all atoms are found in the two spots.
3. In weak fields the hyperfine coupling gives three spots with weights 1/4, 1/2, 1/4; this is proved for a class of fields, not for a computed magnet.

**What is old.** The mechanism is known since the 1920s. A rigorous semiclassical theorem that treats a simple Stern-Gerlach model by name is due to Gat, Lein and Teufel (2013). Section 1.6 of the paper compares the statements.

**Not covered.** Silver as an atom with 47 electrons (it is a point body here); the contact term of the hyperfine coupling (a constant matrix is put in by hand); slits as walls, collisions, the plate; the quantised radiation field; the apparatus of 1922 and 1927. The loop is a mathematical magnet with the size and gradient of real ones, not a design: 16 kA in wires of 2.4 mm diameter, 3500 A per square millimetre. Section 1.4 of the paper gives the list.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant. Section 1.8 of the paper says what was checked, which errors were found, and what was read of the sources.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about ten minutes, up to 300 MB, C++17 compiler)

The last line must be `RESULT ALL PASSED`. Three controls must fail inside the script: the outputs for hydrogen and silver exchanged, a magnet with a zero of the field on the path accepted as certified, and the field formula with the wrong sign in front of the loop. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/loop1.py` | program 1: field, paths and error bounds for the loop, interval arithmetic on arrays |
| `programs/loop2.cpp` | program 2: the same numbers, written separately, no code shared |
| `programs/field_check.py` | the field of both programs against a direct Biot-Savart sum, before, at and behind the front conductor |
| `programs/class_fields.py` | Theorem C and Section 6: classes of fields with assumed bounds |
| `programs/tests.py`, `jets.py` | tests in floating point: structure numbers, radial lemma, a packet on a grid |
| `programs/figure.py` | draws `figure.pdf` from the stored logs |
| `programs/run_all.sh`, `check.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
