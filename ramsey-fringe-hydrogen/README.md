# Ramsey's separated fields for a flying hydrogen atom: the centre of the fringe with an explicit error

Paper: `ramsey-fringe-hydrogen.pdf` (source `ramsey-fringe-hydrogen.tex`), 30 December 2026.

A hydrogen atom, an electron and a proton with their Coulomb force, flies as a quantum mechanical wave packet through two short microwave zones in a weak static field (Ramsey's method of separated oscillatory fields). The paper proves, in non-relativistic quantum mechanics with classical fields and with all constants computed, an upper bound for the distance between the centre of the fringe and the frequency of the atom plus the quadratic Zeeman shift.

**What "centre of the fringe" means here.** The middle between two frequencies near half height, 500 Hz apart, at which the transition probability is the same. Nothing is claimed about the maximum of the fringe.

**Not contained, and partly larger than the bound.** Time dilation (5.6e-12 of the frequency at 1000 m/s, about seven times larger than the bound 8.2e-13); a phase difference between the zones (1e-5 rad gives 1.1e-12), a running part of the field, a drive whose amplitude depends on the frequency; walls, collisions, black-body radiation, the quantised field; imperfect preparation and detection. The hyperfine coupling is put in by hand as a constant matrix. So this is not a statement on the accuracy of a real clock.

**Results.**
1. Evenness (Theorem A). In the rotating wave approximation, time reversal makes the fringe an exactly even function of the detuning on every classical path. No symmetry of the apparatus is used; what is needed is that both oscillating fields are real in one rotating frame.
2. Hydrogen beam (Theorem B): speeds 0.9 to 1.1 km/s, zones 1 m apart, static field 0.2 microtesla, uniform to 1 nanotesla, packets 0.1 mm wide within 1 mm of the axis. The transition probability follows Ramsey's formula up to 0.0116 + 0.0613 |detuning|/(half width), that is 0.073 at half height, and the centre is the hyperfine frequency plus the quadratic Zeeman shift up to 8.2e-13 of the frequency (1.2 mHz; the fringe is 500 Hz wide). Six other beams are in Table 1.

**What is old.** The fringe (Ramsey 1950), the single shifts (Bloch and Siegert 1940, Shirley 1963 and others), explicit bounds for the rotating wave approximation, and the idea behind the evenness. New, as far as we found, is one theorem with constants for the Coulomb atom as a wave packet. Section 1.4 of the paper says which of the older papers we could not read in full; the closest two of them (Ramsey 1958, Kokorowski et al. 1998) are among these.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Two further AI systems read the proofs. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about six minutes, less than 300 MB, C++ compiler)

The last line must be `RESULT ALL PASSED`. Three controls must fail inside the script: two beams exchanged, a start that is not a clock state reported as even, and the recoil term with the wrong sign. If one of them passes, the script reports an error. The programs refuse to start on a busy computer (load of 48 or more, or less than 40 per cent free memory on macOS); see `guard.py`. `run_all.sh` then waits and starts the program again.

| file | content |
|---|---|
| `programs/bound_mp.py` | program 1: all constants of Theorem B and Table 1, interval arithmetic (mpmath) |
| `programs/bound_arb.py` | program 2: the same numbers in ball arithmetic (Arb); other code and library, the same formulas of the paper |
| `programs/controls.py` | floating point: evenness, what breaks it, sizes of the shifts |
| `programs/motion.py` | floating point: motion as quantum mechanics against the first-order term of Section 6 |
| `programs/check.py` | floating point: algebra, field, derivatives, slope, a separate evaluation of the error |
| `programs/fullfield.cpp` | floating point: the full oscillating field, cycle by cycle |
| `programs/figure.py` | draws `figure.pdf` from the stored logs |
| `programs/run_all.sh`, `compare.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
