# Which open shells are deformed? Mean-field shapes and rotational levels of a model nucleus with one pair attraction

Paper: `deformed-nuclei-from-one-attraction.pdf` (source `deformed-nuclei-from-one-attraction.tex`), 30 December 2026.

This is a model, not real nuclei: A fermions of four species (two spins, two isospins) with one smooth pair attraction, in part of the results with a share M of exchange force. **Missing:** repulsive core, spin-orbit, tensor and Coulomb force.

**Results (oscillator well, weak coupling, Hartree-Fock).** The attraction is a Gauss function; most statements hold for every mixture of Gauss functions.
1. p shell, pure attraction, A = 5 to 15: no minimiser has a round density. A = 8 tends to a cigar, A = 12 to a disc; A = 4 and 16 are round.
2. Any shell: in the limit of zero coupling two to four nucleons, or holes, share one real orbital. So they are deformed in every odd oscillator shell.
3. sd shell: with a pure attraction A = 17 to 20 tend to a ROUND state for every range, as the coupling goes to zero. A = 18, 19, 20 become cigars above a critical exchange share, given by an exact formula (0.46 for A = 20 if the range equals the oscillator length). With a pure attraction no minimiser is round for A = 24 to 38.
4. A numerical table (floating point) of the shapes in the sd shell. For M = 0.6 and a range equal to the oscillator length it shows shapes on the side of the cigar for A = 18 to 27 and on the side of the disc for A = 28 to 38; the observed excess of prolate nuclei is NOT explained.

**Full many-body problem, strong coupling, no well.** A = 8 and 12: levels 0, 2, 4 at 0 : 6 : 20 and quadrupole moments of the 2+ state of opposite sign. This is Simon's strong-coupling theorem (1983) evaluated with known p-shell algebra. The ratio 10/3 holds for any scalar pair force in the p shell; it is no evidence of rotation. The limit is a collapsed cluster, and its trend from A = 8 to 12 (2/3) is opposite to the measured one (1.47).

**Not decided:** A = 21, 22, 23 only by a floating-point search, A = 39 open, nothing proved for 21 <= A <= 35 with an exchange force; the coupling below which the mean-field theorems hold is not explicit.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing here is verified in a proof assistant.

## How to run the programs (this does not verify the proofs)

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs     # compares the stored logs with the numbers in the paper (seconds)
    sh programs/verify.sh python3          # runs everything again (about three minutes, less than 200 MB)

The last line must be `RESULT ALL PASSED`. Four controls must fail inside the script: forces exchanged, exchange field of the core with the wrong sign, repulsion instead of attraction, the round p_1/2 state overlooked. The programs refuse to start on a busy computer; see `guard.py`.

| file | content |
|---|---|
| `programs/pshell.py` | fractions: pair identity of the p shell, levels with spin and isospin, moments, cubic invariant, Hartree-Fock functional |
| `programs/second_route.py` | the same numbers in another way (floating point): relative motion, Young diagrams, oscillator sums |
| `programs/one_nucleon_exact.py`, `one_nucleon.py` | A = 5 and 15: positivity with fractions; numerical evaluation |
| `programs/sd_exact.py` | fractions: sd shell, critical exchange share, no round state for 8 to 20 nucleons |
| `programs/shapes.py` | floating point: best determinants for 1 to 23 nucleons in the sd shell |
| `programs/higher_shells.py` | floating point: best common orbital in the shells 1 to 6 |
| `programs/weak_well.py` | ball arithmetic: explicit strengths for A = 8 and 12 |
| `programs/strong_limit.py`, `neon.py` | floating point: a small cluster without a well; ratios for A = 20 |
| `programs/figure.py` | draws `figure.pdf` |
| `programs/run_all.sh`, `compare.py`, `verify.sh` | all runs, comparison with the paper, controls |
| `programs/logs` | stored outputs |

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
