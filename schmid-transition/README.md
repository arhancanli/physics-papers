# The resistively shunted Josephson junction at every Josephson energy: no superconductor above the resistance quantum, no insulator below it

Arhan Canli

| file | content |
|---|---|
| `schmid-transition.pdf`, `schmid-transition.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | small test programs and one simulation; their output in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

The proofs were made by AI systems; no human specialist has checked them.

## What the paper proves

A Josephson junction (Josephson energy E_J, capacitance C) with an ohmic resistor R across it, in the standard model of Caldeira and Leggett:
extended phase, imaginary time, resistor with or without a cut-off. R_Q = h/4e^2 = 6.45 kOhm. Z(i omega) is the impedance at the Matsubara
frequencies. For every E_J > 0 and every C > 0, uniformly in the temperature T below some T_0:

1. R <= R_Q/2: the phase is localised, and Z(i omega) is at most a constant times omega. Superconductor.
2. R >= 2 R_Q: Z(i omega)/R tends to 1, and the phase spreads as without junction. Insulator.
3. R > R_Q: Z(i omega)/R stays above a constant c(R/R_Q) > 0 at every low frequency. Not a superconductor, however large E_J is.
   R < R_Q: the average of Z(i omega)/R over frequencies near any low frequency stays below 1 by a constant. Not an insulator, however small E_J is.
4. So there is a resistance R_c(E_J, C) between R_Q/2 and R_Q such that the phase is localised for R < R_c and not localised for R > R_c.
5. Averages of Re Z over the real frequencies from 0 to Omega (Omega at least a multiple of k_B T/hbar): of order Omega for R <= R_Q/2,
   above a positive constant for R > R_Q, and tending to R for R >= 2 R_Q.

## Limits

- It is not proved that the transition is at R_Q. Between R_Q/2 and 2 R_Q only the wrong phase on each side is excluded.
- Nothing is proved at R = R_Q.
- Nothing is proved for a compact phase (phi and phi + 2 pi the same state). The theorems do not decide the dispute about the experiments.
- Nothing is proved about the resistance at frequency zero and fixed positive temperature, and no pointwise value at a real frequency.
- The constants exist but have no useful size.
- The search for earlier work was made on 24 December 2026 and was limited. No part of the proofs was checked by a proof assistant.

## How to run the programs (this does not verify the proofs)

The proofs use no computer. The programs test single lemmas on small systems in floating point, and simulate the model at a few parameters.

| program | what it does | time |
|---|---|---|
| `check_small_systems.py` | the solvable model against complete enumeration, the comparison lemma on random examples, the duality in discrete time | seconds |
| `check_cells.py` | the lemma on the levels (lowest eigenvalue), the bound and the images in one renormalisation step | seconds |
| `charge_gas.c`, `run_charge_gas.sh` | Monte Carlo simulation behind the table in the last section; an illustration only | about six minutes |

With the argument `control` the two Python programs test false variants, which must be refuted.

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install numpy
    python3 programs/check_small_systems.py           # last line RESULT PASS
    python3 programs/check_small_systems.py control   # last line RESULT PASS
    python3 programs/check_cells.py
    python3 programs/check_cells.py control
    sh programs/run_charge_gas.sh /tmp                # needs a C compiler; last line RESULT DONE
