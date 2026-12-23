# Programs

All numbers are floating-point illustrations. No proof uses them.

| part of `verify_all.sh` | program | content |
|---|---|---|
| `sampling` | `sampling.py` | the constant of the sampling lemma and the lower bound c_* of the Hall conductance |
| `wave`, `large` | `hall_wave.py` | Hall conductance matrix, density and flux threadings from the explicit wave functions |
| `ed` | `hall_ed.py` | the Hall conductance matrix by exact diagonalisation and the Kubo formula, without wave functions |
| `compare` | both | the two programs must print the same eigenvalues |
| `free` | `flux_free.py` | the flux insertion for free fermions with a known answer: an insulator and a filled band |
| `hole` | `hole.c` | the charge missing at one quasi-hole, by Metropolis sampling |
| `controls` | `controls.py`, `hall_ed.py` | cases that must fail: the split 1 + 0, sampling at flux 1/2 and 3/5, a changed hopping amplitude |

`sh verify_all.sh python3` runs all parts, `sh verify_all.sh python3 free` runs one. Every program ends with a line `RESULT ...`. The script compares the output with the files in `reference/`; a difference in the last printed digit gives a note and no failure. Less than 500 MB of memory is needed.
