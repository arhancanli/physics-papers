# Long chains separate at weak repulsion: a demixing theorem for dense lattice packings of chains

| file | content |
|---|---|
| `long-chains-demix.pdf`, `long-chains-demix.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | two small test programs, one simulation, `run_all.sh` |
| `logs/` | output of these programs from our run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## What the paper proves

The cubic lattice is completely filled by chains of N sites of two kinds. Each contact between chains of different kinds costs chi (energy divided by temperature). The kinds mix if there is one
state only, in which every chain is of either kind with probability 1/2; they separate if there are an A-rich and a B-rich state.

| packing | mixing | separation |
|---|---|---|
| every packing, fixed or rearranging itself | chi (2N+1) < 1 | chi >= (2 ln N + 20.4)/N^(2/3), N >= 1000 |
| flexible chains that advance along a fixed diagonal; straight rods in any mixture of directions | chi (2N+1) < 1 | chi >= (5 ln N + 28.2)/N, N >= 150 |
| parallel rods | chi (2N+1) < 1 | chi > 2.198/N |
| compact cubes | chi < 0.405/N^(2/3) | chi > 0.882/N^(2/3) |

So the critical repulsion tends to zero as the chains grow, uniformly over all dense packings, and the power 2/3 is the right one for the class of all packings. The composition jumps at equal chemical
potentials. Isolated vacant sites are allowed, with constants about twice as large. chi (2N+1) = 1 is the critical value of the theory of Flory and Huggins (1942) for chains with the largest possible number of contacts (neighbours along the chain are not counted as contacts).

## Limits

- The order 1/N for flexible coils without a preferred direction, the case of polymer melts, is NOT proved. For them only the general bound with N^(2/3) holds.
- No solvent except isolated vacant sites. Both kinds have the same shapes and the same length.
- Nothing is shown about droplets, interfaces, the critical point itself, or the time a mixture needs to separate.
- It is not proved that the critical repulsion decreases whenever N grows by one.
- The constants are not good: at N = 1000 the bounds for mixing and for separation in every packing are a factor 700 apart.
- We found no earlier theorem of this kind; we may have missed one.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS                  # or: sha256sum -c SHA256SUMS
    sh programs/run_all.sh python3 out           # a few seconds
    sh programs/run_all.sh python3 out colours   # with the simulation of Table 2: about five minutes, a C compiler

Python 3.9 or newer, no packages. `check_lemmas.py` tries to refute the combinatorial lemmas on small examples, `check_constants.py` compares the closed formulas with the
choice of constants in the proof. The last line of a good run is `ALL PROGRAMS GAVE THE EXPECTED RESULT`. `colours.c` estimates critical values in small periodic boxes in floating point; this is an
illustration and no part of a proof. The proofs are on paper only. The paper was compiled with `tectonic long-chains-demix.tex`.
