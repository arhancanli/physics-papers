# Flory's value becomes exact for long ideal chains

| file | content |
|---|---|
| `flory-critical-point.pdf`, `flory-critical-point.tex` | the paper (version 1, 24 December 2026) and its source |
| `programs/` | one test program, two simulations, one program that prints the tables, `run_all.sh` |
| `logs/` | output of these programs from our run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. The proofs, the programs and the text were made by AI systems; no human specialist has checked them.

## What the paper proves

The model: *ideal coils*, that is, random walks of N sites on the cubic lattice. They may pass through each other and through themselves. There are two kinds of coils, and every contact between coils of
different kinds costs a small energy. In the units of Flory and Huggins (1942) the repulsion per monomer is chi_F, and their theory puts the critical point at chi_F N = 2. rho is the number of monomers per site.

| model | mixing | separation |
|---|---|---|
| coils frozen in space, kinds in equilibrium | chi_F N < 2, for every N and almost every realisation | chi_F N >= 2 + C (rho N^(1/2))^(-1/11), if N and rho N^(1/2) are large |
| positions, shapes and numbers react to the repulsion (fixed activity) | critical value of chi_F N tends to 2 as N grows, without a rate | the same |

- For frozen coils the compositions of the two separated liquids converge to the curve of Flory and Huggins.
- If contacts between frozen coils become permanent links at random, an infinite network (a gel) appears, for long coils, when a chain has one link on average, as in the theory of Flory (1941) and Stockmayer (1944), and the share of chains in it converges to the solution of g = 1 - exp(-mu g).

## Limits

- The coils are phantoms. Real chains exclude each other. That chains in a dense melt nevertheless look like ideal coils is a hypothesis of Flory; it is built into the model and not proved.
  For chains that exclude each other the order 1/N of the critical repulsion remains open (see the folder `long-chains-demix` for what is proved there).
- No solvent, equal lengths, a compressible liquid, three dimensions.
- The constant C is not computed, and the exponent 1/11 is not sharp; the simulations suggest a correction of order 1/(rho N^(1/2)).
- For reacting coils: no rate, no convergence of the compositions, and it is not excluded that one state and several states alternate inside a window around 2 whose width tends to zero.
- We found no earlier theorem of this kind; we may have missed one.

## How to run the programs (this does not verify the proofs)

    shasum -a 256 -c SHA256SUMS                    # or: sha256sum -c SHA256SUMS
    sh programs/run_all.sh python3 out             # a few seconds
    sh programs/run_all.sh python3 out simulate    # repeats the simulations: about half an hour, a C compiler, less than 100 MB of memory

Python 3.9 or newer, no packages. `check_lemmas.py` tries to refute the finite statements of the paper on small examples. `frozen.c` and `reacting.c` estimate critical values in small periodic boxes in
floating point; `tables.py` prints the numbers of Tables 1 and 2 from their output. The simulations are an illustration and no part of a proof. The proofs are on paper only.
The last line of a good run is `ALL PROGRAMS GAVE THE EXPECTED RESULT`. The paper was compiled with `tectonic flory-critical-point.tex`.
