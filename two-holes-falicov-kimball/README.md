# Two holes bind in the Falicov-Kimball limit of the Hubbard model on the square lattice: a computer-assisted proof for 7 <= U <= 50

Arhan Canli. Version 1, 24 December 2026; folder updated 30 December 2026 (one missing line `#include <string>` added in `programs/second.cpp`, without which g++ on Linux did not compile it; paper, theorem, certificate and tables unchanged). Paper, programs and tables: https://github.com/arhancanli/physics-papers

| file | content |
|---|---|
| `two-holes-falicov-kimball.pdf`, `two-holes-falicov-kimball.tex` | the paper and its source |
| `programs/` | the certificate (program 1), the second program, tests, `verify.sh`, `requirements.txt` |
| `tables/` | `G.txt` (largest eigenvalue for a given number of bonds), `T.txt` (lines for more than 40 bonds), `T.in` (input for it); units 1e-12 |
| `logs/` | reference outputs, see below |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

**Limits.** One of the two kinds of electrons does not move at all, and only the total number of particles is prescribed. Nothing is proved for equal hopping, for a density of holes or for positive temperature.

**Status.** AI systems made the proofs, the programs and the internal checks. No human specialist has checked them, and nothing is formalised in a proof assistant. The programs compute the finite tables; they do not check the proofs on paper.

## What the paper states

The model: square lattice, torus of even side L. Light particles hop with amplitude 1, heavy particles are at rest, and a light and a heavy particle on the same site repel each other with strength U. Nothing else interacts. This is the Hubbard model with one immobile kind of electron.
E_n is the lowest energy with n particles fewer than sites. The numbers of light and of heavy particles are free, only their sum is given.

For every U in [7,50] and every even L >= 2U+20: 2 E_1 - E_2 - E_0 >= b(U), independent of L.

| U in | [7, 7.1] | [7.1, 7.2] | [7.2, 7.4] | [7.4, 9] | [9, 10] | [10, 14] | [14, 50] |
|---|---|---|---|---|---|---|---|
| b(U) | 0.01 | 0.03 | 0.05 | 0.08 | 0.10 | 0.16 | 0.10 |

For 7.4 <= U <= 50 and 3 <= n <= 8: n E_1 - E_n - (n-1) E_0 >= n (b(U)/2 + 0.01), so n holes have less energy together than n single holes. This does not say that one patch is better than several pairs.

## What it means, and limits

- A hole is a patch from which 2 to 6 heavy particles are missing, so that light particles can move in it. Two holes save energy by sharing one patch.
- This is the onset of segregation of light and heavy particles, not the formation of pairs. In a numerical search eight holes in one patch have less energy per hole than two, and two pairs attract each other.
- Segregation at positive hole density and large U is a theorem of Freericks, Lieb and Ueltschi (2002). The gathering of holes near half filling was seen numerically by Lemanski, Freericks and Banach (2002, 2004).
- D. Goel proved that this segregation persists at low positive temperature, away from half filling (24 December 2026, doi:10.5281/zenodo.25604179).
- Equal hopping of both kinds is not treated. There, binding of two holes was proved by D. Goel for every sufficiently large U, without a value (version 1: 20 December, version 6: 23 December 2026, doi:10.5281/zenodo.25442552), and by C. Kremer on an infinite strip of rings of four sites at U/t = 3/2 (12 December 2026, doi:10.5281/zenodo.25124466).
- For a small hopping t_d of the heavy particles the paper has only the bound b(U) - 4 t_d L^2, which is empty in a large volume. A bound that is uniform in the volume is stated as an open problem.

These sentences would be wrong or are not proved here: "holes pair in the Hubbard model"; "two holes bind at U = 8 for equal hopping"; "a density of holes separates for every U in [7,50]".

## Running the programs again

Python 3.10 or newer with numpy and python-flint, and a C++17 compiler (clang++ or g++). In this folder:

    shasum -a 256 -c SHA256SUMS                     # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh quick python3 c++         # about 5 minutes; last line: ALL RUNS PASSED (quick)
    sh programs/verify.sh full python3 c++          # about 2 to 3 hours on one core; last line: ALL RUNS PASSED (full)

Memory: about 100 MB. Only `full` repeats all computations that the proof uses (stages `tables`, `certificate` and `more`) and all checks. Single stages: `tables`, `certificate`, `more`, `second`, `controls`, `tests`, `search`; single lines: `sh programs/verify.sh range 5 python3 c++` for line 5 of `programs/ranges.txt`, and `value` in the same way for `programs/second_values.txt`. Results go to `programs/out/`.

| program | role |
|---|---|
| `shapes.cpp` | tables `G.txt` and `T.txt`: largest eigenvalues of monotone bond sets (Section 6), certified in integers |
| `clusters.cpp` | complete list of the clusters that need a separate check (Section 7), integers |
| `certificate.py` | the certificate for intervals of U and all tori (Sections 7 to 9), ball arithmetic |
| `more.py` | three to eight holes (Section 10), ball arithmetic; reads the logs of `certificate.py` |
| `second.cpp`, `second.py` | program 2, separately written, single values of U (Section 9.6) |
| `tests.py` | attempts to refute single steps by direct diagonalisation; floating point, no part of the proof |
| `many.py` | search for one to eight holes (Section 10); floating point, no bounds |
| `verify.sh` | runs everything and checks the last lines |

The proof on paper uses the output of `shapes.cpp`, `clusters.cpp`, `certificate.py` and `more.py`. Program 2 is a check: its table of G is in double precision.

Controls that must be refused: a surplus that is too large (both programs); an upper bound for two holes that is raised by 0.1; half the constant c; the level bound without the gain from the heavy neighbours; a damaged table G.

Logs. Every stage of `full` was run stage by stage on a laptop (macOS, ARM processor) and ended without a failure; the outputs are in `logs/`. `full` was not carried out as one single run without interruption.
`certificate_A_B.log`: the intervals of U in [A,B]; `more_A_B.log`: three to eight holes; `second_U.log`: program 2;
`shapes_G.log`, `shapes_T.log`: the tables; `control_*.log`: the controls, which end with FAIL, as they must; `tests.log`, `many.log`, `search_two_holes.log` (Figure 2): floating point, no part of the proof. The folder `logs/linux`, if present, holds the outputs of the same programs on a Linux machine with another processor.

The paper compiles with `tectonic two-holes-falicov-kimball.tex` or any recent LaTeX.

## Licence and use of AI

CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
