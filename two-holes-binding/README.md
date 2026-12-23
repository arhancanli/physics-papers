# Binding of two holes in the t-J_z model on the square lattice: a computer-assisted proof for J_z/t >= 0.3, uniform in the volume

| file | content |
|---|---|
| `two-holes-tjz.pdf`, `two-holes-tjz.tex` | the paper (version 1) and its source |
| `programs/first/`, `programs/second/` | two sets of programs without common code |
| `programs/grid.txt` | the 15 lower bounds for one hole, as `J*1000:E*10000` (Table 2) |
| `programs/verify.sh` | runs everything, with controls |
| `programs/logs/` | output of an earlier run |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

## What the paper proves

A hole that moves through an antiferromagnet leaves a string of wrong spins. A second hole that follows it puts them right again. The paper proves for the t-J_z model (Ising exchange, t = 1) that this binds two holes. All statements hold on every square torus of even side L >= 40, with bounds that do not depend on L, and compare with the lowest energy of one hole over all spin states.

1. Two holes bind for every J/t >= 0.3; the binding energy is at least 0.2 t at J = 0.5 t.
2. For every J/t >= 0.35 a two-hole state of d_{x^2-y^2} symmetry about a site lies below two separate holes, by at least 0.126 t at J = 0.5 t.
3. For 0.4 <= J/t <= 13 this is still true if a repulsion J/2 between neighbours cancels the attraction of two holes at rest.

## Limits

- Ising exchange. The t-J model and the Hubbard model are not treated.
- Two holes. Nothing is proved about a finite density of holes, superconducting order or positive temperature. Clusters of three or more holes are not excluded.
- The d-wave pair is not claimed to be the lowest pair. The upper bounds are lower for a p-wave state when J/t is below about 1.2.
- Binding in this model was known from numerical and approximate work (Riera and Dagotto 1993 estimated the threshold J/t = 0.18). For the Hubbard model at very large repulsion D. Goel proved binding a few days earlier (doi:10.5281/zenodo.25442552), by a different mechanism.
- The proof uses computer calculations in exact integers. It has not been reviewed by a human specialist.

## How to verify

Python 3.10 or newer with numpy and scipy, and a C++17 compiler (`c++`, `clang++` or `g++`). In this folder:

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    sh verify.sh python3 c++             # a few minutes, about 300 MB; last line: ALL VERIFIED

The script fails if Python or the compiler is missing, if one step does not end as stated, or if a control is not refused. The controls are a false one-hole bound (E = -1.6310 at J = 0.4), a missing grid point, and one-hole bounds lowered by 0.01.

| program | task |
|---|---|
| `first/onehole.cpp`, `second/onehole.py` | lower bound for one hole, Section 3 |
| `first/pair.cpp`, `second/pair.py` | trial states of two holes, Section 4 |
| `first/cover.py`, last part of `second/pair.py` | all values of J, Section 5 |
| `first/signs.py`, `second/torus.py` | tests with ordinary fermions and with ordinary spins |

`python3 second/pair.py table 11` confirms Table 1 on the larger space (about 700 MB, not part of `verify.sh`). `python3 second/pair.py channels` prints the numbers of Table 3 (floating point).

The paper compiles with `tectonic two-holes-tjz.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, version 1, 23 December 2026. Paper and programs: CC BY 4.0, see `LICENSE`.

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
