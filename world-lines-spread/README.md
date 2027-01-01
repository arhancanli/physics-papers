# World lines in the ground state of three-dimensional lattice bosons spread like walks at every density

Arhan Canli. Version 1, January 2027.

| file | content |
|---|---|
| `world-lines-spread.pdf`, `world-lines-spread.tex` | the paper and its source |
| `programs/` | `world_lines_check.py`, `second_check.py` (the table by another method), `verify.sh`, `requirements.txt`, logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

Hard-core bosons on the cubic lattice with a nearest neighbour interaction 2D > -2, periodic box of side L, ground state at a density that stays away
from 0 and 1. The ground state is read as a stationary motion of N labelled lines in imaginary time.

1. The displacement of one labelled line in time t hits a given site with probability at most C (t^(-3/2) + L^(-3)). C depends on D and on the
   distance of the density from 0 and 1, not on L.
2. Its mean square lies between c t and 6 t for t_0 <= t <= L^2. The upper bound holds for every D, every density and every t.

## What it does not prove

- Nothing about superfluidity, off-diagonal order or density waves. The theorem also holds where a crystal is expected: labels wander through it.
  For crystals this picture is known: D. Ueltschi argued it, without proof, in Phys. Rev. Lett. 97, 170601 (2006).
- Nothing about a density that goes to 0 or 1 when L grows (for example a fixed number of particles), nor about D <= -1.
- The constants are not computed. In a 4 x 4 box at half filling with D = 3, 92 per cent of the lines still have displacement 0 at time 8.
- The proof is on paper. The programs test two of its elementary statements in small boxes, not the theorem for large L.

The proofs in this paper were made by AI systems; no human specialist has checked them.

## How to check

`sh programs/verify.sh` (Python 3 with numpy and scipy, a few minutes, below 300 MB). The variable PYTHON selects another interpreter:
`PYTHON=/path/to/python3 sh programs/verify.sh`. It compares the checksums, runs both programs and
compares the results with the reference log. The first program contains two controls that must behave differently: a ring, on which lines cannot change
places, and D = -1, at which the energy gap used in Lemma 3.1 is zero.
