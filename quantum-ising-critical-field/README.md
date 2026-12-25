# Two-sided rigorous bounds for the critical field of the quantum Ising model on the square and cubic lattices

| file | content |
|---|---|
| `quantum-ising-critical-field.pdf`, `quantum-ising-critical-field.tex` | the paper (version 2) and its source |
| `programs/` | the programs and `verify_all.sh` |
| `logs/` | reference logs of all parts |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

For H = - sum_<ij> Z_i Z_j - g sum_i X_i (Pauli matrices, nearest neighbours) at zero temperature the critical field satisfies

**2.79 < g_c < 3.249 on the square lattice, 5.01 < g_c < 5.39 on the cubic lattice** (computer-assisted, not peer reviewed).

Simulations give 3.0443 and 5.158; these values are not used.

Earlier bounds, public before version 1 of this paper, which missed them (we have not checked the proofs):

| | square lattice | cubic lattice |
|---|---|---|
| L. Eriksson, 21 December 2026, https://airr.science/papers/ARR-2026-2BWCXN1WPD99GA2Q/ | 2.851 < g_c < 3.385 | |
| L. Eriksson, 22 December 2026, https://airr.science/papers/ARR-2026-0S090J33Y19A3TW0/ (every d >= 2) | 2.68547 < g_c <= 3.465 | 5.028 <= g_c <= 5.478 (our floating-point evaluation of the formula; printed there: 4.975 below) |
| this paper | 2.79 < g_c < 3.249 | 5.01 < g_c < 5.39 |

On both lattices Eriksson's lower bound is better than ours and our upper bound is better than Eriksson's. Our intervals are narrower.

- Upper bounds: an exit inequality in continuous imaginary time on clusters of 25 sites; the site just left is cut at the moment of exit.
- Lower bounds: the infrared bound of Dyson, Lieb and Simon, with <X> bounded from above and <ZZ> from below on clusters of 25 sites (Griffiths inequalities).

## Limits

- The value of g_c is not determined. The bounds are 3 to 8 per cent away from the numerical values.
- Quoted, not proved: the Griffiths-Kelly-Sherman and FKG inequalities, and Gaussian domination (Dyson, Lieb, Simon 1978).
- The checks use exact integers, rational numbers and interval arithmetic. The proof still depends on the compiler, the interpreter, the libraries `python-flint` and `mpmath`, and the processor. Nothing is formally verified. No human specialist has read the paper.
- The paper of Driessler, Landau and Perez (1979) could be read only as an abstract; there is no statement on priority.

## Changes

- Version 2, 25 December 2026: references added and corrected; no change of results. Version 1 said that we had found no other valid explicit bounds of this quality; this was wrong. The bounds of L. Eriksson are named and compared.
- Version 1: 23 December 2026.

## How to verify

Needs a C++17 compiler, `python3` with `numpy`, `scipy`, `python-flint` and `mpmath`, and about 1.5 GB of memory for each of the parts `p2a` to `p2d` (less for the others; run them one at a time). Two threads are used.

```
cd programs
PYTHON=python3 bash verify_all.sh                 # all parts, one after the other
PYTHON=python3 bash verify_all.sh build p1 final  # or single parts
```

`PYTHON` and `CXX` choose the interpreter and the compiler, `OUT` the folder for the output (default `out`).

| part | what it does | time |
|---|---|---|
| `sums`, `build` | checksums, compilation with overflow traps | seconds |
| `tests` | lemmas and programs on small systems, by full diagonalisation (not part of the proof) | 30 s |
| `integrals` | two routes for the lattice integrals: Arb, and exp/cos in interval arithmetic | 10 s |
| `p1` | program 1: the four cases with 25 sites, 128-bit integers, then rational arithmetic | 100 s |
| `p2a` | program 2: 5 x 5 square, g = 3.249 | 110 s |
| `p2b` | program 2: cube without two corners, g = 5.39 | 160 s |
| `p2c` | program 2: 5 x 5 square, g = 2.79 | 110 s |
| `p2d` | program 2: octahedron, g = 5.01 | 110 s |
| `final` | the inequalities of Section 6.1 from the logs, rational arithmetic | seconds |
| `table` | the table by cluster size (Section 7), both programs | 100 s |
| `controls` | altered vectors, a missing bond and fields beyond the bounds must be refused | 120 s |

The times are from a laptop computer that was busy with other work. The mathematics that connects the runs with the theorem is in Sections 3 to 6 of the paper and has to be read.
