# Jumps of the magnetisation and the energy in the three-dimensional Potts model with at least seven states

| file | content |
|---|---|
| `potts3d-jump.pdf`, `potts3d-jump.tex` | the paper (version 1) and its source |
| `certificates/cert_q7.txt` ... `cert_q24.txt` | the certificates (format: Section 7 of the paper); 18 to 24 are not needed for the theorem |
| `programs/` | the programs and `verify_all.sh` |
| `logs/` | reference logs of all runs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

For the nearest-neighbour ferromagnetic q-state Potts model on the cubic lattice and every integer **q >= 7** there is an inverse temperature **beta_\* >= beta_c** at which the spontaneous magnetisation and the energy density jump (not peer reviewed).

- The share of the favoured colour can never be 1/2, so it jumps over 1/2. The infrared bound for the indicator of one colour forbids 1/2 at low temperature, an entropy bound forbids it at high temperature.
- q >= 18: closed formula. q = 7 to 17: certificates, checked by two programs with rigorous error control.

## Limits

- **It is not proved that beta_\* = beta_c.** A weakly ordered phase between them is not excluded. So the paper does not prove that order first appears with a jump.
- We found no earlier proof of a first-order transition point on Z^3 with explicit q below 170; Pei (doi 10.5281/zenodo.25513787, December 2026) proves more for q >= 170, namely a jump at beta_c itself.
- The infrared bound for a single colour appears already in the preprints of Graham (doi 10.5281/zenodo.25306884, December 2026) and Pei.
- q = 6 is not claimed; q = 3 is open.
- Standard theorems on the random-cluster model are quoted. Nothing is formally verified. No human specialist has read the paper.

## How to verify

Needs a C++17 compiler, `python3` with `python-flint`, `numpy` and `scipy`, about 200 MB of memory and two minutes for everything.

```
cd programs
./verify_all.sh                 # all parts, one after the other
./verify_all.sh sums build p2   # or single parts: sums build p1 p2 controls small mc
```

`PY` and `CXX` choose the interpreter and the compiler, `OUT` the folder for the output (default `programs/out`).

| part | what it does | time |
|---|---|---|
| `sums`, `build` | checksums, compilation | seconds |
| `p1` | program 1 (ball arithmetic, Arb): lattice Green function, closed formula, all certificates | 15 s |
| `p2` | program 2 (own interval arithmetic in C++): the same, no common code | 5 s |
| `controls` | 17 altered files and 3 wrong closed formulas must be refused by both programs, each for the stated reason (among them q = 2 and q = 6) | 50 s |
| `small` | exact tests of the inequalities in small systems (not part of the proof) | 2 s |
| `mc` | Monte Carlo illustration for q = 7 (not part of the proof) | 20 s |

The mathematics that connects the runs with the theorem is in Sections 2 to 6 of the paper and has to be read.
