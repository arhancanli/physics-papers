# Order in three-colourings of the cubic lattice with a weak next-nearest-neighbour coupling

| file | content |
|---|---|
| `three-colourings-order.pdf`, `three-colourings-order.tex` | the paper (version 1) and its source |
| `programs/` | the programs, the input file `claims.txt` and `verify_all.sh` |
| `logs/` | reference logs of all runs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Colour the points of the cubic lattice Z^3 with three colours so that neighbours differ (the three-state Potts antiferromagnet at temperature zero), and give every pair of points at distance sqrt(2) with equal colours an additional weight e^K. The paper is not peer reviewed.

- For **every K >= 0.115** there is long-range staggered order: the two sublattices have different mean colour vectors, in at least six Gibbs states. The squared staggered mean is at least 0.005, for K >= 0.118 at least 0.02, for K >= 1/8 at least 0.05.
- Without the colouring rule the same coupling has exactly one Gibbs state for K < 1/6 (Dobrushin's criterion). So for 0.115 <= K < 1/6 there is order with the rule and none without it. That the rule alone is enough (K = 0) is not proved.
- The order survives at positive temperature, below a temperature for which we give no value.

## Limits

- **K = 0 is not proved.** Order of the pure three-colourings of Z^3 remains open; simulations indicate it.
- The theorem does not say which of the possible ordered phases occurs.
- In high dimensions order at K = 0 was proved by others (see Section 8 of the paper).
- The infrared bound, Dobrushin's theorem and general facts on Gibbs states are known methods; some of these sources are cited from memory, as the paper says. Nothing is formally verified. No specialist has checked the paper yet.

## How to verify

Needs a C++17 compiler, `python3` with `python-flint`, `numpy` and `scipy`, less than 300 MB of memory and about six minutes for everything.

```
cd programs
./verify_all.sh                 # all parts, one after the other
./verify_all.sh sums build p2   # or single parts: sums build p1 p2 controls small mc
```

`PY` and `CXX` choose the interpreter and the compiler, `OUT` the folder for the output (default `programs/out`).

| part | what it does | time |
|---|---|---|
| `sums`, `build` | checksums, compilation | seconds |
| `p1` | program 1 (ball arithmetic, Arb): transfer matrix, the integral J, the final inequality | 10 s |
| `p2` | program 2 (C++, 128-bit integers only, outward rounding): the same, no common code | 25 s |
| `controls` | 18 altered input files must be refused by both programs, each for the stated reason | 90 s |
| `small` | tests of the lemmas on a torus of 16 points and at sample points (not part of the proof) | 30 s |
| `mc` | cluster simulation (illustration, not part of the proof) | 3 min |

The mathematics that connects the runs with the theorem is in Sections 2 to 6 of the paper and has to be read.
