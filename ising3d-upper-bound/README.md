# A rigorous upper bound for the critical coupling of the three-dimensional Ising model

| file | content |
|---|---|
| `ising3d-upper-bound.pdf`, `ising3d-upper-bound.tex` | the paper (version 3) and its source |
| `certificate/cert.txt.gz`, `certificate/R` | the certificate (format: Section 4 of the paper) and the value r = exp(2K) = 15807/10000 |
| `programs/` | the programs and `verify_all.sh` |
| `logs/` | reference logs of all runs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

The critical inverse temperature of the nearest-neighbour Ising model on the cubic lattice satisfies **K_c < 0.2289339** (computer-assisted, not peer reviewed).
This is not the best bound known: L. Eriksson stated K_c < 0.227921 (https://airr.science/papers/ARR-2026-0S2895TZN28TBBF3/) and K_c < 0.22838 (https://airr.science/papers/ARR-2026-6JPXCR3JNC8JPB2Q/) on 21 December 2026, K. Huebner stated K_c < 0.22414723 on 20 December 2026 (https://github.com/huebner21/cubic-ising-bounds) and K_c < 0.2240085 on 21 December 2026 (https://github.com/lefttosolve2/open-math-agents/pull/302393). All four were public before version 1 of this paper, which missed them; we have not checked the proofs. What remains is an independent proof of a weaker bound. Earlier preprints: 0.2293894 (Wang, Zenodo, doi 10.5281/zenodo.25156816, December 2026) and 0.2293911 (Qiu, arXiv 2611.31872, November 2026). The numerical value is 0.2216546.

- If there were no magnetisation at K = (1/2) log(15807/10000), an explicit function of 25 spins would have a mean that is at least 0 and also negative.
- The method (infrared bound, reflection positivity, local relations, semidefinite duality) is known. The paper says which constraints are added.

## Limits

- The value of K_c is not determined; the bound is 3.3 per cent above the numerical value.
- The uniqueness theorem of Lebowitz and Martin-Loef and Griffiths' inequalities are quoted.
- The proof depends on the programs, compilers, libraries and the processor. Nothing is formally verified. No human specialist has read the paper.

## Changes

- Version 3, 25 December 2026: references added and corrected; no change of results. The two better bounds of L. Eriksson of 21 December 2026 are named in the abstract, in Section 1 and here.
- Version 2, 24 December 2026: the better bounds of K. Huebner are named. No change of results.
- Version 1: 23 December 2026.

## How to verify

Needs a C++17 compiler, `python3` with `numpy` and `python-flint`, about 600 MB of memory and 5 minutes for everything.

```
cd programs
./verify_all.sh            # all parts, one after the other
./verify_all.sh sums build p2     # or single parts: sums build p1 p2 p3 lower altered small
```

`PY` and `CXX` choose the interpreter and the compiler, `OUT` the folder for the output (default `programs/out`).

| part | what it does | time |
|---|---|---|
| `sums`, `build` | checksums, compilation | seconds |
| `p1` | program 1: integers, rationals, ball arithmetic (Arb) | 25 s |
| `p2` | program 2: 64-bit integers, floating sums with an error bound, own interval arithmetic | 15 s |
| `p3` | program 3: 128-bit integers and rationals; its two analytic parts are in double precision with allowances | 10 s |
| `lower` | the same multipliers with smaller r, among them K = 0.2210, must be refused | 80 s |
| `altered` | altered certificates and headers must be refused by programs 1 and 2 | 60 s |
| `small` | exact small-volume tests of the constraints (not part of the proof) | 30 s |

The mathematics that connects the runs with the theorem is in Sections 2 to 4 of the paper and has to be read.
