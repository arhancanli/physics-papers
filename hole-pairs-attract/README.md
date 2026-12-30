# Two pairs of holes attract each other in the t-J_z model on the square lattice: a computer-assisted proof, uniform in the volume

| file | content |
|---|---|
| `four-holes-tjz.pdf`, `four-holes-tjz.tex` | the paper (version 2, 30 December 2026) and its source |
| `programs/` | programs, trial states (`states/`), logs of complete runs (`logs/`), `verify_all.sh` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Holes in an antiferromagnet with Ising exchange (the t-J_z model, t = 1) on every square torus of even side L >= 64. E(n) is the lowest
energy with n holes over all spin states; g = 1 is the usual model, g = -1 has a repulsion that cancels the attraction of two holes at rest.

1. E(4) + E(0) < 2 E(2) for g = 1 and every J >= 0.9, and for every g in [-1, 1] and 1 <= J <= 13. The difference stays away from zero as L
   grows. So two pairs of holes attract each other.
2. Lower bounds for the energy of two holes over all spin states, for example 4.688 <= E(2) - E(0) <= 4.7224 at J = 2, g = 1.

In infinite volume E(4) + E(0) - 2 E(2) cannot be positive, because two pairs can always be placed far apart. A gas of separate pairs would
give zero. The theorem excludes zero in the stated range.

## Limits

- It is not proved here that four holes stay together as one cluster: E(3) + E(1) is not compared, and nothing is proved here about three holes.
  Both were done a few hours after version 1, on 24 December 2026, in the folder `hole-clusters`: one cluster of four for g = 1, J >= 1.65, and
  for 0 <= g <= 1, 2 <= J <= 13.
- Nothing is proved about phase separation, which concerns a number of holes proportional to the volume.
- Nothing is said about J/t between 0.3 and 0.4, the range usually given for copper oxides. For the isotropic model on 32 sites at J/t = 0.3
  the exact diagonalisation of Leung (Phys. Rev. B 73 (2006), 014502; arXiv:cond-mat/0511568) finds unbound holes in the ground state, and
  evidence for pairs that repel each other where antiferromagnetic order exists.
- Only the z part of the exchange is kept. The t-J model and the Hubbard model are not treated.
- For J much larger than t and g = 1 the sign is expected: four holes in a square spoil 12 bonds, two pairs 14.
- Section 6 of the paper contains floating-point numbers that are not proved.
- The proof uses computer calculations. It has not been reviewed by a human specialist.

## Earlier proof at the other end of the couplings

D. Goel, "Strong enough repulsion gathers any fixed number of holes in the Hubbard model into one connected ferromagnetic region", version 1,
24 December 2026, doi:10.5281/zenodo.25587910, was public before this paper. It proves E(j+k) + E(0) < E(j) + E(k) for all numbers j, k of holes in
the Hubbard model and in the isotropic t-J model with J = 4 t^2/U, on all sufficiently large even tori, if U/t exceeds a number that depends on j and
k and is not computed. That is the range of very small J/t; there all holes lie in one connected ferromagnetic region. Here the exchange has only its
z part, J_z/t >= 0.9, the ranges and constants are explicit, and only four holes are compared with two pairs. Neither result contains the other. We
have read the abstract and the statements of the theorems, not the proofs.

## Changes

- Version 2, 30 December 2026: references added, no theorem changed. Version 1: 24 December 2026.

## How to verify

Python 3.10 or newer with numpy and scipy, and a C++17 compiler with LAPACK (macOS: Accelerate; elsewhere `-llapack`).

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    PY=python3 CXX=c++ sh verify_all.sh all      # last line: PASSED

The pieces can be run one after the other, each with its own last line `PASSED`. Measured on an Apple laptop with one processor core that was
busy with other work:

| piece | time | memory | content |
|---|---|---|---|
| `sums` | 83 s | 110 MB | exact sums of the trial states, two programs |
| `a` | 143 s | 290 MB | lower bounds for two holes, program A, two controls |
| `c` | 151 s | 282 MB | lower bounds for two holes, program C, one control |
| `tests` | 147 s | 122 MB | sign rule, Lemma 3.3, count of Section 1.4, small tori |
| `decide` | 1 s | 56 MB | Theorem A, the tables of the paper, two controls; needs the pieces above |
| `b` | 663 s | 1021 MB | program B, one control, and Theorem A from it; needs `sums`; parts `b_high b_mid b_low b_decide` |
| `logs` | 2 s | 60 MB | computes no bound: checks that the stored logs are complete and decides Theorem A from them |

`all` is `sums a c tests decide`: every step of the proof with two separately written programs. `b` is a third set of lower bounds, whose matrix
test is done without rounding error; it needs more memory and proves Theorem A as well. The largest need of `b` is in `b_low`; `b_high` and
`b_mid` stay below 520 MB. The script fails if Python or the compiler is missing, if a step does not end as stated, or if a control is not
refused. The controls: a false lower bound (4.7300 at J = 2, g = 1), a damaged value in the table of the positive function, a trial state with
one changed sign, a missing bound, and bounds lowered by 0.03.

| program | task |
|---|---|
| `bound_a.cpp`, `bound_b.py`, `bound_c.cpp` | lower bounds for two holes, Section 3 |
| `sums_a.py`, `sums_b.cpp` | exact sums of the trial states, Section 4 |
| `decide_a.py`, `decide_b.py` | Theorem A with fractions, Section 5 |
| `check_paper.py` | compares the tables of the paper with the output |
| `test_signs.py`, `test_tori.cpp` | tests with ordinary fermions, random sets and small tori |
| `second_order.py` | the count of Section 1.4 for large J at g = -1 (floating point, not part of the proof) |
| `make_states.cpp` | finds trial states (floating point, not part of the proof) |

`logs/` holds the output of complete runs of all pieces; `logs/run.txt` gives times and memory. The paper compiles with
`tectonic four-holes-tjz.tex` or any recent LaTeX.

Licence: CC BY 4.0, see `LICENSE`.
