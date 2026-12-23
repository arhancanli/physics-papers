# Explicit couplings for the massless phase of four-dimensional compact U(1) lattice gauge theory

| file | content |
|---|---|
| `u1-gauge-4d.pdf`, `u1-gauge-4d.tex` | the paper (version 1) and its source |
| `certificate/cert_beta_3.json` | the certificate for the Wilson action at beta = 3 (rational numbers; format: Sections 4 and 5 of the paper) |
| `certificate/control_beta_2.9.json` | the best certificate found at beta = 2.9; it must be refused |
| `programs/` | the programs (1: `prog1.py`, 2: `prog2.py`, 3: `prog3.py` with `walks3.c`, `count3.c`, `vertex3.c`) and `verify_all.sh` |
| `logs/` | reference logs of all runs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Four-dimensional compact U(1) lattice gauge theory (computer-assisted, not peer reviewed):

- **Wilson action, beta >= 3**, and Villain action, b >= 1.39: the correlations of the plaquette sines (for Villain: of the current -V'/V) are not summable in any limit of torus states. So there is no exponential decay and no mass gap in this channel.
- **Perimeter law** for Wilson loops with zero boundary condition: Villain b >= 1.41, Wilson beta >= 5.56.

That a massless phase exists is known since Guth (1980) and Froehlich and Spencer (1982). Guth's explicit number, for Wilson loops with the Villain action, is b > 5.95. Simulations put the transitions at beta = 1.0111 and b = 0.64. What is added here are explicit couplings.

## Limits

- This is not a proof that a photon exists: no pole, no one-particle state, no Coulomb law.
- Nothing is claimed between the transitions and the couplings above, nor that the states in the two statements are the same.
- The papers of Guth and of Froehlich and Spencer were available to us only as abstracts, the paper of King (1986, Wilson action) only by its title. We do not know whether they contain further explicit constants.
- Programs 1 and 2 sum over walks in double precision with allowances, not in interval arithmetic. Program 3 repeats the sums with nonnegative terms only and a proved bound for the rounding error. Condition (V) is in double precision in all programs, with slacks far above rounding errors. Nothing is formally verified. No human specialist has read the paper.

## How to verify

Needs `python3` with `numpy`, `mpmath` and `python-flint` (and `scipy` for the small tests), a C compiler `cc` for program 3, less than 500 MB of memory and about twelve minutes for everything.

```
cd programs
./verify_all.sh             # all parts, one after the other
./verify_all.sh sums p2 v2 w2     # or single parts: sums p1 p2 v1 v2 w1 w2 beta altered dim small
```

`PY` chooses the interpreter, `OUT` the folder for the output (default `programs/out`).

| part | what it does | time |
|---|---|---|
| `sums` | checksums | seconds |
| `p1`, `p2` | Theorem 1.1, Wilson action, beta = 3, programs 1 and 2 | 50 s, 10 s |
| `v1`, `v2` | Theorem 1.1, Villain action, b = 1.39 | 60 s, 10 s |
| `p3` | all of Theorems 1.1 and 1.2 (beta = 3, b = 1.39, 1.41, 1.5; b = 1.3 must fail) with program 3 | 90 s |
| `w1`, `w2` | Theorem 1.2, (b, beta) = (1.41, 5.56) and (1.5, 6) | 20 s, 15 s |
| `beta` | smaller couplings must be refused: beta = 2.9, b = 1.3, and beta = 5.5 with b = 1.41 | 150 s |
| `altered` | altered certificates and altered walk counts must be refused by both programs | 60 s |
| `dim` | one example that shows why the argument needs four dimensions (a separate short program, not a run of programs 1 to 3) | seconds |
| `small` | enumeration of short walks, exact small complexes, loop energies, a short simulation (not part of the proof) | 60 s |

The mathematics that connects the runs with the theorems is in Sections 2 to 7 of the paper and has to be read.
