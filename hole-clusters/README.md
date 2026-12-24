# Phase separation and small clusters of holes in the t-J_z model

| file | content |
|---|---|
| `three-holes-tjz.pdf`, `three-holes-tjz.tex` | the paper (version 1) and its source |
| `programs/` | programs, trial states (`states/`), positive functions (`functions/`), bounds from the two earlier papers (`inputs/`), logs of complete runs (`logs/`), `verify_all.sh` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Holes in an antiferromagnet in which only the z parts of the spins are coupled (the t-J_z model, hopping t = 1, coupling J; g = 1 is the usual model).

Part I, by hand, any dimension:

1. For J >= 4 (g = 1; in general J(1+g) >= 8) the energy at every density is that of a full region next to an empty one, and the ground states separate completely:
   every finite box is full or empty in the limit of large volume. At exactly J = 4 in one dimension the energy is linear but nothing separates. For J < 4 there is
   no complete separation. The large-J behaviour and the value 4 are known from numerical work and from the XXZ model; the paper gives a short proof and claims no priority.
2. For the isotropic t-J model the same holds for J > 8 in every dimension, and in one dimension for J > 1/(ln 2 - 1/2) = 5.18; the energy is linear at the end points too.
   Proofs by others were public before, in two dimensions with better constants (see below); beyond them this paper has the constants 5.18 in one dimension and 8 in every dimension.

Part II, computer-assisted, on every square torus of even side L >= 64. E(n) is the lowest energy with n holes over all spin states, eps(n) = E(n) - E(0).

3. Three holes bind: eps(3) < eps(2) + eps(1) for g = 1 and every J >= 0.9, and for |g| <= 1 and 1 <= J <= 13.
4. Four holes have less energy than every division into smaller groups: for g = 1 and every J >= 1.65, and for 0 <= g <= 1 and 2 <= J <= 13. This answers a question left open in the
   folder `hole-pairs-attract`, for these J.
5. Lower bounds for three holes over all spin states, for example 5.93 <= eps(3) <= 6.447 at J = 2, g = 1.
6. For J >= 2 a hole-rich region costs less per hole than one, two or three holes do on their own.

## Limits

- The spins are simplified, and J is far above the range usually given for copper oxides (J/t between 0.3 and 0.4). Nothing is said about them, about the Hubbard model or about superconductivity.
- Item 6 is not a proof of phase separation for J < 4: larger clusters and stripes are not excluded.
- Item 1 is about complete separation, with one phase that has no electrons. Whether a full region coexists with a dilute gas of electrons for J < 4 is not decided.
- "Bind" is a statement about energies on finite tori, with a difference that does not shrink as L grows. No bound state of the infinite system is constructed.
- Section 8 of the paper contains floating-point numbers that are not proved.
- Part II uses computer calculations. The paper has not been reviewed by a human specialist.

## Earlier results used and related

The lower bounds for one and two holes and the trial states for four holes come from the folders `two-holes-binding` and `hole-pairs-attract` of the same collection; the numbers are
copied into `programs/inputs`, and the piece `inputs` compares them with those folders if they lie next to this one. D. Goel, doi:10.5281/zenodo.25587910, public before this paper on
24 December 2026, proves for the Hubbard model and the isotropic t-J model at very large repulsion (very small J/t) that any fixed number of holes gathers in one region. That is the other end of
the couplings; neither result contains the other. We have read the abstract and the statements of the theorems there, not the proofs.

For the isotropic t-J model at large J these proofs of complete separation were public before this paper: Q. Qian, 23 December 2026, two dimensions, J >= 8, then J >= 6.05
(https://github.com/OpenRSI-Foundation/physics-commons/issues/5559 and /5899); JD AI Research Labs, 23 December 2026, two dimensions, J >= 6.38
(https://github.com/JD-AI-Research-Labs/physics-commons-pc90682); D. Goel, 24 December 2026, every dimension d, J > 16d(2d-1), doi:10.5281/zenodo.25589226.

## How to verify

Python 3.10 or newer with numpy, and a C++17 compiler.

    shasum -a 256 -c SHA256SUMS          # or: sha256sum -c SHA256SUMS
    cd programs
    python3 -m pip install -r requirements.txt
    PY=python3 CXX=c++ sh verify_all.sh all      # last line: PASSED

The pieces can be run one after the other, each with its own last line `PASSED`. Measured on an Apple laptop with one processor core that was busy with other work:

| piece | time | memory | content |
|---|---|---|---|
| `inputs` | 1 s | 20 MB | compares `inputs/` with the two earlier folders, if they are there |
| `sums` | 33 s | 102 MB | exact sums of the trial states, two programs, one control |
| `b` | 397 s | 210 MB | lower bounds for three holes, program B, one control |
| `c` | 237 s | 50 MB | program C on the functions written by `b`, two controls; parts `c_low c_high c_controls` |
| `a` | 471 s | 180 MB | lower bounds for three holes, program A, one control; parts `a_low a_high` |
| `tests` | 717 s | 125 MB | ordinary spins on the 64x64 torus, exact diagonalisation; not a part of any proof; needs `b` |
| `decide` | 2 s | 28 MB | Theorems 3, 4 and 6, the tables of the paper, two controls; needs the pieces above |
| `logs` | 2 s | 28 MB | computes no bound: checks that the stored logs are complete and decides the theorems from them |

The memory of `sums`, `b`, `a` and `tests` includes the compiler; the programs themselves need about 100 MB at most.

`all` is `inputs sums b c a tests decide`. The script fails if Python or the compiler is missing, if a step does not end as stated, or if a control is not refused. The controls: a false
lower bound (12.5 at J = 3, g = 1) for programs A, B and C, a function with one entry of its table removed, a trial state with one changed sign, a missing bound, and bounds lowered by 0.04 (more than the smallest margin).

| program | task |
|---|---|
| `bound_b.cpp` | lower bounds for three holes: finds a positive function and decides, Section 5 |
| `check_c.py` | decides the same inequality again for the functions written by `bound_b.cpp`, own lists; together they prove Table 1 |
| `bound_a.cpp` | finds and decides its own functions; weaker constants at some points, which prove Theorem 4 for g = 1 from J = 1.7 on |
| `sums_a.py`, `sums_b.cpp` | exact sums of the trial states, Section 6 |
| `decide_a.py`, `decide_b.py` | Theorems 3, 4 and 6 with fractions, Sections 6 and 7 |
| `check_inputs.py` | compares `inputs/` with the two earlier folders |
| `check_paper.py` | compares the tables of the paper with the output |
| `test_spins.cpp`, `test_tori.cpp`, `test_part1.cpp` | tests with ordinary spins and exact diagonalisation (not a part of any proof) |

A file in `functions/` holds the integers of one positive function: a table `g` for a = 0, 1, 2 neighbouring pairs of holes and b = 0 to 60 broken bonds, and one line for each member of
the finite set: value, three holes, `;`, flipped sites. A file in `states/` holds one line for each configuration up to symmetry: amplitude, three holes, `;`, flipped sites.

`logs/` holds the output of complete runs of all pieces; `logs/run.txt` gives times and memory. The paper compiles with `tectonic three-holes-tjz.tex` or any recent LaTeX.

Licence: CC BY 4.0, see `LICENSE`.
