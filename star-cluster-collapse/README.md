# Existence of the self-similar core collapse in the conducting-gas model of a star cluster

Version 3, 25 December 2026: references added and corrected; no change of results (see "Changes" below). Versions 1 and 2: 23 December 2026.

| file | content |
|---|---|
| `collapse.pdf`, `collapse.tex`, `profile.pdf` | the paper, its source and its figure |
| `program1/` | first proof, C++, interval arithmetic in double precision, with starting values |
| `program2/` | second proof, Python with ball arithmetic (Arb through python-flint), with starting values |
| `program1/collapse_family_krawczyk.cpp`, `program1/family_start/` | the family program: the method and source of program 1 for intervals of n, same author, not independent of program 1 |
| `program2/collapse_family.py`, `program2/start_family.txt` | program 2 with n as a parameter, with its starting values |
| `checks/family_compare.py`, `checks/make_family_figure.py` | the two family proofs against each other; the script for the figure `family.pdf` |
| `checks/ends_check.py` | the branch has at n = 0 and n = 4 the solutions that program 2 finds for Theorem 3.1 (uses the modules of program 2) |
| `logs/family_*.txt`, `logs/family_*.log` | reference logs of the family: 1000 intervals (family program), 100 pieces (program 2), joining, comparison, table of alpha(n), controls |
| `checks/uniqueness_check.py` | exact check that the two runs of program 1 behind Theorem 3.3 fit together |
| `checks/controls_check.py` | test that a control counts as refused only for the reason that it aims at |
| `checks/model_check.py`, `checks/make_figure.py` | a numerical check of the reduction and the script that draws the figure (no proof depends on them) |
| `logs/*.log` | reference logs of all parts |
| `logs/box_*.txt` | boxes of the uniqueness statements; Theorem 3.3 uses `box_n0_wide.txt` and `box_n4_wide.txt` |
| `logs/block_*.txt` | the end block of program 1: alpha-hat, mu_+, mu_-, all coefficients of Y and F, sizes; Theorem 3.3 uses `block_n0_wide.txt` and `block_n4_wide.txt` |
| `logs/solution_*.txt` | enclosures of the solution at all nodes (in the files `_wide`: of all orbits that the wide run follows) |
| `verify_all.sh` | repeats every run for n = 0 and n = 4 in small independent parts |
| `verify_family.sh` | the same for the family; can be interrupted and started again |
| `LICENSE`, `SHA256SUMS` | licence and checksums of all other files |

## What is proved

The conducting-gas model of a star cluster has an exact self-similar solution whose central density becomes infinite in finite time and which
leaves a halo with density proportional to r^(-alpha). The core mass tends to zero while this happens.

| | alpha, program 1 | alpha, program 2 |
|---|---|---|
| star cluster (n = 0) | [2.206376490593460, 2.206376490593893] | [2.20637649038, 2.20637649081] |
| self-interacting dark matter, long mean free path (n = 4) | [2.188926423077885, 2.188926423078863] | [2.18892641668, 2.18892642947] |

It is the only such solution in an explicit small box around this profile. The exact meaning of this sentence is Theorem 3.3 of the paper; it is
a statement about the neighbourhood of one profile and not about an interval of exponents.

For dark matter the heat law assumes a long mean free path. In the solution this fails in the core before the density becomes infinite, so there
the result is about the equations and not about the last phase of a real collapse.

### All heat laws between the two cases (version 2)

The heat flux is proportional to rho v^n dv/dr. For dark matter this belongs to a cross section proportional to v^(n-4): n = 4 is a constant
cross section, n = 0 is the law of gravitational or Coulomb scattering.

- For every real n with 0 <= n <= 4 the self-similar collapse exists (Theorem 3.5). Proved by the family program and, independently, by program 2.
- There is one continuous branch of such solutions from n = 0 to n = 4, on which alpha(n) is strictly decreasing: its difference quotients lie between
  -0.00571 and -0.00285 (Theorem 3.6). At n = 0 and n = 4 it has the solutions that program 2 finds for Theorem 3.1. All this rests on program 2 alone.

| n | alpha, program 1 (n = 0, 4) or family program | alpha(n), program 2 |
|---|---|---|
| 0 | [2.206376490593460, 2.206376490593893] | [2.2063757, 2.2063773] |
| 1 | [2.2011318578862, 2.2011318578869] | [2.2011307, 2.2011330] |
| 2 | [2.1965593342105, 2.1965593342113] | [2.1965579, 2.1965608] |
| 3 | [2.1925239227326, 2.1925239227336] | [2.1925222, 2.1925256] |
| 4 | [2.188926423077885, 2.188926423078863] | [2.1889244, 2.1889285] |

Which program covers what: program 1 proves n = 0 and n = 4 and Theorem 3.3. The family program is an extension of its source by the same author and
shares the reduction and the scheme of the proof with it; it assumes that log of the C library has an error below 8e-16*(1+|log u|) and exp a relative error below 9e-15. Program 2 shares
no code with either.

## Changes

Version 3 (25 December 2026): the earlier proof of D. Titov for the star cluster is named. Versions 1 and 2 had missed it and said that we knew of no
earlier proof. The theorems, programs and logs are those of version 2.

Version 2 (23 December 2026): version 1 (23 December 2026) treated n = 0 and n = 4. New: the theorems on the family, their programs, logs and controls, a figure and a table of
alpha(n), the meaning of n as velocity dependence of the cross section, and the reference to Outmezguine and coauthors. The theorems, programs
and logs of version 1 are unchanged.

## Credit

The existence question for the star cluster was posted publicly by Yue Ma on 20 December 2026: Physics Commons, problem PC-90589,
https://github.com/OpenRSI-Foundation/physics-commons/issues/4163. The posting contains the boundary value problem, the values
alpha = 2.20637649, 1/c1 = 428.87745, A = 2.95335 (not rigorous) and an outline of a proof. An earlier proof of existence for the star cluster (n = 0) is due to D. Titov, 22 December 2026, 23:38 UTC, 26 minutes before version 1 of this paper:
https://github.com/OpenRSI-Foundation/physics-commons/issues/5249, with 2.20637646 < alpha < 2.20637653. We have not checked it. For n = 0 the proof here is
a second one, with narrower intervals and two programs. Not in that post: local uniqueness, dark matter (n = 4), and all heat laws between the two. The model is that of
D. Lynden-Bell and P. P. Eggleton (1980), in the dark matter case that of S. Balberg, S. L. Shapiro and S. Inagaki (2002).
Velocity-dependent cross sections, the family between the two cases, were studied numerically by N. J. Outmezguine, K. K. Boddy, S. Gad-Nasr,
M. Kaplinghat and L. Sagunski (arXiv:2204.06568), who give values of alpha at five members of the family.
For the heat laws with n > 0 and for the uniqueness statement we know of no earlier proof.

## Limits

- Not shown: that other initial states approach this solution, or that it is stable.
- Not shown: anything about clusters of finitely many stars, the Fokker-Planck equation, or black holes. The total mass of the solution is infinite.
- The dark matter model leaves its range of validity (long mean free path) in the core before the collapse is complete.
- Uniqueness holds near the profile and only among solutions that stay in an explicit block around the power-law halo for all large radii.
  In the wide boxes it rests on program 1 alone. The enclosure of the halo constant A rests on program 2 alone.
- Uniqueness for all alpha between 2 and 5/2 is open.
- Not proved: that the solutions of program 1 (or of the family program) and of program 2 are the same. Their enclosures agree.
- Nothing is shown for n < 0 or n > 4, or for cross sections that are not a power of the velocity.
- No human specialist has reviewed the paper or the programs. The programs check finite lists of inequalities; that these imply the
  theorems is proved in the text, and this part has to be read.

## How to verify

Needed: a C++17 compiler; Python 3.10 or newer with `python-flint` (tested with 0.9.0), and `numpy` and `scipy` for the check of the reduction
(`matplotlib` only for `checks/make_figure.py`).

    shasum -a 256 -c SHA256SUMS             # or: sha256sum -c SHA256SUMS
    python3 -m pip install python-flint numpy scipy
    sh verify_all.sh python3                # about 20 to 30 minutes on one processor, last line: ALL VERIFIED
    sh verify_all.sh python3 p1_n0 p2_n0    # only these two parts
    sh verify_family.sh python3             # the family: about 45 minutes, last line: FAMILY VERIFIED
    sh verify_family.sh python3 p1_all      # all 1000 intervals of the family program: 2 to 5 hours

Each part needs less than 500 MB. Parts whose name contains `control` are deliberately wrong and must be refused. They count as passed only when the
program ran on its input, came to its RESULT line and failed at the test at which the control aims. A missing file or a crash is reported as ERROR
and never counts as a refusal; the part `selftest` tests this. A log can differ from the reference in the last digits with another
compiler or library version; the verdict does not depend on this. The paper compiles with `tectonic collapse.tex` or any recent LaTeX.

## Author, licence, use of AI

Arhan Canli, 23 December 2026. Paper, programs and data: CC BY 4.0, see `LICENSE`. Link: https://github.com/arhancanli/physics-papers

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
