# The three-dimensional Bose-Hubbard model at zero temperature: a fixed phase twist costs energy of order L

| file | content |
|---|---|
| `bose-hubbard-fixed-twist.pdf`, `bose-hubbard-fixed-twist.tex` | the paper (version 1) and its source |
| `programs/` | exact programs for the counterexamples, two separate sets of tests, stored controls; reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Author: Arhan Canli. Use of AI tools: The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.. Programs: https://github.com/arhancanli/physics-papers.

## What the paper proves

Bosons hop with amplitude 1 between neighbouring sites of a periodic cubic lattice of side L and repel each other with energy U n(n-1)/2 on a site.
E_N(phi) is the ground state energy of N particles when the boundary condition is twisted by the angles phi; rho = N/L^3.

1. For 0 < U_0 <= U <= 21.5 and 0 < rho_1 <= rho <= 1/2, for all L >= L_0(U_0, rho_1) and all twists with |phi_j| <= pi

       (10^-4/8) U/(U+26) rho^2 |phi|^2 L  <=  E_N(phi) - E_N(0)  <=  rho |phi|^2 L.

2. Two copies of a lattice Bose gas joined by arbitrary 2x2 matrices of norm at most 1 on the bonds: the matrices never lower the free energy or the
   ground state energy, for every repulsion on the sites and every function of the total occupations. A form for two states in two gauge fields.
   (For hard cores this comparison is Lemma 3.1 of the paper in the folder `critical-field-every-density` of the same collection.)
3. This fails if neighbours of the same species repel each other: exact counterexamples on small graphs.

## Limits

- Two bounds are proved, not the existence of a limit. For twists of every fixed size the quotient (E_N(phi) - E_N(0))/(|phi|^2 L), whose limit would
  define the superfluid density of Lieb, Seiringer and Yngvason, stays between two positive constants, uniformly in the size of the box. That it has a
  limit is not proved. The ground state is called a superfluid only in this sense.
- The lower constant is at least 350000 times smaller than the upper one and far from the true value. L_0 comes from compactness and is not computed.
- One input is a computer certificate of the paper "Bose-Einstein condensation in the Bose-Hubbard model at every repulsion" (folder
  `bose-hubbard-every-repulsion` of the same collection, version 2, Proposition 6.2, "scheme F"). It is not repeated here; it has its own script.
- Zero temperature, U <= 21.5 and densities up to 1/2 only; no trap; nothing about flow, persistent currents or a critical velocity.
- No program tests the main theorem itself. Nothing here has been checked by a proof assistant. No human specialist has reviewed the proofs.

## Programs

| program | what it does | status |
|---|---|---|
| `inputs.py` | the numbers used by hand, among them the bound in Lemma 5.4, with fractions | part of a proof |
| `counter_1.py`, `counter_2.py` | counterexamples with repulsion between neighbours, exact fractions, written separately | part of a proof |
| `comparison_1.py`, `comparison_2.py` | the inequality for two copies: random cases, closed loops against traces; separately: ascent over all matrices | test, floating point |
| `fields_1.py`, `fields_2.py` | two states in two gauge fields: random pairs; separately: ascent of the quotient | test, floating point |
| `box_1.py`, `box_2.py` | exact ground states on 27 sites with 2 and 3 particles, written separately | test, floating point |
| `integral_1.py`, `integral_2.py` | the certified inequality at some points, as a plausibility test | test, floating point |
| `lemmas.py` | single exact statements of the proof on small systems | test, floating point |
| `controls.py`, `controls.json`; `PROGRAM.py control` | false variants on stored cases, which must be refuted | control |
| `counter_vectors.json` | trial vectors with integer components for `counter_1.py` | data |
| `check_paper.py` | compares the logs with the numbers in the paper; seven changed numbers or lines must be noticed | |
| `verify_all.sh` | runs everything | |

## How to verify

    shasum -a 256 -c SHA256SUMS              # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 logs   # about a second: reference logs against the paper
    sh programs/verify_all.sh python3        # everything again: about a minute, one thread, below 100 MB; last line: ALL VERIFIED

The script stops with `FAILED` and a non-zero status if Python does not start, a program crashes, a test fails, a false variant is accepted, or a number
differs from the paper. The programs run with `python3 -I`: numpy and scipy must be installed in that Python or in a virtual environment, not in the
user's private folder. The paper was compiled with tectonic (`tectonic bose-hubbard-fixed-twist.tex`).
