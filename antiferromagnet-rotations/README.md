# A field-uniform lower bound on the ground-state energy of Heisenberg antiferromagnets with bond rotations

Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `bond-rotations.pdf`, `bond-rotations.tex` | the paper and its source |
| `programs/` | four programs, `verify.sh`, `requirements.txt`, reference logs in `programs/logs/` |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

Quantum Heisenberg antiferromagnet, spin S, exchange constant 1, periodic lattice of even side L, zero temperature.

1. Half turns. Close the square lattice with half turns of the spins about two perpendicular axes in the two directions. For every S >= 1
   and every even L >= 4 the ground-state energy is then higher by an amount that does not die out as L grows: at least 0.011 for S = 1 and
   0.88 for S = 3/2 (0.021 and 1.27 for large L). Cubic lattice, half turns about three perpendicular axes, every S >= 1: higher by at
   least 0.56 L. The bound is an explicit formula. No magnetic order is assumed.
2. Any rotations R on the bonds (spin-orbit coupling of the Dzyaloshinskii-Moriya type with the matching symmetric terms), S >= 3/2 on the
   square and S >= 1 on the cubic lattice: E(R) - E(1) >= (a - eta) M(R) - C/L for all large even L, with constants that do not depend on R.
3. For every spin: E(R) >= E(1), with Gaussian domination in every field.
4. An upper bound, and an example of a uniform field that costs energy at every site.

## Limits

- M(R) is not the energy of classical three-component spins. It is a relaxation of it, and for some fields it is smaller by a factor of order L.
- No positive rise for S = 1/2, only item 3. The copper oxides are outside. For S = 1 on the square lattice only item 1, not item 2.
- This is not a bound on the usual spin stiffness. For a twist about one axis the theorem gives only E(R) >= E(1).
- The constants are small. For S = 3/2 on the square lattice the classical value of the energy in item 1 is about 14, for S = 1 about 6.
- C and the size from which item 2 holds are not computed. Item 1 has no such restriction.
- Zero temperature only. That Neel order exists is neither used nor proved.
- No specialist from outside has reviewed the proofs.

## How to verify

Python 3.9 or newer. In this folder:

    shasum -a 256 -c SHA256SUMS                       # or: sha256sum -c SHA256SUMS
    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3                     # last line: ALL VERIFIED

The proof uses only the numbers of `constants_intervals.py` and `constants_integers.py` (Lemma 8.1 of the paper). Everything else is
proved in the text and has to be read. `tests_classical.py` and `tests_quantum.py` are attempts to refute the statements on small systems,
in floating point. The four programs take a few minutes and less than 600 MB.

### A test criterion that was changed

`tests_quantum.py` simulates the measurement of Sections 4 and 5 in N rounds and compares it with formula (4.8), which holds for a continuous
measurement (N to infinity). For the half turns the first version of the test demanded an error below 1e-3 and then a ratio above 1.7 between
successive N. It failed: 3.0e-3 and 1.6e-3 for S = 1 with 12 and 24 rounds, ratio 1.5 for S = 1/2 with 15 and 30 rounds. The criterion was
wrong, not the formula. In each round twelve quantities that do not commute are measured one after the other in a fixed order. This makes an
error c/N + O(1/N^2), so the ratio is 2 only in the limit. With 15, 30, 60, 120, 240 rounds the ratios are 1.53, 1.78, 1.90, 1.95. If every round
is done forwards and then backwards, each time with half the strength, the error is of second order (ratios 3.9 and 4.0). The present test
extrapolates in N and demands that what is left falls by a factor of at least 3 when N doubles.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
