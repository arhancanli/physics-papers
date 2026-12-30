# Five billion years without collision in a planar model of Sun, Jupiter and Saturn, started from their projected positions of 1 January 2000: a computer-assisted proof

Arhan Canli. Version 3, December 2026.

A model: three point masses in one plane. The projection into this plane moves Jupiter by 4.7 million km and Saturn by 21.1 million km out of their real places.
It is not shown that the solar system is stable. The proofs and programs were made by AI systems; no human specialist has checked them.

| file | content |
|---|---|
| `planar-three-body.pdf`, `planar-three-body.tex` | the paper and its source |
| `data/` | the exact input: eight files, 129 MB (see below) |
| `programs/` | two chains of programs, tests, `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

For the plane Newtonian problem of three point masses with the mass ratios of the Sun, Jupiter and Saturn (two fixed numbers), every motion that starts
within 7 km (and 0.117 / 0.047 mm/s) of the positions and velocities of the two planets on 1 January 2000, as printed by JPL Horizons and projected into one
plane, runs for 5 billion years, forwards and backwards, without collision and with semi-major axes and eccentricities inside printed limits.

The projection moves Jupiter by 4.7 million km and Saturn by 21.1 million km and drops 3 and 28 m/s: the real planets do not belong to this set of starts.
Their positions are not known to a few kilometres with certainty, and the masses are not known as exactly as the theorem fixes them.

During this time the motion stays within 2600 km (Jupiter) and 11 900 km (Saturn), and 40 and 81 mm/s, of an explicitly given torus as a set. Velocities are
relative to the centre of mass. Printed limits: distances from the central body 4.88 to 5.53 au and 8.71 to 10.38 au, distance of the two planets at least
3.64 au, semi-major axes 5.19 to 5.22 au and 9.48 to 9.62 au, eccentricities 0.022 to 0.064 and 0.005 to 0.092.

## Changes since version 2

Statements, proofs, programs and data are the same. The controls `phi1`, `phi2`, `phi3`, `phi3b`, which version 2 listed as not yet run, have been run and are refused
(`logs/chain1_controls.log`), and every part of the stage `full` of `verify.sh` has been run.

## Changes since version 1

Version 1 is about another torus and two slightly different mass ratios. Its theorem remains true; version 2 does not extend it, it proves a new theorem with
the same method. Text, programs, data and logs of version 1 are in the history of the repository, commit
[6258d4d8713e](https://github.com/arhancanli/physics-papers/tree/6258d4d8713ea47afd68d0f0f56fe353f3b77df7/planar-three-body).

- Start: version 1 said "the real planets are not among these starts" and "They are 1 to 2 million km away from the torus after both orbits are put into one
  plane". The new torus passes the projected state of 1 January 2000 at a distance of about one metre. Because of the projection the real planets still do not
  belong to the set of starts.
- Radius for 5 billion years: 7 km (version 1: 1 km, and 3 km in its Table 1). The angular momentum is removed by the exact scaling symmetry.
- Masses: the ratios of DE440 (up to 2e-16). Data: new, 129 MB. Limits of the eccentricities: 0.064 instead of 0.062, 0.005 instead of 0.007.
- Programs: those for the defects are unchanged; new are `chain1_scale.py`, `chain2_scale.py`, `chain1_start.py`, `chain2_start.py`, `test_points_box.py` and the
  last step in `chain1_final.py`, `chain2_final.py`.

## Limits

- A model: one plane, three point masses, Newton's law. No other planet, no inclination, no relativity, no mass loss of the Sun. Nothing is proved about the
  motion of the planets in space.
- The errors of the printed positions are not covered. JPL gives no error in kilometres for these two planets.
- Two fixed mass ratios, no intervals of masses.
- The torus is only approximately invariant. Neither an invariant torus nor quasi-periodic motion for the whole time is proved.
- The 2600 and 11 900 km are the size of a bound, not a drift that was observed; the position on the orbit after 5 billion years is not controlled.
- 7 km uses about 95 per cent of what these data allow: 7.3 km passes in both chains, 7.4 km in none.
- The two chains share the input, the equations and the text of the paper, but no code.
- The long computations (C0 to C4, C6 and C7 by both chains, C8) were run part by part with the programs of this folder; the files in `logs/` come from these runs. Afterwards every part
  of the stage `full` of `verify.sh` was run, all parts passed, and all wrong families were refused (`logs/chain1_controls.log`). The parts were run separately, not as one single run
  (the scripts used there differ from these only in the name of one shell variable, in the list of balls of the control job and in one printed line).

## Data

| file | content |
|---|---|
| `torus.npz` | the integers V of the theorem; the torus is 2^-120 times their Fourier sum |
| `frame.npz` | the terms of degree 1 in the actions, integers times 2^-105 |
| `degree2.npz`, `degree3.npz` | the terms of degree 2 and 3, double-precision numbers |
| `constants.txt` | masses, frequencies and the polynomial Theta, as hexadecimal floating-point numbers |
| `start.txt` | the printed state of 1 January 2000 (JPL Horizons, DE441, JD 2451545.0 TDB, relative to the centre of the Sun, ecliptic J2000) and three GM (DE440) |
| `angles.txt` | the four angles of the point of the torus that is nearest to the projected start |
| `scale.txt` | the constants r_1, r_2, r_3, rho of the matrix Pi |

Array `mQ_cC` belongs to monomial number Q (exponents of I_1..I_4 in lexicographic order; Q = 0 only for the torus) and component C = 0, 1, 2, 3
(x1, x2, u1, u2; the velocities are i times these numbers). So V_1 .. V_4 of the theorem are `m0_c0` .. `m0_c3` in `torus.npz`. The files contain a family with
four actions, as in version 1; the theorem uses it with I_4 = 0. Modes: n1 from -K to K (slowest), n2 from -U to U, n3 from -P to P (fastest), with
(K, U, P) = (94, 50, 26), (66, 36, 20), (48, 28, 16), (37, 20, 13) for degree 0, 1, 2, 3.
A number is stored in the column of its mode, one byte per row, lowest byte first. `torus.npz`, `frame.npz`: 16 bytes, the highest bit is the sign, the other
127 bits are the absolute value. `degree2.npz`, `degree3.npz`: 8 bytes, a double h; the coefficient is h/sqrt(m_1) for C = 0, 2 and h/sqrt(m_2) for C = 1, 3,
rounded as `programs/unpack.py` says. That program writes `family.bin` (390 MB), SHA-256 db752a61422d96d9b21436e93c8887e0034ffa7204b4f05477daa850455e4621, which all programs read.

## How to verify

Python 3.9 or newer, a C++17 compiler with 128-bit integers (gcc or clang, 64 bit). In this folder:

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 quick out          # 10 to 20 minutes, 1.5 GB; last line: ALL VERIFIED (quick)
    sh programs/verify.sh python3 full out           # several hours, 10 GB; last line: ALL VERIFIED (full)

What the stages check:

| check | `quick` | `full` |
|---|---|---|
| C0, and C7 for the torus | computed, chain 1 | computed, chains 1 and 2 |
| C1 to C4, C6 | NOT computed: read from `logs/` | computed, chains 1 and 2 |
| C5, C9, C10, final inequality, Proposition 7 | computed from the freshly computed C0 and the stored C1 to C4, C6 | computed from the new bounds |
| C8 | computed, chain 2 | computed, chains 1 and 2 |
| C11, C12 (scaling, projected start) | computed, chains 1 and 2 | computed, chains 1 and 2 |

Only `full` repeats the proof. The bounds of C0 (components u1, u2) and C7 change with the machine, those of degree 4 by less than 0.1 per cent,
because an approximate inverse starts from double precision; every run proves its own bounds.

The final inequality of chain 2 alone takes seconds: `python3 programs/chain2_final.py logs/chain2_norms.json 7.01 5000000000 logs/chain2_scale.json` (km, years)
reads the integer bounds that `chain2_defects.py` wrote in the full run (3 hours 12 minutes, 6.9 GB) and those of `chain2_scale.py`.

Any problem, also a missing Python, ends with a line `FAILED: ...` and exit code 1. Single parts: `sh programs/verify.sh python3 degree2 out`
and so on, see the end of `verify.sh`.

| program | role |
|---|---|
| `chain1_defects.cpp` | checks C0 to C4, C6, C7: 128-bit integers, number-theoretic transforms, Lemma 5 |
| `chain1_scale.py` | check C11: sums over the larger modes, the rest by its norm |
| `chain1_start.py` | check C12: interval arithmetic with integers |
| `chain1_final.py` | final inequality, C5, C9, C10, Proposition 7: integers, rounded upwards |
| `chain1_ranges.cpp` | check C8: double precision with an a-priori rounding bound |
| `chain2_defects.py` | the same checks as `chain1_defects.cpp`: arbitrary-precision integers, Kronecker products, Lemma 6 |
| `chain2_scale.py`, `chain2_start.py` | C11 by Kronecker products, C12 in ball arithmetic with another formula for the plane |
| `chain2_final.py` | final inequality in ball arithmetic |
| `chain2_ranges.py` | check C8 in integer arithmetic, Lemma 8 |
| `test_inverse.py` | test of Lemma 6 in chain 2: noise in the start value of the approximate inverse |
| `test_points_degree0.py` | the defect of degree 0 at random points with 60 digits, without an approximate inverse |
| `test_points_box.py` | Pi D - 1, Pi E and the displacement at random points of the box with 50 digits |
| `chain1_points.py`, `test_small_family.py`, `test_integrate.cpp`, `test_normal_form.py` | tests that try to refute the bounds; they prove nothing |

`unpack.py` can also write families that are wrong on purpose (freq, mass, coef, theta1, phi1, phi2, phi3, phi3b, n1x2, collide). `verify.sh`
runs them in the stage `full` and expects the verdict FAIL. `logs/four_actions_chain1.log` and `logs/four_actions_chain2.log` are outputs of the last step of version 1
(four actions, no scaling) on the present bounds: 3 km passes, 3.5 km does not.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction. No human specialist has checked them.
