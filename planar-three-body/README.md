# Five billion years without collision for an open set of motions in a planar three-body problem with the mass ratios of Jupiter and Saturn: a computer-assisted proof

Arhan Canli. Version 1, December 2026.

| file | content |
|---|---|
| `planar-three-body.pdf`, `planar-three-body.tex` | the paper and its source |
| `data/` | the exact input: five files, 100 MB (see below) |
| `programs/` | two chains of programs, tests, `verify.sh`, `requirements.txt` |
| `logs/` | reference outputs |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

Programs: https://github.com/arhancanli/physics-papers

## What the paper proves

For the plane Newtonian problem of three point masses, with two fixed mass ratios that agree with those of Jupiter and Saturn to about six
digits, every motion that starts within 1 km (and 0.0167 / 0.0067 mm/s) of an explicitly given torus, near the orbits of the two planets
projected into one plane, runs for 5 billion years without collision and with semi-major axes and eccentricities inside printed limits;
the real planets are not among these starts.

During this time (in both directions) the motion stays within 1000 km (Jupiter) and 5000 km (Saturn), and 20 and 50 mm/s, of the torus as a set.
Velocities are relative to the centre of mass. Printed limits: distances from the central body 4.88 to 5.53 au and 8.71 to 10.38 au, distance of
the two planets at least 3.64 au, semi-major axes 5.19 to 5.22 au and 9.48 to 9.62 au, eccentricities 0.022 to 0.062 and 0.007 to 0.092.

## Limits

- A model: one plane, three point masses, Newton's law. No other planet, no inclination, no relativity, no mass loss of the Sun.
- The real planets do not belong to the set of starts. They are 1 to 2 million km away from the torus after both orbits are put into one plane.
  In space, whatever plane is chosen for the model, at least one of them moves more than 10 million km away from it in every revolution.
- Two fixed mass ratios, no intervals of masses.
- The torus is only approximately invariant. Neither an invariant torus nor quasi-periodic motion for the whole time is proved.
- The 1000 and 5000 km are the size of a bound, not a drift that was observed.
- The checks are complete for chain 1 and for chain 2. The two chains share the input, the equations and the text of the paper, but no code.
- The first full run of chain 2 failed, because of two faults in its programs (Section 6 of the paper). Both were repaired, and the whole chain was run again.
  `logs/chain2_first_run.log` is the output of the run that failed, with the older programs.
- Every part of the stage `full` of `verify.sh` has been run with these programs, part by part; the files in `logs/` come from these runs. As one single run
  the stage has not been carried out.
- No specialist from outside has reviewed the proof or the programs.

These sentences would be wrong or are not proved here: "the solar system is stable"; "Sun, Jupiter and Saturn are stable for 5 billion years";
"the motion stays within 1000 km of a quasi-periodic motion for 5 billion years"; "a KAM torus exists"; "the drift is at most 1000 km".

## Data

| file | content |
|---|---|
| `torus.npz` | the integers V of the theorem; the torus is 2^-120 times their Fourier sum |
| `frame.npz` | the terms of degree 1 in the actions, integers times 2^-105 |
| `degree2.npz`, `degree3.npz` | the terms of degree 2 and 3, double-precision numbers |
| `constants.txt` | masses, frequencies and the polynomial Theta, as hexadecimal floating-point numbers |

Array `mQ_cC` belongs to monomial number Q (exponents of I_1..I_4 in lexicographic order; Q = 0 only for the torus) and component C = 0, 1, 2, 3
(x1, x2, u1, u2; the velocities are i times these numbers). So V_1 .. V_4 of the theorem are `m0_c0` .. `m0_c3` in `torus.npz`. Modes: n1 from -K to K
(slowest), n2 from -U to U, n3 from -P to P (fastest), with (K, U, P) = (94, 50, 26), (66, 36, 20), (48, 28, 16), (37, 20, 13) for degree 0, 1, 2, 3.
A number is stored in the column of its mode, one byte per row, lowest byte first. `torus.npz`, `frame.npz`: 16 bytes, the highest bit is the sign, the other
127 bits are the absolute value. `degree2.npz`, `degree3.npz`: 8 bytes, a double h; the coefficient is h/sqrt(m_1) for C = 0, 2 and h/sqrt(m_2) for C = 1, 3,
rounded as `programs/unpack.py` says. That program writes `family.bin` (390 MB), SHA-256 47d661477da0729a7b3f61274977fb37321c8a6ec50814baa17c13210a48d43e, which all programs read.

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

Only `full` repeats the proof. The bounds of C0 (components u1, u2) and C7 change with the machine by up to about ten per cent, those of degree 4 by less than 0.1 per cent,
because an approximate inverse starts from double precision; every run proves its own bounds.

The final inequality of chain 2 alone takes seconds: `python3 programs/chain2_final.py logs/chain2_norms.json 1 5000000000` (km, years) reads the integer bounds
that `chain2_defects.py` wrote in the full run (2 hours 41 minutes, 6.7 GB).

Any problem, also a missing Python, ends with a line `FAILED: ...` and exit code 1. Single parts: `sh programs/verify.sh python3 degree2 out`
and so on, see the end of `verify.sh`.

| program | role |
|---|---|
| `chain1_defects.cpp` | checks C0 to C4, C6, C7: 128-bit integers, number-theoretic transforms, Lemma 5 |
| `chain1_final.py` | final inequality, C5, C9, C10, Proposition 7: integers, rounded upwards |
| `chain1_ranges.cpp` | check C8: double precision with an a-priori rounding bound |
| `chain2_defects.py` | the same checks as `chain1_defects.cpp`: arbitrary-precision integers, Kronecker products, Lemma 6 |
| `chain2_final.py` | final inequality in ball arithmetic |
| `test_inverse.py` | test of Lemma 6 in chain 2: noise in the start value of the approximate inverse |
| `chain2_ranges.py` | check C8 in integer arithmetic, Lemma 8 |
| `test_points_degree0.py` | the defect of degree 0 at random points with 60 digits, without an approximate inverse |
| `chain1_points.py`, `test_small_family.py`, `test_integrate.cpp`, `test_normal_form.py` | tests that try to refute the bounds; they prove nothing |

`unpack.py` can also write families that are wrong on purpose (freq, mass, coef, theta1, phi1, phi2, phi3, phi3b, n1x2, collide). `verify.sh`
runs them and expects the verdict FAIL, with one exception that the paper explains: a change of one coefficient of degree 3 by 0.1 per cent
(phi3) is small enough to pass, a change by 10 per cent (phi3b) is not.

## Use of AI tools

The proofs, programs and internal checks in this paper were produced by AI systems under the author's direction.
