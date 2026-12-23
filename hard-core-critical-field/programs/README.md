# Programs

`sh verify_all.sh [python] [processes]` runs all pieces of `pieces.txt`, writes `out/`, and prints ALL VERIFIED only if every piece has
finished, every condition in `judge.py` holds, and every control is refused. Without a working Python with the packages in
`requirements.txt` it stops with FAILED and exit status 1. Running time: about 6 minutes with one process, below 500 MB each.
`logs/` contains the output of our run. Times, memory and last digits differ from machine to machine.

| program | what it does | used in a proof |
|---|---|---|
| `constants_ball.py` | nu_3, a_3, H_0 (Proposition 2.4) in ball arithmetic; `control`: three false statements must be refused | yes |
| `constants_integer.py` | the same with integers and directed rounding, by other formulas; `control` as above | yes |
| `figures.py` | data of Figures 1 and 2 | no |
| `tests/one_protocol.py` | the measurement protocol of Sections 4, 5 round by round, ring of 4 | no |
| `tests/one_measurement.py` | the moments of Lemma 4.2; Theorem 2.1 on small lattices | no |
| `tests/one_flux.py` | Section 7: holonomy lemma, flux inequality, duality | no |
| `tests/two_protocol.py` | the protocol on the 2 x 2 x 2 torus and the ring of 6, with controls | no |
| `tests/two_diagonalisation.py` | Gaussian domination, Theorem 2.1 (search for violations), Lemma 8.1, with controls | no |
| `tests/two_sizes.py` | Lemma 6.1, Table 2, a control for Gaussian domination | no |
| `tests/two_flux.py` | Section 7 again: 900 minimisations, control with a wrong sign | no |

The sets `one_*` and `two_*` were written separately and share no code. Tests are in floating point and prove nothing.

The control "price dropped" of `two_diagonalisation` leaves out the damping factor of Theorem 2.1 as well. `two_flux` and `one_flux` stop
starting new minimisations after 420 and 200 seconds; on a slow machine there are fewer than the 900 and 270 runs of our logs.

Controls that did NOT fail, as reported in Section 10 of the paper: the price in Theorem 2.1 divided by 1.3 (`one_measurement`,
"price divided by 1.3 is violated: False"); 0.8|h|^2 in Gaussian domination (`two_diagonalisation`); the reversed order of the rounds on
the ring of 6 hardly changes the result (`two_protocol`, "timeorder"). So the constants of Theorem 2.1 are not tested sharply.

Names in the output: h = xi of the paper in the tests of Gaussian domination; mu, s, W0, Omega, Z, lambda as in Section 5; "j" = j_d.
