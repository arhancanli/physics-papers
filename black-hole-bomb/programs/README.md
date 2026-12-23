# Programs

Units G = c = M = 1; b = sqrt(1-a^2); Om = a/(2(1+b)); s = mu/Om; nu = (2w^2-mu^2)/k with k = sqrt(mu^2-w^2).

| file | content |
|---|---|
| `wronskian.py` | program W: Wronskian in ball arithmetic (python-flint); 1/r series with a Volterra bound, Taylor steps, horizon series |
| `fraction.py` | program F: Leaver's continued fraction in an own ball arithmetic on Python integers, tail bound for all n |
| `identities.py` | exact proof of the algebraic identities of the paper |
| `points.py` | certified modes (`check`), claims that must be refused (`controls`), computation of the centres (`make`) |
| `signs.py` | the two points that fix the sign of the rate in the region theorems |
| `clouds.py` | critical masses, and the proof that the radial function has no zero there |
| `region_f1.py` | region program F1: continued fraction, Taylor models in ball arithmetic |
| `region_f2.py` | region program F2: continued fraction, written separately from F1, double precision with rounding bounds |
| `region_o.py` | region program O: differential equation, no continued fraction, double precision with rounding bounds |
| `interval_1.py`, `interval_2.py` | largest rate over an interval of masses: F1 + F, and O + W |
| `plain.py`, `compare.py` | plain numbers without error bounds; comparison with other work |
| `figure_data.py`, `check_paper.py` | coordinates of the figure; numbers printed in the paper against the logs |
| `verify_all.sh` | runs everything in independent parts |

Data in `data/`:

- `points.json`: centres of the nine discs (45 decimals).
- `region_f1.jsonl`, `region_f2.jsonl`: one line per column of cells. A cell has the centre `b`, `s`, the polydisc radii `H`, the reference value `n` and slopes `g` of nu, the radius `rho` of uniqueness, the radius `r` in which the zero lies, the side `z` of the threshold and the truncation index `N`. The programs certify every cell again and check that the cells cover the rectangle and are linked.
- `nu_ref.json`: coefficients c_ij of the reference function of the paper.
- `rate_polynomials.json`: for each spin a list of pieces; on |s-s0| <= h the rate is Im w = sum_j c_j T_j((s-s0)/h), with T_j the Chebyshev polynomials, up to the error stated in the paper.

The programs W and F, and the region programs F1, F2 and O, do not import each other. `interval_1.py` uses F1 and F, `interval_2.py` uses O and W.

Environment of `verify_all.sh`: `OUT` (folder for logs and resumable state), `SECS` (length of one piece of the long parts, default 60), `BETWEEN` (command run before each piece), `LOGS` (logs used by the part `paper`).
