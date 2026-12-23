# Programs

Run everything with `sh verify_all.sh python3`. The last line must be `RESULT verify_all PASS`.
Each part is independent, uses one processor core and less than 300 MB.
A part or a group: `sh verify_all.sh python3 NAME`, with a name from the first or the second column.

| group | part | program | what it does | time |
|---|---|---|---|---|
| `proof` | `a_torus`, `a_plane` | `verify_a.py` | program A: exact rational numbers and ball arithmetic | 10 s each |
| `proof` | `b_torus`, `b_plane` | `verify_b.py` | program B: interval arithmetic with 60 digits | 30 s each |
| `proof` | `c_torus`, `c_plane` | `verify_c.py` | program C: ball arithmetic, Gershgorin discs; written for the internal review from the text of the proof | 10 s each |
| `controls` | `controls_a`, `controls_b`, `controls_c` | `controls.py` | 52 altered certificates, eleven with other numbers and 41 malformed; each program must refuse all of them | 20 to 90 s each |
| `tests` | `torus_three`, `torus_four`, `torus_period9` | `check_torus.py` | the formulas of the paper against matrices built from the definition of the model, on seven small tori | 10 s each |
| `tests` | `plane` | `check_plane.py` | the same in the plane | 10 s |
| `illustration` | `ed_large`, `ed_small`, `ed_plane` | `illustrate_ed.py` | lowest positive energies by exact diagonalisation | 5 to 60 s each |

Only `proof` belongs to the proof. `controls` shows that the three programs can say no. `tests` and `illustration` are floating point.

The three verifying programs share no code. They do share the formulas of the paper; that is why the group `tests` exists.
A verifying program ends with the return code 0 and a line `RESULT ... VERIFIED`, or with the return code 1 and a line `RESULT ... REFUSED` with a reason.
Each program first checks the form of the file and refuses at once what is not a complete certificate of the described form, or has `lam` below 9.
The constant `LEAST = 9` near the top of each program is this limit; `controls.py` lowers it in a copy for two of its files, to show that the inequalities fail there.
To check another certificate: `python3 -I -B verify_a.py FILE`. The format is described in `../certificate/README.md`.

`reference/` holds the output of each part, and `verify_all.sh` compares new output with it. The groups `proof` and `controls` must agree
character by character. The floating-point parts print thresholds or four digits and must end with `OK`; if a printed digit differs from
the reference, which can happen with another version of the numerical libraries, the script says so and does not count it as a failure.

Tested with Python 3.12, python-flint 0.9.0, mpmath 1.4.1, numpy 2.5.4, scipy 1.18.1.
