# Programs for "Strictly positive superfluid stiffness in the ground state of the Bose-Hubbard model at weak repulsion"

Python 3.12 or newer with the packages in `requirements.txt`. In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4      # 4 = number of processes at a time; a few minutes; last line: ALL VERIFIED

`verify_all.sh` runs everything below, several programs at a time, writes the output to `out/` and compares it with the reference
logs in `logs/`. It ends with ALL VERIFIED only if every program succeeds and every control is refused. The comparison
(`compare_logs.py`) asks for the same words and for numbers that agree up to 1e-7 absolute plus 1e-6 relative, because the last digits
depend on the computer and the libraries. What counts is the line that begins with RESULT or REFUSED.

## Programs that belong to the proof

Proposition 2.2, condition (C) for the 11 columns of Table 1, is checked by two programs. They share no code, only `cases.txt`.

| program | method |
|---|---|
| `condensate_ball.py` | cells of the Brillouin zone, ball arithmetic (Arb) |
| `condensate_integer.py` | exact convolution of a rounded distribution function, integers only |

They are the programs of the companion paper with g0 = max(0, 1 - U0 rho/(4d)) at every density. The columns "least margin" and
"margin/Theta" are lower bounds for the difference of the two sides of (C) and for this difference divided by the free number Theta;
the programs stop as soon as the sign is certain. The other certificates that the proof uses are published with the companion paper.

Controls: both programs must refuse s + 0.04 in the nine columns that are not in the companion paper, and U0 = 9.6 (d = 3) and
U0 = 3.8 (d = 2) in the other two.

## Tests that are not part of the proof

Floating point, exact ground states on small lattices, in the folder `tests/`. Called with the word `control`, each program tests a
wrong variant, which must fail (output REFUSED, exit status 1).

| program | what is tested | wrong variant |
|---|---|---|
| `stiffness_response.py` | Theorem 1.1 with the stiffness from perturbation theory | longitudinal profile; bound times 4 |
| `stiffness_differences.py` | the same with separate code, also by differences of the energy; Lemma 5.1 | longitudinal profile |
| `two_copies.py` | Section 3 with two copies written out | none (prints the response for weights that are not a flow) |
| `mixed_form.py` | Proposition 3.2 with separate code | longitudinal profile; weights that are not a flow |
| `finite_twist.py` | Lemma 5.1; dependence on the flux in the insulator | bound times 4 |
| `infrared_twist.py` | inequality (5.9) and formula (5.10) with exact traces | overlap times 1.1 |
| `energies_twist.py` | positivity and sum formula in Section 5.2 | wrong sign of the excess energy |
| `exchange.py` | the equality in (6.8) by enumeration of paths | every hop as a cluster of its own |
| `finite_size.py` | the numbers of Remark 4.1 | none |

`box.py` and `stiffness_differences.py` are two separately written libraries for exact diagonalisation. The limits in Sections 5.3 and
5.4 have no numerical test.
