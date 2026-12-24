# Programs

`sh verify_all.sh [python] [processes] [output folder]` runs all pieces of `pieces.txt`, writes `out/`, and prints ALL VERIFIED only if every
piece has finished, every condition in `judge.py` holds, and every control is refused. Without a working Python with the packages in
`requirements.txt` it stops with FAILED and exit status 1. Running time: about 10 minutes with one process, below 500 MB each.
`logs/` contains the output of our run. Times, memory and last digits differ from machine to machine.

| program | what it does | used in a proof |
|---|---|---|
| `one_table.py`, `two_table.py` | the 30 thresholds H_0(T,g) of Table 1 and Figure 1 (parameters in `table.json`), ball arithmetic, two methods; `control`: eight entries with c x 1.15 must be refused | yes |
| `one_polynomials.py`, `two_polynomials.py` | Lemma 12.3 (polynomials in `polynomials.json`): intervals on a mesh; balls and tangents; `control`: T = 1.62 must be refused, in program one also 0.99 p | yes |
| `one_constants.py`, `two_constants.py` | a_3*, a_2*, the upper bounds H_1: exact integers and intervals; balls; `control`: five false statements must be refused | yes |
| `tests/one_protocol.py` | the protocol of Section 7 round by round, ring of 4, T > 0; the information bound of Lemma 5.3 | no |
| `tests/one_correlations.py` | Lemma 12.2 on exact Gibbs states, 2 x 2 x 2 | no |
| `tests/one_plaquette.py` | Lemmas 6.1 and 6.4 | no |
| `tests/one_smooth.py` | the calculus of Section 10 on long tori | no |
| `tests/one_closing.py` | the exact computation (11.3) as an identity between matrices | no |
| `tests/two_records.py` | the protocol of Section 7 record by record, with entropies | no |
| `tests/two_matrix.py` | the inequalities of Section 7 between matrices, 4 x 4 x 4 | no |
| `tests/two_protocol.py` | the protocol of Section 10 on the ring of 4 | no |
| `tests/two_smooth.py` | the calculus of Section 10, field and weight depend on both coordinates | no |

The sets `one_*` and `two_*` were written separately and share no code; `table.json` and `polynomials.json` are common data. Tests are in
floating point and prove nothing. Names: E_2, E_3 in the programs are Y_2, Y_3 of the paper.

What the tests do not show: on lattices that are small enough for exact diagonalisation the explicit bound (Theorem 7.2) is empty, because of the
price of the mode of momentum zero. The sizes in `one_smooth` and `two_smooth` are too small for the asymptotic regime of Section 10; the first
shows that the errors fall. A weak control: reversed order of the rounds in `one_protocol` at T = 0.4 changes the result only by a factor 5.
