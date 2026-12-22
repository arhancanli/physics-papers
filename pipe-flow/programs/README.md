# Programs

| file | purpose | trusted? |
|---|---|---|
| `program1.py` | proves V > 0 and E > 0 for every certificate, ball arithmetic, Bernstein form in alpha | yes |
| `program2.py` | the same with separate code: exact rational forms, floating point with error bounds, Taylor form in alpha | yes |
| `assemble.py` | exact rational check that the accepted boxes and the energy bound cover all n, all alpha, 0 < Re <= 3000 | yes |
| `cover2.py` | second cover check, written separately, with another energy bound | yes |
| `generate.py` | finds the boxes and the matrices F | no, not needed for the check |
| `controls.py` | unstable flows must be refused, stable neighbours accepted, by both programs | control |
| `eigenvalues.py` | compares eigenvalues with two other methods and with published values | control |
| `verify_all.sh` | runs everything; the parts are independent and can run in parallel | |

A statement that both programs accept a certificate is a statement about that box. The theorem needs in addition Lemmas 1 to 9 of the paper.

## Data
`boxes.jsonl`: the boxes found by the search. `certificates/sNN.jsonl`: one line for each certificate of strip NN:
`id, kind` (`axi` for n = 0, `pipe` for n >= 1), `n`, `box` = [alpha1, alpha2, Re1, Re2] as exact fractions, `p, q`, the size `N` of F and
the position `at` of F in `certificates/sNN.npy` (single precision, little endian). F is stored as a real N x N matrix G:
F_ij = G_ij + i G_ji for i > j, F_ii = G_ii, F_ji = conjugate of F_ij. For n >= 1 the first p indices belong to y+, the last p to y^w.

`generate.py boxes boxes.jsonl` recomputes the matrices with LAPACK. Another machine will give slightly different matrices. That does not matter:
any F that both programs accept proves the statement for its box.

## Re-running parts
    python3 program1.py s07        # writes logs/p1_s07.jsonl
    python3 program2.py s07        # writes logs/p2_s07.jsonl
    python3 controls.py
    python3 eigenvalues.py
    python3 assemble.py            # after all strips; assemble.py reference_logs uses the stored results
    python3 cover2.py

Tested with Python 3.12.13, NumPy 2.5.4, SciPy 1.18.1, mpmath 1.4.1, python-flint 0.9.0 on macOS (Apple silicon). Program 2 assumes IEEE double
precision and a classical (not Strassen-type) matrix product in the linear algebra library.
