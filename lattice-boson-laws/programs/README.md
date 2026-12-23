# Programs for "Density correlations and excitation gaps of lattice bosons with on-site repulsion"

No step of a proof in the paper depends on a computer. The programs test the statements and check the examples. They share no code.

| file | method | what it checks |
|---|---|---|
| `fold_exact.py` | fractions only, standard library | the signs of the fold and the two expectation values behind Theorem 5, for all 256 patterns of four sites; Theorem 5 for 200 products of random hopping and repulsion steps at fixed N and for 60 thermal states of hard cores; the trace inequality for the same 60 systems; Theorem 2 for 40 integer Hamiltonians, eigenvalues enclosed by Descartes' rule; all numbers in Table 1; the triangle; the complete graph with 3 to 5 sites |
| `fold_numeric.py` | matrices in the occupation basis, double precision, numpy | Theorems 1, 2, 5 and the corollary on fluctuations for 600 random ground states (soft, hard, mixed); the Hamiltonian of two copies written down in the basis of P and M: signs, spectrum, lowest levels of both sectors; Theorem 5 for 120 thermal states; the trace inequality; rings with 4 to 9 sites; the examples again |

Both print the numbers of Table 1 (lines `TAB`), and `verify_all.sh` compares them. `fold_numeric.py figure` prints the coordinates of the dots in Figure 1.

Controls: `fold_exact.py control X` with X = `attraction`, `neighbour`, `signs`, `canonical`, and `fold_numeric.py control X` with the same names or `integer-filling`, run the same tests with one hypothesis altered. Each must find violations; it then prints `REFUSED` and ends with exit status 1.

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3

`logs/` has the reference output (Python 3.12, numpy 2.5). The last digits of rounding errors may differ on another machine. Peak memory is far below 600 MB; both programs check it.
