# Programs for "Stable polynomials and convexity of the energy in the particle number"

No step of a proof in the paper depends on a computer. The programs test the theorems and enclose the examples. They share no code.

| file | method | what it checks | time |
|---|---|---|---|
| `words_exact.py` | polynomials with fractions; Sturm chains; energies enclosed by exact elimination | the inequality at imaginary time for 300 products of random hopping and repulsion steps; the pair inequality, the bound for the second moment and the bound for the condensate on groups with four elements; the examples of Proposition 1.2 and the star of Theorem 4.1; the values in Figure 1 | 5 to 30 s |
| `fock_float.py` | matrices in the occupation basis in double precision; the examples once more with integer characteristic polynomials | all inequalities for random systems, also with hard cores on some sites; hard cores with neighbour coupling; the formula for two bosons; the trap on the line; Z_N^2 >= Z_(N-1) Z_(N+1) and general convex on-site terms (observed, not proved) | 5 to 30 s |

Both print a table (lines `TAB`) with the condensate fractions quoted in Section 7. `verify_all.sh` compares the two tables.

Controls: `words_exact.py control X` with X = `attraction`, `neighbour`, `signs`, and `fock_float.py control X` with the same names or `delta-above`, `delta-below`, run the same tests with one hypothesis altered. Each must find violations; it then prints `REFUSED` and ends with exit status 1.

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3

`logs/` has the reference output (Python 3, numpy, scipy). The last digits of rounding errors may differ on another machine.
