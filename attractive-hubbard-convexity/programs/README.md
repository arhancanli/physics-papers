# Programs for "Convexity of the ground-state energy in the number of pairs for the attractive Hubbard model"

No proof in the paper depends on a computer, except for the numbers given for the star with repulsion between neighbours, which `minors_exact.py` proves by exact arithmetic. The programs test the statements and check the examples. They share no code.

| file | method | what it checks |
|---|---|---|
| `minors_exact.py` | fractions only, standard library; states are matrices W, polynomials are sums of minors | the identities in the proof of Lemma 4 for 45 random states; the zeros of z -> F(X+zY) for 90 states, counted by Sturm's theorem; inequality (3.4) for 60 products of steps; the inequality behind Theorem 9 at finite times, 120 cases; Theorem 1 for 40 integer models with 3 or 4 sites, energies enclosed to 1e-9 (upper bound by a rational trial vector, lower bound by exact elimination); all examples of the table |
| `fock_float.py` | matrices in Fock space (Jordan-Wigner), double precision, numpy | Theorem 1 in all sectors for 600 random models with 2 to 5 sites, 200 of them with spin-dependent flux; Theorem 2 for 120 bipartite graphs with flux and random fields; Theorem 9 for 150 models; Theorem 6 for 60 states; the examples for 90 values of U and all examples of the table; one line about on-site repulsion, which no theorem covers |

Both print the energies of the examples (lines `TAB`), and `verify_all.sh` compares them. `fock_float.py figure` prints the numbers in Figure 1.

Controls: `minors_exact.py control X` and `fock_float.py control X` with X = `flux`, `neighbour`, `nonbipartite`, `repulsion` run with one hypothesis altered. Each must find violations; it then prints `REFUSED` and ends with exit status 3.

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3

The last line must be `ALL VERIFIED`. The script fails if Python or numpy cannot start. `logs/` has the reference output (Python 3.12, numpy 2). The last digits of rounding errors may differ on another machine. Peak memory is below 100 MB; both programs stop above 600 MB.
