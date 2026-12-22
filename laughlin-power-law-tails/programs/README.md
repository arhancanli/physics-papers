# Programs

The proofs in the paper do not depend on these programs, apart from the rational bound F(1) <= 9.77 (part 1) and the decimals of the droplet constant (part 4).

| program | arithmetic | what it does | control that must fail |
|---|---|---|---|
| `part1_exact.py` | exact rationals | Laughlin state for N = 3, 4, 5; Lemmas 4.1, 4.2 and 4.3; formula (3.8); the bound F(1) <= 9.77; the identities used in Section 4 | one coefficient of the state is damaged |
| `part2_pairs.py N ...` | floating point | Table 1; operators from the pair channels | none; its rows are compared with part 3 |
| `part3_densities.py N` | floating point | the same operators from density components; the inequalities behind Theorems 1.1 and 1.2 in 20 cases for each N | the sign of the coupling is reversed |
| `part4_kernels.py` | floating point | formula (3.9), Lemma 7.1, the integrals (7.9), the droplet constant, the numbers quoted after Theorem 1.1 | the linear term is left out of the Taylor expansion |
| `part5_dressing.py N` | floating point | Table 2: one dressing step for four kernels | the dressing is left out |

Parts 2 and 3 share no code. Parts 1, 3 and 5 each build the Hamiltonian in their own way.

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3

`verify_all.sh` runs everything for N <= 7, checks the exit codes (0 for a passed test, 1 for a refused control), compares the output with `logs/` and compares parts 2 and 3. It writes only to a temporary folder. The rows N = 8 and 9 of Table 1 are in `logs/part2_N8_N9.log`; `python3 -I part2_pairs.py 8 9` reproduces them in one to two minutes with 0.3 GB of memory.

The logs were made with Python 3.12, numpy 2.5.4 and scipy 1.18.1 on one thread. On another machine the last printed digit of a floating-point number may differ; `verify_all.sh` then prints a note and does not count this as a failure.

Notation: `q` is the number of flux quanta, `R` the radius of the sphere, `s = q/2`; the operators are restricted to total S_z = 0, which meets every multiplet.
