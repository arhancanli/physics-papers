# Programs for "Energy at finite twist and many-body gaps in exactly flat bands with attraction"

Python 3.10 or newer with the packages in `requirements.txt`. In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4      # 4 = number of processes at a time; a few minutes; last line: ALL VERIFIED

`verify_all.sh` runs the 107 pieces listed in `pieces.txt`, writes the output to `out/` and compares it with the reference logs in `logs/`.
Every piece is an independent run with fixed random numbers and needs less than 250 MB of memory and a few seconds, the two searches with M = 7
about half a minute. After an interruption
call the script again: finished pieces are kept. Delete `out/` to start from the beginning. Single pieces are run by
`sh verify_all.sh python3 1 NAME ...`. The last line is ALL VERIFIED only if all pieces have finished, every program succeeds, every control is
refused, every log agrees with `logs/`, and `collect.py` finds that the two programs agree. The comparison with `logs/` asks for the same words,
equal whole numbers, and decimal numbers that agree up to 0.001; a log that differs counts as a failure. There is one exception: the end points of
`descent.py` may differ more on other computers. Such a log is reported and counted separately; what counts there is "not below 1".

The programs import each other from this folder. The option `-I` of Python therefore cannot be used; all programs but `lemma.py` and `blocks.py`
would stop at their imports. `PYFLAGS=-B sh verify_all.sh python3 4` avoids the folder `__pycache__`.

The programs are floating-point illustrations. They are not part of the proofs.

| program | what it does |
|---|---|
| `inputs.py` | the models and the random frames and graphs; the only file that both main programs share |
| `holes.py` | program 1: particles a and holes h, bit strings, band from the twisted sum over images, sum of squares (2.2) |
| `electrons.py` | program 2: electrons, tuples, band from Bloch vectors at shifted momenta, Hamiltonian (1.2); for frames the double commutator (7.1); also the data of Figure 1(b) |
| `lemma.py` | Lemma 3.1 and the first step of Lemma 3.3 on the 16-dimensional Fock space |
| `matching.py` | the finite-dimensional facts in the proof of Theorem 1.8: Section 7.2, Lemma 7.2 (uses one function of `electrons.py`) |
| `ferromagnet.py` | Proposition 6.2 on small rings and the 3x3 lattice (uses `holes.py`) |
| `path.py` | the inequalities (3.6) and (3.8) with all phases, on small rings (uses `holes.py`) |
| `blocks.py` | Theorem 1.6 block by block: lambda_ij, phases and blocks with two or more broken pairs (third program, uses none of the others) |
| `chern.py` | a topological band with Chern number of modulus 1, with the operators of `holes.py` and of `electrons.py` |
| `descent.py` | search for a counterexample to Conjecture 1.9 (uses `electrons.py`) |
| `collect.py` | compares the energies of the two programs and counts the random frames |

| pieces | tested statement |
|---|---|
| `*_twist_*` | energies at twist theta, lower bound (1.4), formula (3.17), one-pair energy (5.4), Propositions 5.1 and 5.2 |
| `*_graph_*` | Theorem 1.6 for random weighted graphs with parallel edges, phases and site weights; for M >= 4 only lambda_2 is seen here, see the text after (1.11) |
| `blocks_*` | Theorem 1.6 and Section 6.2, 6.3: D is conserved, lowest level lambda_ij for abs(D) = 2, not below the smallest lambda_ij in D for abs(D) >= 4 |
| `chern_*` | Conjecture 1.9 for a topological band; the statement at the end of Section 3 on E_n(pi,0) below E_n(0) |
| `*_random_*`, `*_near_*`, `descent_*` | Conjecture 1.9; for frames with M = 4 Theorem 1.8 |
| `ferromagnet` | Proposition 6.2 |
| `matching` | proof of Theorem 1.8 |
| `control_*` | wrong statements; the program must print REFUSED and end with exit status 1 |

Controls: `control_blocks` (phase of one electron instead of a pair in (1.10)), `control_lemma` (wrong gap in Lemma 3.1), `control_path` (phase of one electron instead of a pair at the seam),
`control_matching` (Lemma 7.2 without the condition on the sum),
`control_disconnected` (assumption (A4) fails), `control_nonuniform` (uniform pairing fails), `control_rank_two_*` (Conjecture 1.9 for
projections of rank two), `control_one_pair_*` (the sharp constant of the curvature used at finite twist).
