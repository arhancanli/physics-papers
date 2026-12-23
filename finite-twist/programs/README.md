# Programs for "The free energy cost of a finite twist for hard-core bosons at half filling"

| program | what it does | status of its output |
|---|---|---|
| `constants_1.py`, `constants_2.py` | m_2 and m_3' of Proposition 2.1, two separate methods | used in the proof |
| `zero_temperature_1.py`, `zero_temperature_2.py` | m_3 of Proposition 2.1, Propositions 12.3 and 12.4, the factors 0.62 and 0.54; ball arithmetic with the distribution function, and sums over a mesh | used in the proof |
| `every_size_1.py`, `every_size_2.c` | the lattice sums of Section 8.4 for Theorem 2.4 (every even L), by two programs without common code: tables in ball arithmetic and sums with an a priori bound of the rounding error; interval arithmetic with directed rounding, written from the text of the proof alone | used in the proof |
| `temperature_1.py`, `temperature_2.py` | c(T), Table 1, by two separate methods (Watson's integral and midpoint sums; exact numbers of closed walks and Chebyshev nodes), both in ball arithmetic | used in the proof |
| `temperature_3.py` | c(T) by a third method (distribution function), slightly smaller values | check |
| `simpler_form_1.py`, `simpler_form_2.py` | the simpler form of Section 10.7 for all T in (0, 1.45], by two separate methods; the second also computes the numbers at T = 0 a third time | used for the last paragraph of Section 10.7 |
| `constant_d2_better.py`, `section10_second.py` | the constant 0.0565 for d = 2 and the numbers for spin S (Sections 12.1 and 12.2; this was Section 10 in version 1) | used in the proof |
| `tests_energy.py`, `tests_constant.py`, `tests_pointer.py`, `tests_spin.py` | Propositions 3.1, 4.1, 5.1, 9.3 on small systems, with controls that must fail | test, floating point |
| `tests_lemma.py` | Lemmas 9.1 and 10.1 and the proof of Lemma 10.1 | test, floating point |
| `tests_winding.py` | moments, Falk-Bruch inequality, winding numbers, particle numbers | test, floating point |
| `tests_finite.py` | inequality (5.5) | test, floating point |
| `montecarlo.c` | Monte Carlo values of the stiffness for comparison; not run by `verify_all.sh` | no part of any proof |
| `check_paper.py`, `verify_all.sh` | compare logs and paper; run everything | |

Double-precision sums carry an outward allowance of 1e-9 or more; see the head of each program.

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify_all.sh python3 paper     # reference logs against the paper
    sh programs/verify_all.sh python3           # everything, about twenty minutes, below 700 MB
    cc -O2 -frounding-math -ffp-contract=off -o every_size_2 programs/every_size_2.c -lm && ./every_size_2 selftest
    cc -O2 -o montecarlo programs/montecarlo.c -lm && ./montecarlo 6 1.0 2000 20000
