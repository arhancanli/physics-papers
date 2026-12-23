# Programs

`sh verify_all.sh [python]` runs everything, one program at a time, one thread, below 200 MB, in about a minute. It needs Python 3 with
numpy and scipy (`requirements.txt`) and stops with FAILED and exit status 1 if they are missing. The last line is ALL VERIFIED only if every
test passes and both controls are refused. New logs go to `out/`; the logs of our run are in `logs/`.

All programs work in floating point arithmetic. They are tests; the proofs are in the paper and do not use them. Groups a and b were written
separately and share no code. The same holds for n1 and n2.

| program | what it tests |
|---|---|
| `a1_chains_and_flux.py` | Lemmas 5.2 and 5.3 and the upper bound for a bar, chains of 3 and 4 rotors; Theorem 2.2 with a scalar matter energy |
| `a2_layers_and_constants.py` | the same lemmas for 3 layers of 2 rotors; printed constants; derivatives of the cut-off function |
| `a2_layers_and_constants.py control` | control: contacts of strength J/4, where Lemma 5.2 does not apply. Must be refused |
| `b1_ring_of_four.py` | Theorem 2.2: flux coupled exactly to a ring of 4 rotors, state built and followed in time |
| `b1_ring_of_four.py control` | control: insulating rings (U/J = 6, 12) and J = 0, where the flux is lost. Must be refused |
| `b2_islands.py` | Section 6 for two islands and two bars; Lemma 5.2; the dyadic sum in Lemma 5.3; Proposition 2.5(b); constants |
| `n1_numbers.py`, `n2_numbers.py` | Table 1 and the capacitances of Section 8.2 by quadrature and by a closed form; limit and size of Proposition 2.3; the same against the exact error for a scalar energy |
