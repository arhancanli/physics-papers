# Programs for "Phase order at arbitrary offset charges and Coulomb blockade in Josephson junction arrays"

Python 3.12 or newer with the packages in `requirements.txt`. In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4      # 4 = number of processes at a time; a few minutes; last line: ALL VERIFIED

`verify_all.sh` runs the 44 pieces listed in `pieces.txt`, writes the output to `out/` and compares it with the reference logs in `logs/`.
Every piece is an independent run with its own fixed random numbers, about 10 seconds of processor time and 250 MB of memory at most. After an
interruption call the script again: finished pieces are kept. Delete `out/` to start from the beginning. Single pieces are run by
`sh verify_all.sh python3 1 NAME ...`. The last line is ALL VERIFIED only if all pieces have finished, every program succeeds and every
control is refused. The comparison (`compare_logs.py`) asks for the same words, equal whole numbers, and decimal numbers that agree up to
0.003, because the last digits of floating-point results depend on the computer and the libraries. What counts is the line that begins
with RESULT or REFUSED.

## Programs that belong to the proof

They certify I_2^(-2) > 2.41, I_3^(-2) > 4.82 and (2 W_3)^(-1) > 1.97 (formula (1.5)). They share no code.

| program | method |
|---|---|
| `constants_ball.py` | integrals over Bessel functions in ball arithmetic (Arb), enclosures from both sides; also the numbers of Table 1 and in (1.7) |
| `constants_walk.py` | return probabilities of the simple random walk, integers only, explicit tail bounds |

Controls: 2.42 and 4.83 are certified to be too large by both programs; so is 1.98 by the first and 2.04 by the second.

## Tests that are not part of the proof

Floating point, exact diagonalisation of small arrays with finitely many charge states (sum of n_x^2 at most 18 on the 3x3 torus, 20 on the
cube, 40 to 120 on the rings). Cases in which the states next to this cut-off have too much weight are skipped; the logs give their number. On
the torus and the cube the ratio E_C/E_J is therefore at least 2.4 and 1.5; smaller ratios are tested on rings only.

`ground_states.py` and `gibbs_states.py` print the inequalities of the paper (lines "claim") and wrong variants of them (lines "wrong"). A
piece fails if a claim is violated. `collect.py` adds up all pieces and fails unless every wrong variant is violated in some case. The other
programs test wrong variants when they are called with the word `control`; then they must fail (output REFUSED, exit status 1).

| program | what is tested | wrong variant |
|---|---|---|
| `tests/ground_states.py` | T = 0: Theorem 1.1, Lemma 3.2, (1.9), (1.10), (5.2), (5.6), (6.5), (7.1); the number in Remark 1.5 | constants changed by factors 2 to 4; (1.9) for an additional charge |
| `tests/gibbs_states.py` | T > 0: Theorem 1.1, (1.9), (4.4), (5.2) | constants changed; charges restricted to 0 and 1 |
| `tests/unit_charge.py` | T > 0, imaginary time: the step (6.3) | half the right side |
| `tests/two_copies.py` | Section 5.1 with two copies of a ring of 3 written out (`twist`); Lemma 3.1 with finite phases (`phases`) | weights that are not of the form (5.1) |
| `tests/three_levels.py` | Proposition 8.1 and Lemma 3.1 on one bond | sites outside the condition (8.1) |

`tests/arrays.py` is the library of the first four tests. `units.py` contains the conversions of the numerical values from the
literature in Section 1.6. Every inequality is tested by one program only; the tests do not replace the proofs.
