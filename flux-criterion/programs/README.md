# Programs for "A criterion for no magnetic flux below an explicit applied field: two inequalities for the energy of lattice matter"

The proofs of the paper use no computer, apart from Lean (folder `../lean`). These programs compute the numbers of Table 1, Figure 1 and Example 7.3 and test the statements on small systems, in floating point.

| file | content |
|---|---|
| `criterion.py curve` | H_1(s), H_2(s) for s = g^2 a (Table 1, Figure 1) |
| `criterion.py trial` | trial fields with one flux quantum in a cell of up to 10 x 10 plaquettes for the function E = a M; the upper bound in Table 1 |
| `examples.py` | the ring of four sites of Example 7.2; half-filled electrons without field and with flux pi (Example 7.3): matrix against momentum sums, limit of large L |
| `second.py` | a second set, no code in common: Lemma 2.1 (the weights read off from the minimiser are admissible), Lemma 3.1 and Lemma 4.2 on 75 random fields, H_2 by another search, the vectors of the uniform field, the closed formula (5.2), the examples; one false version as a control |
| `verify_all.sh` | runs everything; with `logs` as second argument it only compares the reference logs with the table of the paper |
| `logs/` | reference output |

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3          # about one minute; last line: ALL VERIFIED

The upper bound in the table is the value of a trial field. It is an upper bound up to rounding errors; it is not an enclosure. Digits after the fourth can differ between machines.
Licence of the programs: Apache License 2.0. Text and figures: CC BY 4.0.
