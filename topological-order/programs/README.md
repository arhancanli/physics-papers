# Programs

Python 3 with numpy, scipy and mpmath; `cluster24.py` also needs a C compiler (`cc`). Run all of them with

    sh run_all.sh            # or, with another command for Python: sh run_all.sh "python3 -I"

The output goes to `programs/output/`; compare it with `../logs/`. Digits at the level of rounding errors and running times will differ. Each program contains wrong variants (marked "control", "red control" or "WRONG") that must be refused. The logs were made with the files in this folder, copied to an empty directory. The only change made to them: in warnings of the numerical library the folder in front of `site-packages` was cut.

| Item of Appendix B | Programs |
|---|---|
| The constant c | `constant_exact.py`, `second_program.py c toric`, `clusters.py`, `printed_numbers.py` |
| Links | `constant_exact.py`, `clusters.py`, `second_program.py links`, `cluster24.py small`, `printed_numbers.py` |
| One cell (16 spins) | `clusters.py`, `second_program.py cell` |
| A cluster of 24 spins | `cluster24.py big` |
| Wiring | `wiring.py`, `second_program.py wiring` |
| Gadgets | `gadgets_series.py`, `gadgets_diagonalisation.py`, `second_program.py gadgets cross chain` |
| Singlets below the triplet gap | `printed_numbers.py` |
| The honeycomb model | `honeycomb_words.py`, `honeycomb_torus.py`, `printed_numbers.py` |
| The honeycomb model from its exact solution | `honeycomb_fluxes.py`, `honeycomb_fluxes_second.py` |
| Remark 7.10 | `honeycomb_walks.py` |
| Appendix A (doubled Fibonacci model) | `fibonacci.py`, `fibonacci_second.py`, `second_program.py fib` |

The proofs use a computer at one place only: the three values in the proof of Lemma 7.5 (`constant_exact.py`, `second_program.py c`).
`constant_exact.py`, `clusters.py`, `wiring.py`, `second_program.py`, `fibonacci.py` and `fibonacci_second.py` print numbers next to the expected ones; the others print PASS or FAIL.
