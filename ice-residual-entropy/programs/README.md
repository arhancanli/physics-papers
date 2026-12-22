# Programs for "Two-sided bounds for the residual entropy of hexagonal and cubic ice"

Python 3.10 or newer with the package in `requirements.txt`, and a C++17 compiler with 128-bit integers (clang or gcc). In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 1           # 1 = parts at a time; last line: ALL VERIFIED
    sh verify_all.sh python3 1 small     # without the four large runs; last line: SMALL PARTS VERIFIED
    sh verify_all.sh python3 1 rerun31   # only the two runs with N = 31, 3.7 GB of memory; last line: BOTH RUNS WITH N = 31 REPRODUCED

`verify_all.sh` compiles the programs into `out/bin`, runs independent parts, writes `out/NAME.log` and compares each log with `logs/NAME.log`,
character by character. It can be stopped at any time; a second start repeats only the parts that are not finished. A part takes from a second
to a few minutes with two threads. Exit code 0 means that the claim is proved by the run, 1 that it is refused. The largest runs need 0.93 GB (upper bounds) and 0.6 GB (lower bounds) of memory.

| file | content |
|---|---|
| `lower_a.py`, `lower_a.cpp` | lower bound, program A: loop form, double precision, non-negative numbers only, margin 1e-11 |
| `lower_b.py`, `lower_b.cpp` | lower bound, program B: arrows, 64-bit integers rounded in the safe direction, decimals by exact comparison |
| `columns.json` | the 20 earlier columns for each network (Figure 2 of the paper) |
| `order_a.py`, `upper_a.cpp` | upper bound, program A: order of the oxygens from the bond lists; exact 64-bit integers with overflow test |
| `order_b.py`, `upper_b.cpp` | upper bound, program B: order of the oxygens from the crystal coordinates; exact 64-bit integers with overflow test |
| `order_c.py`, `upper_c.cpp`, `upper_c.py` | upper bound, program C: single precision, only a confirmation of program A for N = 31 (Proposition 1.2) |
| `n31_runs.txt` | the results of the two runs of program A with N = 31: fractions and largest entries |
| `n31.py` | the decimals of Proposition 1.2 from these fractions, and the proof that the runs did not overflow; it does not repeat the runs |
| `upper.py` | runs program A or B for the upper bound and checks the claimed decimals in exact integers |
| `digits.py` | reads the logs of programs A and B and checks the decimals of the lower bounds and of the upper bounds with N = 29 |
| `table.py` | reads the logs of `table_a` and `table_b` and checks that every entry of Table 5 is correctly rounded up |
| `networks.py` | the networks from crystal coordinates, finite crystals, exact counts |
| `definitions.py` | the bond lists of the paper against the coordinates; the loop form; both inequalities on small graphs |
| `trace.py` | the matrices of both upper-bound programs against exact counts on finite crystals |
| `square.py` | the same two methods for square ice, where the answer is known |
| `fourcover.py` | the counterexample to the inequality for four-fold covers (Section 8) |
| `fourcover_b.py` | the five bounds (8.2) of the counterexample a second time; shares no code with `fourcover.py` |
| `fourcover_random.py` | the 400 random graphs of Section 8, which show no violation |

Programs A, B and C of each bound share no code. `order_b.py` and the tests use `networks.py`; programs A do not.


## Controls

The parts `control_...` are wrong inputs. `verify_all.sh` accepts them only if they are refused:

| part | wrong input |
|---|---|
| `control_columns_a_H`, `_a_C`, `_b_H`, `_b_C` | columns on both sides of the new column; the formula would give a value above the proved upper bound |
| `control_sector_a`, `control_sector_b` | 6 instead of 7 arrows up on a cylinder with 15 cut bonds; the value lies below the proved lower bound |
| `control_entry` | one entry of the result vector doubled; the claimed decimals no longer follow |
| `control_trace` | one bond of Ih moved by one cell in program A; the direct count on the crystal sees it |
| `control_table` | every entry of Table 5 larger by one unit of its last digit |
| `control_overflow` | start vector multiplied by 2^40; the overflow test stops the run |
| `control_digits` | every printed bound made sharper by one unit of the last digit; none of them is proved by both programs |
| `control_n31` | the same for the two bounds with N = 31 |
