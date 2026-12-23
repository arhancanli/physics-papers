# Programs

Densities are energy densities; the unit is 2.7e14 g/cm^3 (G = c = 1). All programs use one thread and less than 200 MB.

| file | content |
|---|---|
| `prog1_lib.py`, `prog1_run.py`, `run_prog1.sh` | program 1: ball arithmetic (python-flint), variable log-enthalpy, polynomial with remainder interval on every step |
| `prog2.cpp`, `run_prog2.sh` | program 2: C++, intervals of doubles rounded outwards, variable pressure, Taylor steps with remainder over a verified box |
| `prog3_float.py` | program 3: floating point (24 digits), no error bounds, written separately in the first internal review; also computes the points of Figure 1 |
| `check_figure.py` | the points of Figure 1 once more, by a separate floating-point integration in other variables (scipy) |
| `check_algebra.py` | the identity for J in exact rational arithmetic, with a wrong polynomial as control |
| `check_theorem.py` | floating-point test of the comparison theorem on random balls; two controls where the conclusion must fail |
| `check_results.py` | reads the logs and compares programs 1, 2 and 3 with each other and with the values in the paper, Figure 1 included |
| `verify_all.sh` | runs everything, or single parts |

## How to run

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 reference            # checks the reference logs in ../logs against the paper (one second)
    sh verify_all.sh python3 algebra theorem controls float main2 radius2     # the quick parts
    sh verify_all.sh python3                      # everything; about one hour

The last line must be `RESULT verify_all PASS`. A C++17 compiler is needed for program 2 (set `CXX` to choose one). Set `OUT` to keep the logs in a folder of your choice.

All parts: `algebra theorem controls float cores3 figure main2 radius2 rest2 main1-bare main1-1 main1-1.5 main1-2 radius1`; `cores3` repeats Table 2 with program 3, `figure` checks Figure 1.

## Controls that must fail

- `dp/d eps <= 1/3` instead of 1 (parts `bare` with slope 3): both programs give C = 0.05168, and `check_results.py` must refuse this as the value 0.085128011.
- Crossed equations of state (`check_theorem.py crossed`): B is less dense than A only at low pressure, and the largest mass of B is smaller than that of A.
- Surface condition violated (`check_theorem.py surface`): A has a star of small mass, and no star of B with this mass is found.

## Assumptions

Program 1 relies on python-flint (Arb). Program 2 relies on IEEE double arithmetic without contraction (`-ffp-contract=off`) and on a relative error below 2e-15 of the exponential and logarithm of the system library. Both use the same unknowns, the same integral formula for the first step at the centre and the same splitting into three ranges of central pressure. The value 4.55467 of the Lane-Emden constant for index 3 is taken from tables; an error of ten per cent in it would not change any conclusion about the largest masses.
