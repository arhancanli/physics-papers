# Programs for "Condensation of the weakly repulsive Bose-Hubbard gas close to the free critical temperature, with explicit constants"

Python 3.12 or newer with the packages in `requirements.txt`. In this folder:

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4      # 4 = number of processes at a time; a few minutes; last line: ALL VERIFIED

`verify_all.sh` runs everything below, several programs at a time, writes the output to `out/` and compares it with the reference logs
in `logs/`. It ends with ALL VERIFIED only if every program succeeds and every control is refused. The logs contain no dates or running
times. On another computer the last printed digits may differ; what counts is the line that begins with RESULT.

## Programs that belong to the proof

Each statement is checked by two programs. They share no code, only the table `cases.txt` and the files in `certificates/`.

| statement in the paper | program A (ball arithmetic, Arb) | program B (double precision, stated slack) |
|---|---|---|
| Proposition 8.2: condensate for T <= T_0 | `condensate_ball.py` | `condensate_cells.py` |
| Proposition 9.4: exponential decay for T >= T_1 | `decay_ball.py` | `decay_double.py` |
| numerical constants of Sections 2, 7, 9; free critical temperatures | `constants_ball.py` | `constants_double.py` |

Program A is the proof of the inequality; every comparison is made between balls. Program B is an independent check with another
formula or another discretisation. It accepts an inequality only with a slack of at least 1e-7, but its rounding errors are only
estimated.

`cases.txt` contains the rows of Table 1 and the number of terms for Proposition 9.4.

## Certificates

`certificates/rho_R_U_X.json` belongs to one row. `cells` is a list of intervals of temperature `T = [T', T'']` with the excluded value
`s` and the shift `nu` of the trial state; its `g_cells` are intervals of g with the numbers `eta` and `xi` for the second bound of M_0; their
`M_cells` are intervals of M_0 with the multipliers `lam`, `alpha`, `omega` of formula (8.2). An empty list of `M_cells` means that no
state has such a g. The numbers T_m of the trial state are (T' + T'')/2, and 0.7 T'' on the last interval. The certificates were found by
a floating-point search, which plays no role in the proof.

## Controls

Called with the word `control`, each program is given false or unproved statements and must refuse all of them (output REFUSED, exit
status 1): U raised by 25 percent and 0.02, s halved, or T_0 raised by 30 percent, with the same multipliers; T_1 lowered by 5 percent; the
constants 610 and 300 replaced by smaller ones; altered inequalities in the test. The control of `constants_ball.py` also checks that the
same formulas accept the constants of the paper.

## Test that is not part of the proof

`tests/small_systems.py`: exact diagonalisation of rings with 3, 4, 5 sites and of the 3 x 3 torus at positive temperature; checks the
inequalities of the paper that hold in every finite volume. One version only, floating point. `verify_all.sh` runs it in three parts
(`1/3`, `2/3`, `3/3`; ten cases in all) and the control on the third part, so that each run is short and needs less than 300 MB.
