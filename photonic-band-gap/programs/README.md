# Programs for "Complete photonic band gaps in explicit three-dimensional crystals"

    python3 -m pip install -r requirements.txt
    sh verify_all.sh python3 4 quick     # 4 = number of processes at a time; crystal A and the controls
    sh verify_all.sh python3 4 all       # everything

The last line has to be ALL VERIFIED. `verify_all.sh` compiles program 2, cuts the work into independent pieces of at most about a minute and
prints one line per piece; the output of each piece is in `out/`. A verified piece is marked in `out/done/` with a checksum of all programs
and data files and is not repeated. So after an interruption, or if single pieces ended with NOT DONE (for example for lack of memory), start
the same command again. If any program or data file is changed, all marks become invalid.

On one core of a laptop computer the job list `quick` takes about 5 minutes and `all` about 20 minutes. One process needs less than 1 GB of memory. The compiler is `$CXX` (default `c++`); on Linux the libraries are taken from `$LAP`
(default `-llapack -lblas`; `-lopenblas` also works).

## What each piece proves

| condition in the paper | pieces | program 1 | program 2 |
|---|---|---|---|
| (C1) symmetry of the coefficients; table = file in `coefficients/` | `data1_*`, `data2_*` | `sym`, `table` | `build`, comparison with `COEF` |
| (C2) bounds for eps | `data1_*`, `data2_*` | `rng` | `range` |
| (C3) majorant of 1/(eta-mu) | at the start of each piece of cubes | `major` | `major` |
| (C4), property (F) | `cubes1_*`, `cubes2_*` | `at` | `upper`, `lower` at the centre |
| (C4), property (V) | `cubes1_*`, `cubes2_*` | `vertex` | `upper`, `lower` at the eight vertices |
| (C5) the cubes cover the zone | `cover1_*`, `cover2_*` | `check_cover.py` | `check_cover.py` |
| the coefficient files are the functions defined in the paper | `definition` | `check_definition.py` | |

The digit after the first word is the number of the program, the letter is the crystal. `cubes1_B_0050` is program 1, crystal B, the 25 cubes that
begin with line 50 of `cubes/p1_B.txt` (lines are counted from 0); program 2 takes 50 cubes. A piece of cubes checks property (F) or (V) for
each cube of its part of the list. At the end `verify_all.sh` adds up the cubes of all pieces and compares the sum with the length of the list. The
two programs share no code; the table of integers was typed into both.

## Controls that must be refused

| piece | statement | tested at |
|---|---|---|
| `ctl1_low`, `ctl2_low` | crystal A, interval (0.4625, 0.5127) | k near (0.912, 0.557, 0), highest point of band 2 |
| `ctl1_high`, `ctl2_high` | crystal A, interval (0.4638, 0.5140) | k = (1/2, 1/2, 1/2), lowest point of band 3 |
| `ctl1_N`, `ctl2_N` | crystal N, 1/eps = 0.54 + 0.03 F_111, interval (0.600, 0.601) | k = (7/8, 7/8, 1/8) |
| `ctl1_M`, `ctl2_M` | crystal M, a crystal of the same family for eps <= 4 whose bands 2 and 3 overlap, interval (0.698, 0.702) | k near (0.942, 0.532, 0) |
| `ctl1_big`, `ctl2_big` | crystal A, interval of the theorem | two cubes that are too large for the test at the vertices |
| `cover1_*`, `cover2_*`, second line | the list covers the zone | the list without one needed cube |

In `low` and `high` the interval of the theorem is tested first at the same point and has to be proved there; in `ctl2_big` the same is done for the
centres of the two cubes. For M and N the conditions (C1) and (C2) are verified; only (C4) is refused. A refusal does not prove that there is no gap.

## Files

| file | content |
|---|---|
| `program1/cert1.py` (with `pwlib.py`, `structs.py`) | program 1: double precision with a slack in every inequality that exceeds the rounding error |
| `program2/cert2.cpp` | program 2: floating point proposes, the matrix inequalities are checked in exact integers |
| `check_cover.py` | condition (C5): exact check that a list of cubes covers the zone; with `control` one needed cube is removed first |
| `check_definition.py` | compares the definition printed in the paper with the coefficient files, vector by vector, and the closed formula of crystal A |
| `coefficients/*.txt` | all Fourier coefficients of 10000/eps for A, B, C and for the control crystals M and N; both programs compare their own tables with these files |
| `cubes/p1_*.txt`, `cubes/p2_*.txt` | the lists of cubes: centre and half side in units of 1/16384 (program 1) or 1/1024 (program 2), then 1 for property (F), 2 for property (V) |
| `logs/` | the output of the complete run with these files: the pieces of a crystal and a program joined into `p1_A.log` and so on, the controls, and the lines printed by `verify_all.sh` in `verify_all.log` |

In the logs of program 1 the line of a cube has two more numbers, alpha and beta of the paper at the centre of the cube. The lists were found by the programs themselves; the
first lines of `cert1.py` and `cert2.cpp` explain how to find a list again (options `cover` and `TILES`). On another computer such a list can differ
slightly from the one in `cubes/`; the check of the published lists does not depend on this.
