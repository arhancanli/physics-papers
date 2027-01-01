# A positive Lyapunov exponent at every energy for one cosine skew shift below unit coupling: a computer-assisted proof

Paper: `skew-shift-every-energy.pdf` (source `skew-shift-every-energy.tex`), 1 January 2027, Arhan Canli.

**The question.** In a periodic potential an electron on a line moves freely; in a random potential, however weak, its wave functions decay exponentially. What happens in a potential without any randomness whose phase grows with the square of the position, V_n = 2 lambda cos 2 pi (x + n y + n(n-1) w/2)? It is expected that the Lyapunov exponent L, the rate of exponential growth, is positive for every coupling lambda > 0 and every energy. Herman's inequality L >= log lambda proves this only for lambda > 1.

**The results.**
- *Every energy.* For lambda within 1e-6 of .98 and w within 1e-6 of .4494897: L >= .002 for every real energy. For irrational w in this interval the operator has no absolutely continuous spectrum, for any phases x, y.
- *Energy zero, golden mean.* L >= .2044, .1519, .0056 at lambda = .8, .7, .25 (two programs or more for each number). Zero lies in the spectrum.

**What it does not say.** The first result holds for one very small set of parameters, two per cent below Herman's threshold: not a small coupling. The number .002 is more than a hundred times smaller than the exponent seen in numerical computations. Localization is not proved. Nothing is proved about all energies at small coupling or at the golden mean; that question stays open.

**What is new and what is not.** That something can be proved below coupling 1 is not new: Bourgain 2000 and 2002, Krueger 2011 and 2012, and three papers of December 2026 in the collection paatai/bourgain-problems have theorems for special frequencies, special couplings, most energies or related potentials (Bourgain 2000 and 2002 and Krueger 2011 as other papers describe them; we could not read them). New, as far as we found, are named parameters below coupling 1 with no energy excluded, and explicit numbers at the golden mean and energy zero. Section 1.5 of the paper says which of these works were read, and how.

**Status.** The proofs in this paper were made by AI systems; no human specialist has checked them. The programs and the text were made by AI systems too. <!-- second -->The bound for every energy was computed with two programs that use different methods.<!-- end --> The rounding is controlled under one assumption: sqrt is correctly rounded, and the functions sin, cos, exp, log and log1p of the mathematical library are correct up to 4 units in the last place. Nothing is verified in a proof assistant.

## How to run the programs (this does not verify the proofs on paper)

    bash programs/verify.sh python3 OUTFOLDER

About 7 minutes on a laptop (allow 20), one thread, below 280 MB; needed: a C and a C++ compiler and Python 3.8 or newer, no packages. The last line must be `RESULT ALL PASSED`. It reads the logs of the complete runs, joins the energy intervals in rational arithmetic, repeats samples with all four programs, and runs controls that must be refused. The output of a run of 1 January 2027, 23 of 23 passed, is `programs/logs/verify.log`.

**The complete runs** take about 16 hours of one thread for quad8 and a few hours for ref4. In the folder `programs`:

    cc -O3 -ffp-contract=off -o quad8 quad8.c -lm
    c++ -std=c++17 -O3 -ffp-contract=off -o ref4 ref4.cpp
    BIN=$PWD MB=7000 python3 cover.py quad8 E 0 398000 heights_l98.txt > new_first.log
    for b in jobs_second/b*.txt; do BIN=$PWD python3 ref4_drive.py $b new_second_$(basename $b .txt).log; done
    python3 union.py first new_first.log; python3 union.py second new_second_*.log

Energies in the command of `cover.py` are integers in units of 1e-5, so the work can be split into parts. Some meshes need up to 1 GB of memory. The interval from 1.57092 to 1.88 was made with `cover3.py`, which starts with a finer mesh (`LEVMIN=1 MESH1=380,1520`, up to 1.62). `heights_l98.txt` contains guesses for the two heights from floating-point computations; they need no proof. The commands for energy zero are in `verify.sh`; for lambda = .25: `./quad8s L .25 0 S 150 4800 0 0 1e-9 ...`, meshes as printed in `logs/zero`. An ordinary floating-point value of L: `./third F .98 ENERGY .4494897 0 400000`.

| file in `programs` | content |
|---|---|
| `quad8.c` | program for every energy: polynomials of degree 2 with a ball for the rest |
| `quad8s.c` | the same, radii enlarged in smaller steps between two passes; used at lambda = .25 |
| `ref4.cpp`, `ref4_drive.py`, `jobs_second` | the second program for every energy, its driver and its list of rectangles |
| `cone8.c` (with -DSMALL), `third.c` | programs for energy zero |
| `cover.py`, `cover3.py`, `heights_l98.txt` | drivers of quad8 and the guesses for the heights |
| `union.py` | the last step: reads only the result lines of the programs, rational arithmetic |
| `verify.sh`, `second_covered.txt` | the short check; length of the energies covered by ref4 |
| `logs` | complete runs: `first` (quad8), `second` (ref4), `zero` (energy zero), `raw` (floating point, no proof) |

The names in the result lines are those of the files (RESULT8 is quad8, RESULTC is cone8, REF3 is third). `first/q1460.log` ends at its time limit; the part that it left out is in `first/m1571.log` and `first/m1620.log`. `second/b16.log` was written by two processes that ran the same list at the same time, so most of its lines occur twice.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
