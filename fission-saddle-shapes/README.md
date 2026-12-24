# Saddle shapes of the charged liquid drop for every fissility between 0.6992 and 0.9531: a computer-assisted proof

Author: Arhan Canli. Version 1, December 2026.

Scope: the classical liquid-drop model of the atomic nucleus (sharp surface, surface energy plus electric energy of a uniform charge). It is NOT shown that the saddle shape of this paper is the lowest pass between the round drop and two separate pieces. Nothing is proved outside the interval, and uniqueness is proved only close to the curve of shapes. The proofs and programs were made by AI systems; no human specialist has checked them.

| file | content |
|---|---|
| `fission-saddle-shapes.pdf`, `fission-saddle-shapes.tex` | the paper and its source |
| `data/surfaces/` | the 121 stored surfaces (exact dyadic numbers), part of the proof |
| `data/cells/` | the ten cells and the parameters of the nodes (made by `programs/check/cells.py`) |
| `data/six/` | six further surfaces for the six single values of Section 9.4 |
| `programs/one/` | program 1: `xnode.py` (one node), `xjoin.py` (all x of a cell), `cert.py` (one single value), `rig.py` (enclosures) |
| `programs/two/` | program 2, written separately: `x2node.py`, `x2join.py`, `prog2.py` with `prog2b.py` |
| `programs/check/` | `glue.py` (common ends of the cells), `tables.py` (the tables of the paper from the logs), `energy_only.py` (floating-point test, not part of the proof) |
| `programs/run.py`, `programs/verify.sh`, `programs/requirements.txt` | repeat the runs and compare |
| `logs/` | reference outputs: `interval/` (nodes, cells, common ends), `six/`, `controls/` (runs that must fail), `energy_only.log` (`energy_only.py 150 28 0.95,0.93,...`) |
| `LICENSE` | CC BY 4.0 |
| `SHA256SUMS` | checksums of all other files in this folder |

`programs/one/fl.py` and `programs/data/start_family.json` belong to the making of the surfaces. They are not used when the stored surfaces are present.

Programs: https://github.com/arhancanli/physics-papers (folder `fission-saddle-shapes`)

## What the paper proves

x is the fissility: electric energy of the ball divided by twice its surface energy. With computer assistance, for every x in [0.69921875, 0.953125]:

- There is an equilibrium shape of the drop, a body of revolution with a plane of symmetry, that is not a ball.
- It has exactly one unstable direction among all small deformations. Only translations and rotations are neutral.
- These shapes form one real-analytic curve in x.
- The energy above that of the ball falls strictly as x grows. It is enclosed at 26 values of x, for example 0.0092051299 +- 0.0000000015 at x = 0.77, in units of the surface energy of the ball.

With usual constants uranium and plutonium lie in the interval (x about 0.77 and 0.79).

## Limits

- The saddle shape is not shown to be the lowest pass, and it is not shown that a path over it leads to two pieces.
- It is not proved that the curve reaches the ball at x = 1. Numerically it does.
- Real nuclei have shell effects, pairing and a diffuse surface. The model leaves them out, and they are not small.
- The energies agree with a table of Cohen and Swiatecki (1963) up to one unit of its last digit. What is new is the proof, not the numbers.
- The two programs share no code, but they use the same formulas, the same stored surfaces and the same library (interval arithmetic with Arb through python-flint; some bounds are in double precision with allowances for rounding, see Section 9.1 of the paper).
- The search for earlier work was limited.

## How to run the programs (this does not verify the proofs)

Python 3.9 or later, in this folder:

    python3 -m pip install -r programs/requirements.txt
    sh programs/verify.sh python3 logs          # seconds: checksums, tables of the paper against the logs
    sh programs/verify.sh python3 quick 2       # about 15 minutes with 2 processes
    sh programs/verify.sh python3 "cell 03" 2   # one cell completely, 10 to 60 minutes
    sh programs/verify.sh python3 full 4        # everything, about 5 hours of processor time

The last line must be `ALL RUNS PASSED (...)`. `quick` computes the cell 09 completely with both programs, one of the six single values, and six runs that must fail. The number after the stage is the number of processes; each needs less than 400 MB (the runs of the interval less than 100 MB). New output goes to `verify-out/`. Each new log is compared with the stored one; the comparison is only a test, each run proves its own bounds. The stage `full` has not been run: the reference logs come from separate runs on one laptop computer. With the files of this folder only the stages `logs` and `quick` were run (they passed); cell 06 and the final steps of all cells were repeated before, from the same surfaces.

The paper was compiled with tectonic (`tectonic fission-saddle-shapes.tex`).

## Use of AI tools

The proofs, programs and internal checks were made by AI systems under the direction of the author.
