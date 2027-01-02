# With fixed protons the ion H3+ is not linear: a computer-assisted proof

Paper: `three-protons-not-a-line.pdf` (source `three-protons-not-a-line.tex`), 2 January 2027.

**The question.** Two electrons hold three protons together: this is the ion H3+. Computations have given an equilateral triangle for decades. But a computed energy is an upper bound at one arrangement. Can it be excluded that some arrangement of the protons on a line has a lower energy?

**The result.** Three protons at fixed distinct points, two electrons with their full Coulomb repulsion, no relativistic effects; E is the lowest energy of the electrons plus the repulsion of the protons. Units: Bohr radii (0.529177 angstrom), hartree (27.2114 eV).

- Every arrangement of the three protons on one line, at all distances, has E > -1.3433.
- The triangle with the corners (0, 0), (1.65, 0), (0.825, 1.428955078125) has E <= -1.343606.
- So the minimum of E over all arrangements, which exists, is reached only at genuine triangles: with fixed protons H3+ is not linear.

The proved difference is 0.0003 hartree; the true one is about 0.066 hartree (floating point).

**What it does not say.**
- "Not linear" does not mean "equilateral". It is not proved that the lowest triangle is equilateral, that it is the only one, or how far it is from a line.
- The proof uses the global minimum over all lines. A local minimum on a line is not excluded.
- The protons do not move: no vibrations, no rotations, no statement on the accuracy of the picture with fixed nuclei. No other molecule.
- No new digits: the computed energy of the triangle, -1.3438, has been known for a long time.

**Earlier work.** Computations: Coulson 1935; Christoffersen, Hagstrom, Prosser 1964 and Christoffersen 1964 (a deep minimum at the bond angle of 60 degrees); Pavanello and Adamowicz 2009, and many others. Theorems for one electron: Lieb and Simon 1978, Lieb 1982. For H3+ with all five particles moving, K. Dilker (23 December 2026, doi:10.5281/zenodo.25573201, preprint, not peer reviewed) gives a computer-assisted proof of stability: a bound state below every threshold for breaking up (energy at most -1.311891, thresholds at least -1.2586229 hartree). That is another question; its summary says nothing about the arrangement of the protons (we have read the summary only). Two protons with one and with two electrons: folders `one-electron-one-bond-length` and `two-electrons-one-bond-length` of this collection; two numbers are taken from them (energies of the hydrogen molecule >= -1.1779 and of its ion >= -0.60264). We found no earlier proof that a molecule with three nuclei and more than one electron is not linear, in a limited search up to 2 January 2027 (HAL and OpenAlex were not searched).

**How it is proved.** (1) At 146 arrangements on a line a lower bound for E is certified: apart from a small part, the energy without the repulsion of the electrons is solvable, and a quadratic form on one to three trial functions has to be negative. (2) If the minimum over all lines were <= -1.3433, then at this minimum the virial theorem gives the kinetic energy and all first derivatives vanish; moving the electrons with the protons then bounds the energy at a neighbouring arrangement from above. A certified lower bound there is a contradiction, for a whole neighbourhood. 4756 rectangles cover all moderate distances. (3) If one proton is far away or two are very close, explicit estimates apply.

**Status.** The proofs, the programs and the text were made by AI systems; no human specialist has checked them. Nothing is verified in a proof assistant. All 146 nodes were computed from the beginning by both programs with exactly the programs of this folder (31 December 2026 to 2 January 2027, three sessions on Linux machines, 54 hours of one thread added up); the joined records passed `verify.sh` with the option `join`.

## How to run the programs (this does not verify the parts proved by hand)

    sh programs/verify.sh python3 OUTFOLDER          # about nine minutes, two threads, below 500 MB; numpy, python-flint, a C++17 compiler
    sh programs/verify.sh python3 OUTFOLDER full     # all 146 nodes from the beginning (54 hours of one thread in the complete run on Linux, which used `group`)
    sh programs/verify.sh python3 OUTFOLDER group K N        # the same divided: the K-th of N groups of the nodes ...
    sh programs/verify.sh python3 OUTFOLDER join FOLDER ...  # ... and all groups together with everything else
    sh programs/verify.sh python3 OUTFOLDER join programs/records/functions   # the records of the complete run: about 12 minutes
    sh programs/verify.sh python3 OUTFOLDER stored   # all matrices again from the stored trial functions, without the search (not run in one piece; about 1.6 hours with three threads, added up from the first runs)

**What the short run proves.** It examines the covering with all records, certifies all 399 levels of one electron again and computes three nodes from the beginning. For the 44 nodes without a two-electron function this is the whole certificate. For the other 102 nodes, except two, the matrix of the quadratic form is READ from the records and not computed: the short run does not prove the lower bounds there. The option `join programs/records/functions` examines the records of the complete run in the same way. Only `stored`, `full` or `group` compute all matrices. A level that is changed in all places of a record, with a new checksum, is noticed only by such a computation.

OUTFOLDER must be new or empty. The last line must be `RESULT ALL PASSED`. `CXX` selects the compiler, `THREADS` the number of threads. A changed file is refused; damaged records and false statements inside the script must be refused by each program.

| file in `programs` | content |
|---|---|
| `a_form.cpp`, `ball.h`, `boystab.h`; `b_form.cpp`, `f012.h` | the matrix of the quadratic form and the energy at the triangle, programs A and B (Section 3) |
| `a_levels.cpp`, `gausstab.h`; `b_levels.py`; `levels_all.py` | levels of one electron, A and B; all levels of the records again (Section 4) |
| `node.py`, `b_node.py` | a node from the beginning: search of trial functions, then both programs |
| `cover_1.py`; `cover_2.py`, `read_a.py`; `cover_3.py` | the covering in rational numbers; in ball arithmetic; an additional check (Sections 5, 6) |
| `far_1.py`, `far_2.py` | a far proton, two programs (Section 7) |
| `triangle.py`, `triangle_search.py` | the energy at the triangle; the search of its trial function |
| `constants_a.py`, `constants_b.py`, `gen_*.py` | constants of the sums of Gaussians; tables of special functions, made again and compared |
| `seal.py`, `checksums.py`, `controls.py`, `verify.sh` | binding of the records to their nodes, checksums, controls, complete run |
| `records/A.jsonl`, `records/B.jsonl` | the results of programs A and B at the nodes, with the failed attempts; `ia`, `ib` are the distances a, b times 64 |
| `records/cover.json` | the 146 nodes `[64a, 64b, two-electron function yes/no, level]` and the 4756 rectangles `[a-, a+, b-, b+, node, mirrored, t, f, g]` |
| `records/triangle.txt` | the trial function for the triangle |
| `records/functions` | from the complete run: the trial functions and proposed levels of the 102 nodes with a two-electron function (`function_ia_ib.txt`), and the records `A.jsonl`, `B.jsonl` of both programs for all 146 nodes |

`logs` contains the output of a short run of `verify.sh` (summary: `complete_run.log`), `logs/join` that of the run with the records of the complete run, `logs/full/nodes_all.log` the lines of all 146 nodes from the complete run; `figure/map.py` draws Figure 2 (needs matplotlib, not part of the proof).

What the two programs share: the trial functions, the proposed levels and the mathematics of the paper. A mistake there would not be seen by comparing them.

Licence: CC BY 4.0 (see `LICENSE`). Checksums: `shasum -a 256 -c SHA256SUMS`.
