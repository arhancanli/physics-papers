# Gaps of blockaded rings of atoms: the proof in Lean 4

Lean 4.35.0 and Mathlib v4.35.0 (`lean-toolchain`, `lakefile.toml`, `lake-manifest.json` fix the exact versions). 37 files, about 5600 lines: 24 in `TwoLevel`, 11 in `Chain`, and one file `Check.lean` in each folder that prints the axioms.

**Read first:** `Chain/Model.lean` (lines 1 to 33: allowed words, Hamiltonian), `Chain/MainStatement.lean` (the two theorems without hypotheses), `TwoLevel/Statement.lean` (the rules; only numbers occur in it).

**Main theorems**

- `Chain.oneVacuum : OneVacuum` (`Chain/HalfLines.lean`): De/Om <= -12, every ring of N >= 4 atoms, even or odd: one lowest state, all others at least |De|/10 above it.
- `Chain.twoVacua : TwoVacua` (`Chain/HalfLines.lean`): De/Om >= 400, every even N >= 4: two lowest states, their distance at most (3 De/512) exp(-N/20), every other state at least 3 De/160 above both.
- `Chain.exists_kappa`, `Chain.rydberg`, `Chain.rydberg_Z` (`Chain/Ring.lean`): for every De and b > 0 there is one sequence kappa with Tr exp(-b H_N) = sum kappa^N for every N >= 2 (Lemma 1 of the paper in the form in which it is used).
- `TwoLevel.mainStatement : MainStatement` (`TwoLevel/Main.lean`): the rules for one level and for two levels (Theorem 3 of the paper), also with data from the rings of L-2, L and L+1 sites.
- `Chain.rydberg_one_level`, `Chain.rydberg_two_levels`: the same rules for the ring of atoms; only inequalities between traces of exp(-b H_N) for three short rings are left as hypotheses.

**Not proved here:** the numbers of the 3202 cells between the two ends (they come from `../programs/check.cpp` and `../programs/spectra.py`), the better bounds of Table 1, Proposition 1 (the shift exchanges the two states), that the ground state is simple for De/Om >= 400, anything between De/Om = 0.25 and 1.1, the tail of the force between real atoms.

**Build**

    lake exe cache get                     # compiled Mathlib, several GB
    lake build                             # all files
    lake env lean TwoLevel/Check.lean      # axioms of 12 statements; expected output: logs/axioms.txt
    lake env lean Chain/Check.lean         # axioms of 8 statements; expected output: logs/axioms2.txt

`lake` may compile several files at once, then their memory adds up; one file alone stays below 0.7 GB of its own memory. `logs/clean.log` and `logs/clean2.log`: build of the 35 files from nothing, one after the other with the compiler called directly (not through `lake`), and the replay of all 35 compiled files in the kernel (`leanchecker`). `logs/sources.sha256` and `logs/sources2.sha256`: the files that were built; `shasum -a 256 -c logs/sources.sha256` compares.

`programs/gen.py` and `programs/gen_one.py` wrote the rows of numbers in `BoxA1-3`, `BoxB1-2` and `OneBox` with exact fractions; Lean checks every row, so these programs need not be trusted.

The files were written by AI systems. An AI system that had not written them compared the statements with the paper; `../programs/formal.py` evaluates the definitions on small rings.
