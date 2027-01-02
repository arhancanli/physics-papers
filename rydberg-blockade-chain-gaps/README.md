# Energy gaps of chains of neutral atoms under Rydberg blockade, for every number of atoms

Paper: `rydberg-blockade-chain-gaps.pdf` (source `rydberg-blockade-chain-gaps.tex`).

**The question.** Chains of neutral atoms excited by lasers to Rydberg states are quantum simulators with 51, 256 and more atoms. An excited atom blocks its neighbours. A sweep of the detuning prepares the pattern in which every second atom is excited. How slow the sweep must be depends on the energy gap. Does the gap stay open when more and more atoms are added?

**What is proved**, for a ring of N atoms with perfect blockade and no other force (Rabi frequency Om, that is Om/2 in front of sigma^x; positive detuning De favours the Rydberg state):
- De/Om <= 0.25, every N >= 32, even or odd: one ground state and a gap of at least 0.119 Om.
- De/Om >= 1.1, every even N >= 32: two low states whose distance is exponentially small in N, and the next level at least 0.067 Om above the ground state. The ground state is even and the second state is odd under the shift by one atom.
- For every even N and every detuning, the lowest excited level contains a state that is odd under the shift by one atom.

**What is not shown.** Between 0.25 and 1.1, where the ordering transition lies, nothing is proved; a sweep from the empty ring to the pattern has to cross this window as long as all atoms are driven alike. The 1/r^6 tail of the force between real atoms is not in the model: for second neighbours it is 0.19 Om in the experiment with 51 atoms, more than the proved gaps next to the open window, so no safe sweep speed for real atoms follows. Rings only, no open ends; at De/Om >= 1.1 only even N. No lower bound for the strength of the order on any interval, no statement about the transition itself, no two-dimensional arrays.

**Check it.** `./verify.sh` (a C++ compiler, Python 3 with numpy and mpmath; about 5 minutes, below 300 MB; `PYTHON=...` chooses the interpreter; `./verify.sh all` repeats all cells with the second program, about 20 minutes more).
- `programs/cells.txt`: the certificate, one line for each of the 3202 cells of De/Om; `programs/box.txt`: the finite list behind Lemma 6.
- `programs/check.cpp`: computes the data of every cell again from rings of at most 17 atoms with interval arithmetic, compares them with the certificate and derives the gaps; half-lines; controls that must fail (at the transition, in the wrong phase, without blockade, damaged data).
- `programs/spectra.py`: second program, shares no file with the first; its log for all cells is `programs/logs/spectra_all_cells.log`.
- `programs/rings.py`: exact rings of up to 18 atoms (floating point), the symmetry of the second state, and the effect of the tail.

To put in wider intervals later: new lines in `programs/pieces.txt`, then `check make pieces.txt > cells.txt`, and the numbers at the top of the tex file, in Table 1 and in `verify.sh`.

The proofs in this paper were made by AI systems; no human specialist has checked them.
