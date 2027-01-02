# Energy gaps of chains of neutral atoms under Rydberg blockade, for every number of atoms

Paper: `rydberg-blockade-chain-gaps.pdf` (source `rydberg-blockade-chain-gaps.tex`).

**The question.** Chains of neutral atoms excited by lasers to Rydberg states are quantum simulators with 51, 256 and more atoms. An excited atom blocks its neighbours. A sweep of the detuning prepares the pattern in which every second atom is excited. How slow the sweep must be depends on the energy gap. Does the gap stay open when more and more atoms are added?

**What is proved**, for a ring of N atoms with perfect blockade and no other force (Rabi frequency Om, that is Om/2 in front of sigma^x; positive detuning De favours the Rydberg state):
- De/Om <= 0.4, every N >= 36, even or odd: one ground state and a gap of at least 0.044 Om.
- De/Om >= 0.97, every even N >= 36: two low states whose distance is exponentially small in N (at most max(Om, De) exp(-N/180)/160), and the next level at least 0.030 Om above the ground state. The ground state is even and the second state is odd under the shift by one atom.
- For every even N and every detuning, the lowest excited level contains a state that is odd under the shift by one atom.

**What the proof assistant Lean has checked** (new in version 2, folder `lean`, see `lean/README.md`):
- the two rules that carry the numbers of one short ring to all longer rings (Theorem 3), and that the ring of atoms obeys their hypotheses;
- two complete theorems without any program: for De/Om <= -12 and every N >= 4 the gap is at least |De|/10; for De/Om >= 400 and every even N >= 4 there are two lowest states with distance at most (3 De/512) exp(-N/20), and every other state lies at least 3 De/160 above both.

These two regions are the easy, strongly detuned ones. The interesting part between them rests on the certified numbers of the cells, which come from programs and are not in Lean. Also not in Lean: the symmetry of the two low states under the shift, and the gaps 0.044 Om and 0.030 Om themselves (with the numbers of the cells as input, Lean gives 0.025 Om and 0.012 Om).

**What is not shown.** Between 0.4 and 0.97, where the ordering transition lies, nothing is proved; a sweep from the empty ring to the pattern has to cross this window as long as all atoms are driven alike. The 1/r^6 tail of the force between real atoms is not in the model: for second neighbours it is 0.19 Om in the experiment with 51 atoms, more than the proved gaps next to the open window, so no safe sweep speed for real atoms follows. Rings only, no open ends; at De/Om >= 0.97 only even N. No lower bound for the strength of the order on any interval, no statement about the transition itself, no two-dimensional arrays.

**Check it.** `./verify.sh` (a C++ compiler, Python 3 with numpy and mpmath; about 20 minutes, below 300 MB; `PYTHON=...` chooses the interpreter; `./verify.sh all` repeats all cells with the second program, about 45 minutes more).
- `programs/cells.txt`: the certificate, one line for each of the 3853 cells of De/Om; `programs/box.txt`: the finite list behind Lemma 6.
- `programs/check.cpp`: computes the data of every cell again from rings of at most 19 atoms with interval arithmetic, compares them with the certificate and derives the gaps; half-lines; controls that must fail (at the transition, in the wrong phase, without blockade, damaged data).
- `programs/spectra.py`: second program, shares no file with the first; its log for all cells is `programs/logs/spectra_all_cells.log`.
- `programs/lean_boxes.py`: every cell lies inside the boxes of the theorem proved in Lean (exact fractions, one second).
- `programs/formal.py`: the definitions and the statements of the Lean files evaluated on rings of 2 to 16 atoms (floating point), with changed versions that must be noticed.
- `lean/`: the formal proof; `verify.sh` compares the sources with the list of the build but does not run Lean (several GB).
- `programs/rings.py`: exact rings of up to 18 atoms (floating point), the symmetry of the second state, and the effect of the tail.

**Version 2 (January 2027), changes against version 1 of 2 January 2027.** The open window is smaller: from 0.4 to 0.97 in place of 0.25 to 1.1 (651 new cells at the edges, made with the same program; there N >= 36, and the smallest gaps are smaller than in version 1 because they belong to the new edges; the gaps of version 1 on its intervals are unchanged, see Table 1). New: Theorem 3 and its proof in Lean, Section 10 (the formal proof), a second bound of the splitting in Theorem 1(b), the two half-lines without a program, `programs/lean_boxes.py`, `programs/formal.py`, credits for doubling rules in Lean by others, link to the sister paper `one-or-two-vacua`. Unchanged: the cells and the programs of version 1, Proposition 1. No statement of version 1 was withdrawn.

The proofs in this paper were made by AI systems; no human specialist has checked them.
