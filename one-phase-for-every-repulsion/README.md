# One phase for every repulsion: the strongly dimerised Hubbard ring at half filling

Paper: `one-phase-for-every-repulsion.pdf` (source `one-phase-for-every-repulsion.tex`).

**The question.** Alternating bonds make an insulator out of a chain with one electron per site (Peierls 1955). So does repulsion between the electrons (Mott 1949). If both are present: one or the other? Is there a transition between them?

**The model.** A ring with one orbital per site, hopping t and t' on alternating bonds, energy U for two electrons on one site, half filling. Bonds are fixed; no vibrations of the lattice, no second orbital.

**What is proved.** For every real U and 0 <= t'/t <= 0.25, and for |U| >= 3.25 t up to t'/t = 0.3515: every ring with at least 12 sites, periodic or antiperiodic, has exactly one ground state, with one electron per site, and all other states of the whole Fock space lie higher by at least G(U, t'/t) > 0. G does not depend on the length: at least 0.043 t for |U| <= 3.25 t, at least 0.40 t^2/|U| for |U| >= 20.35 t (table in the paper). So for this strong alternation band insulator and Mott insulator are two ends of one phase of this model: along the whole way the ground state stays single and the gap stays above a positive number for all lengths, and no local quantity jumps in between. That each single ring has one ground state at half filling (U not 0) is a theorem of Lieb from 1989; the point here is the gap.

**What is not shown.** Nothing for weaker alternation; conjugated polymers have t'/t near 0.75 to 0.9. Vanadium dioxide has several orbitals, coupled chains and a lattice that moves: none of this is in the model, and the theorem does not explain its transition. The numbers G are 3 to 22 times smaller than the computed gaps of short rings. Open chains are not treated.

**Check it.** `./verify.sh` (C++ compiler, Python 3 with numpy, scipy, mpmath; a few minutes, below 280 MB): cover of the region, the rule for all 1506 lines, the thinnest cells with two programs, large U, and cases that must be refused. `./verify.sh all`: every cell with both programs and the certificate made again (about half an hour more; needs python-flint too).

**Files.** `programs/cells.txt`: the certificate, one line for each rectangle of the (U, t'/t) plane. `programs/spectral.py` and `half.py` (program A) make it. `programs/corners.cpp` (B) and `programs/third.py` (C) check it with other methods. `programs/ed.py`: exact diagonalisation of short rings (floating point). `programs/figure.py`: the figure. `programs/logs/`: logs of the runs. Some parts of A and B are for rings with 8 sites; they are not used here.

The proofs in this paper were made by AI systems; no human specialist has checked them.
