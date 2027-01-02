# Repulsion between neighbours orders the charges of a half-filled ring of electrons, for every on-site force

Paper: `repulsion-orders-the-charges.pdf` (source `repulsion-orders-the-charges.tex`).

**The question.** Electrons repel each other. In some chain-like solids, sites with more and sites with less charge nevertheless alternate. In the extended Hubbard model (hopping t, energy U for two electrons on one site, repulsion V between neighbours, one electron per site): does this pattern survive the hopping on rings of every length, and how strong must V be?

**What is proved**, for every real U, every V >= max(U/2, 0) + 4t and every even number of sites L >= 16 (ring closed periodically if L/2 is odd, antiperiodically if L/2 is even):
- two lowest levels whose distance is exponentially small in L, with opposite signs under the shift by one site;
- every other state with L electrons, of any spin, lies at least 0.300 t above the ground state;
- in the equal mixture of the two low states the charges alternate along the whole ring: the staggered correlation is at least 0.469 (1 without hopping), up to an error that is exponentially small in L.

None of the numbers depends on L, U or V. They are floors, not estimates: on 8 sites at U = 0, V = 4t the computed gap is 11.1 t (7.65 t if an electron is added) and the computed order 0.945.

**What is not reached.** The transition to spin correlations, which numerical work since 1984 places near the line V = U/2, and the phase with alternating bonds next to it: the theorem begins 4t above that line. 4t is the limit of this proof with rings of at most 8 sites, not a property of the model. Only rings with a closing sign that follows the number of electrons; no open ends, no theorem about the infinite chain; order for the mixture of the two states, not for each alone. One orbital, one dimension, force between nearest neighbours only, half filling: the organic salts with charge order are mostly quarter-filled and are not covered. That order and gap survive a sufficiently small hopping, without numbers, is what earlier general theorems lead one to expect; new are the explicit constants and one constant for all U.

**Check it.** `./verify.sh` (C++17 compiler, Python 3 with numpy, scipy and python-flint; below 5 minutes on a free machine, below 300 MB, two threads; `PYTHON=...` chooses the interpreter). It checks the cover of the region, the building blocks, the stored certificates, the boxes at the tip and the thinnest boxes with all three programs, and boxes that must be refused. `./verify.sh all` computes all 914 boxes again with all three programs (14, 53 and 25 minutes of computing on our machine, which had other work at the same time); after a stop it goes on where it was.
- `programs/boxes.txt`: the 914 boxes in (U, w), V = max(U/2, 0) + w; `programs/tiling.py`: exact check that they cover the region.
- `programs/table.txt`: the boxes behind the table of the paper.
- `programs/ring.py`, `programs/cert1.py`: first program, ball arithmetic. `programs/cert2.cpp`: second program, no eigenvalue solver, intervals. `programs/cert3.py`: third program, another basis, own intervals, written from the lemmas alone. The three share no code.
- `programs/logs/all_boxes_program1.txt`, `all_boxes_program2.txt`, `all_boxes_program3.txt`: the certificates, one line for each of the 914 boxes. `programs/summary.py`: compares them with the list of boxes.
- `programs/test_ring.py`, `programs/test3.py`: building blocks against brute force. `programs/rings.py`: rings of 6, 8 and 10 sites in floating point, no proof.

**Changes in version 2 (2 January 2027).** The third program has now closed all 914 boxes (57 in version 1). On two boxes with U near 100000 a library routine for eigenvalues stopped without a result; `cert3.py` now calls a second routine in such a case (its error bound does not use how the eigenvectors were found). Theorem, numbers and proof are unchanged.

The proofs in this paper were made by AI systems; no human specialist has checked them.
